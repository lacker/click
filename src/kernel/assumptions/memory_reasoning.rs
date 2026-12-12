use super::*;
use crate::kernel::binary_term;
use crate::kernel::constant_u32;
use crate::kernel::{CompareRelation, MachineIntegerType, RangeIndexKind};
use crate::kernel::{MachineCastSpelling, OldMachineTerm};

fn written_order_operand(
    view: MachineOperandView<'_>,
) -> Option<std::borrow::Cow<'_, OldMachineTerm>> {
    view.read_source().or_else(|| {
        let MachineOperandView::Shared(root) = view else {
            return None;
        };
        crate::kernel::KernelTermExport::condition_machine_operand(root)
            .ok()
            .map(std::borrow::Cow::Owned)
    })
}

#[cfg(test)]
thread_local! {
    static PROOF_AWARE_POINTER_INDEX_QUERIES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

thread_local! {
    /// Definitions used when a store opens selected live resource instances
    /// whose arguments name cached cells. Recorded compositions remain folded;
    /// frame queries consult only the facts their indexes already expose.
    static FRAME_COMPOSITE_DEFINITIONS: std::cell::RefCell<
        Vec<std::sync::Arc<Vec<CompositeResourceDefinition>>>,
    > = const { std::cell::RefCell::new(Vec::new()) };
}

/// How many of a range's logical elements an access of `byte_width` bytes
/// occupies for the *permission* question, where a range authorizes a read.
///
/// A range counts logical elements and an access is measured in bytes, so an
/// `int64` read spans two elements of a four-byte range. The exception is the
/// historical struct field unit: a loaded C pointer occupies one four-byte
/// *field* even though its ABI footprint is two physical words, and
/// [`PureFactContext::pointer_access_in_range`] has counted it that way since
/// struct ranges existed. Keeping that rule here is what makes this a pure
/// extraction of the code it replaces.
///
/// `None` for a width that names no elements at all, which declines the
/// element question rather than rounding an answer onto a boundary.
/// Minimum footprint a read candidate may need under the kernel's existing
/// logical pointer-cell convention. This only selects candidates: the range's
/// actual element width and the complete permission check remain authoritative.
/// The struct count `m` and struct width `k` a wide range at element 0
/// holds: `m` of a byte range `base[0..m * k]` (a `uint64` product with a
/// constant `k >= 2`, the block of `malloc(m * sizeof(struct T))`), or the end
/// `m` of a range `base[0..m]` of `k >= 2`-byte elements (a contract's
/// `owns p[0..n]` on a struct pointer). A structural reading of the range's
/// own endpoints; `None` for any other shape.
fn wide_struct_array_count(range: &MemoryRange) -> Option<(MachineOperandView<'_>, i64)> {
    if !range.has_wide_bounds() {
        return None;
    }
    let (start, end) = range.retained_bounds();
    let end = end.operand_view();
    if start.operand_view().uint64_constant() != Some(0) {
        return None;
    }
    let (count, stride) = if range.element_width() == 1 {
        let Some((MachineIntegerType::UInt64, MachineBinaryOp::Multiply, [left, right])) =
            end.binary()
        else {
            return None;
        };
        match (left.uint64_constant(), right.uint64_constant()) {
            (None, Some(stride)) => (left, stride),
            (Some(stride), None) => (right, stride),
            _ => return None,
        }
    } else {
        (end, u64::from(range.element_width()))
    };
    let stride = i64::try_from(stride).ok().filter(|stride| *stride >= 2)?;
    Some((count, stride))
}

pub(in crate::kernel) fn read_candidate_byte_width(byte_width: u32) -> u32 {
    if byte_width == crate::kernel::C_POINTER_BYTE_WIDTH {
        4
    } else {
        byte_width
    }
}

fn authorized_access_element_length(byte_width: u32, element_width: u32) -> Option<u32> {
    if element_width == 0 || byte_width == 0 {
        return None;
    }
    if element_width == 4 {
        return Some(read_candidate_byte_width(byte_width).div_ceil(element_width));
    }
    Some(byte_width.div_ceil(element_width))
}

/// How many bytes the access at this address reads, for a separation question
/// whose caller holds only the address and names no read: the widest scalar.
/// Over-stating a width can only shrink the set an exclusion rule calls
/// separate, so this is the safe direction. A caller that holds the read
/// asks with its width ([`PureFactContext::ranges_directly_disjoint_from_access`]).
fn access_byte_width_for_separation(_pointer: &Address) -> u32 {
    crate::kernel::resource_tracker::widest_scalar_access_bytes()
}

/// Arms [`FRAME_COMPOSITE_DEFINITIONS`] for the guard's lifetime. Definitions
/// are file-global, so one guard covers a whole verification.
#[must_use = "definitions stay armed only while the guard is alive"]
pub struct FrameCompositeDefinitionsGuard {
    _private: (),
}

impl Drop for FrameCompositeDefinitionsGuard {
    fn drop(&mut self) {
        FRAME_COMPOSITE_DEFINITIONS.with(|definitions| {
            definitions.borrow_mut().pop();
        });
    }
}

pub fn arm_frame_composite_definitions(
    definitions: Vec<CompositeResourceDefinition>,
) -> FrameCompositeDefinitionsGuard {
    FRAME_COMPOSITE_DEFINITIONS
        .with(|armed| armed.borrow_mut().push(std::sync::Arc::new(definitions)));
    FrameCompositeDefinitionsGuard { _private: () }
}

pub(in crate::kernel) fn frame_composite_definitions()
-> Option<std::sync::Arc<Vec<CompositeResourceDefinition>>> {
    FRAME_COMPOSITE_DEFINITIONS.with(|definitions| definitions.borrow().last().cloned())
}

use crate::kernel::scaled_span_element_width;

/// A term as a base plus a constant shift, peeling the additive and
/// subtractive constants a range endpoint is written with. `hi - 1` is `hi`
/// shifted by `-1`; anything else is itself shifted by `0`. One level, no
/// facts, no recursion budget.
fn endpoint_base_and_shift(term: MachineOperandView<'_>) -> (MachineOperandView<'_>, i64) {
    let Some((MachineIntegerType::Int32, op, [left, right])) = term.binary() else {
        return (term, 0);
    };
    match op {
        MachineBinaryOp::Add => {
            if let Some(shift) = right.written_word32() {
                (left, i64::from(shift as i32))
            } else if let Some((MachineIntegerType::Int32, shift)) = left.written_literal_bits() {
                (right, i64::from(shift as u32 as i32))
            } else {
                (term, 0)
            }
        }
        MachineBinaryOp::Subtract if let Some(shift) = right.written_word32() => {
            (left, -i64::from(shift as i32))
        }
        _ => (term, 0),
    }
}

/// The two element endpoints an element-count term names.
///
/// `p[a..b]` lowers its span to `(b - a) * w`, so dividing that span by
/// the width gives back `b - a` and the endpoints read straight off the
/// subtraction. A range that starts at `0` is the same term with the start
/// already folded away — the subtraction constructor returns `b` for `b - 0` —
/// so a count that is not a subtraction is a count from `0`, and `0` is the
/// start it names.
///
/// This is a reading of the term, not an assumption about it: `count - 0` and
/// `count` are the same term, so the fact's byte count is `(end - start) * w`
/// in either spelling and every reader below is asking about the same bytes.
/// [`PureFactContext::assumed_span_covers_its_element_count`] already restores
/// the same start for the same reason; sharing one reading keeps a range
/// written from `0` — which is how a C contract usually writes one — from
/// being a different kind of range to the rules than `p[a..b]` is.
fn element_count_endpoints<'a>(
    element_count: &'a OldMachineTerm,
    zero: &'a OldMachineTerm,
) -> (&'a OldMachineTerm, &'a OldMachineTerm) {
    match element_count {
        binary_term!(Int32, Subtract, end, start) => (start.as_ref(), end.as_ref()),
        _ => (zero, element_count),
    }
}

/// Recover the selected 32-bit count. A width factor must have the signed
/// literal spelling used when the byte product was constructed.
fn element_count_operand(bytes: MachineOperandView<'_>, width: u32) -> Option<StoredMachineTerm> {
    if width == 0 {
        return None;
    }
    let count = if width == 1 {
        bytes
    } else if let Some((MachineIntegerType::Int32, MachineBinaryOp::Multiply, [left, right])) =
        bytes.binary()
    {
        let factor = Some((MachineIntegerType::Int32, u128::from(width)));
        if right.written_literal_bits() == factor {
            left
        } else if left.written_literal_bits() == factor {
            right
        } else {
            return None;
        }
    } else {
        let literal = bytes.written_word32()?;
        return literal
            .is_multiple_of(width)
            .then(|| (literal / width).into());
    };
    match count {
        MachineOperandView::Shared(root) => StoredMachineTerm::from_root(root.clone()),
        MachineOperandView::Old(word) => Some(word.clone().into()),
    }
}

/// The provisional read range supplied by an entry loadability premise.
pub(crate) fn entry_loadability_read_range(
    base: &Address,
    bytes: &StoredMachineTerm,
) -> MemoryRange {
    let producer = bytes.producer_root();
    let bytes = producer
        .as_ref()
        .map(MachineOperandView::Shared)
        .unwrap_or_else(|| bytes.operand_view());
    let word_width = ProgramType::Int32.byte_width();
    let (end, element_width) = match element_count_operand(bytes, word_width) {
        Some(count) => (count, word_width),
        None => (
            element_count_operand(bytes, 1).expect("machine byte count"),
            1,
        ),
    };
    // The provisional range uses signed 32-bit coordinates even when a
    // written operand inside its byte count has a different carrier.
    let end = match end.root() {
        Some(root) if end.format() != MachineIntegerType::Int32 => StoredMachineTerm::from_root(
            root.with_machine_observation_type(MachineIntegerType::Int32),
        )
        .expect("signed range coordinate"),
        _ => end,
    };
    MemoryRange::from_bound_operands(
        base.clone(),
        0u32.into(),
        end,
        element_width,
        RangeIndexKind::Int32,
    )
}

/// The value of an element-count term that is a constant, including the
/// structural case where the two endpoints are the same term shifted by
/// constants: `hi - (hi - 1)` counts one element whatever `hi` is.
///
/// This decides the span of a single-cell range written from a symbolic
/// endpoint, which the byte-count canonicalizer leaves as a subtraction. It
/// reads the term and consults no facts, and the difference it reports is the
/// term's own modular value: for a shared base the base cancels, so the count
/// is exactly the shift difference.
fn constant_element_count(element_count: MachineOperandView<'_>) -> Option<i64> {
    if let Some(value) = signed_index_constant(element_count) {
        return Some(value);
    }
    let (MachineIntegerType::Int32, MachineBinaryOp::Subtract, [end, start]) =
        element_count.binary()?
    else {
        return None;
    };
    let (end_base, end_shift) = endpoint_base_and_shift(end);
    let (start_base, start_shift) = endpoint_base_and_shift(start);
    crate::kernel::machine_operand_syntax_cmp(end_base, start_base)
        .is_eq()
        .then_some(end_shift - start_shift)
}

/// A constant byte span still written as an endpoint difference, possibly
/// scaled once by an element width. Read only this expression, without facts
/// or rewriting away the endpoints other range rules need. The cast and
/// product use the span's own modular 32-bit arithmetic.
fn structural_constant_byte_span(bytes: &OldMachineTerm) -> Option<u32> {
    crate::instrumentation::record_deterministic_work(1);
    match bytes {
        binary_term!(Int32, Multiply, left, right) => match (left.as_ref(), right.as_ref()) {
            (count, literal_word) if let Some(width) = &literal_word.written_word32_bits() => {
                constant_element_count(count.into())
                    .map(|count| (count as u32).wrapping_mul(constant_u32(*width)))
            }
            (literal_word, count)
                if let Some((crate::kernel::MachineIntegerType::Int32, width)) =
                    &literal_word.written_literal_bits() =>
            {
                constant_element_count(count.into())
                    .map(|count| (count as u32).wrapping_mul(constant_u32(*width)))
            }
            _ => None,
        },
        _ => constant_element_count(bytes.into()).map(|count| count as u32),
    }
}

pub(in crate::kernel) fn signed_byte_sum_is_nonwrapping_views(
    left: MachineOperandView<'_>,
    right: MachineOperandView<'_>,
    sum: MachineOperandView<'_>,
    mut proves_signed_less_equal: impl FnMut(MachineOperandView<'_>, MachineOperandView<'_>) -> bool,
) -> bool {
    let zero = OldMachineTerm::constant(0);
    proves_signed_less_equal(MachineOperandView::Old(&zero), left)
        && proves_signed_less_equal(MachineOperandView::Old(&zero), right)
        && proves_signed_less_equal(left, sum)
}

impl PureFactContext {
    /// A validity premise frames only across a lifetime-preserving, value-
    /// preserving memory edge. Value equalities alone are never authority.
    pub(crate) fn has_memory_read_defined_evidence(
        &self,
        memory: &SymbolicMemory,
        point: &crate::kernel::program_point::PathLink,
        pointer: &Address,
        value_type: ProgramType,
    ) -> bool {
        crate::instrumentation::record_deterministic_work(1);
        if self.memory_read_defined_facts.is_empty() {
            return false;
        }
        let evidence_at = |candidate: &Address| {
            let key = (
                crate::kernel::api::canonicalize_pointer_loads(candidate),
                value_type,
            );
            crate::instrumentation::record_deterministic_work(1);
            let Some(facts) = self.memory_read_defined_facts.get(&key) else {
                return false;
            };
            let exact = Proposition::MemoryReadDefined {
                at: None,
                memory: memory.clone(),
                point: point.clone(),
                pointer: pointer.clone(),
                value_type,
            };
            if facts.contains_key(&exact) {
                return true;
            }
            // Allocation bookkeeping and local cleanup have one adjacent
            // entry. Select its fact by state key, without enumerating
            // other facts about this address. The edge check below must prove
            // that cleanup did not retire this cell.
            let current = crate::kernel::intern_memory_ref(memory);
            if let Some(step) = current.derivation()
                && matches!(
                    step.as_ref(),
                    crate::kernel::MemoryDerivation::HeapAllocationPending { .. }
                        | crate::kernel::MemoryDerivation::HeapAllocationFailed { .. }
                        | crate::kernel::MemoryDerivation::LocalLifetimeEnded { .. }
                )
            {
                let before = step.base();
                let premise = Proposition::MemoryReadDefined {
                    at: None,
                    memory: before.as_ref().clone(),
                    point: crate::kernel::program_point::PathLink::lookup_key(),
                    pointer: candidate.clone(),
                    value_type,
                };
                if facts.contains_key(&premise)
                    && !candidate.blocks_proven_distinct(pointer)
                    && self.pointers_known_equal(candidate, pointer)
                    && crate::kernel::memory_history::typed_read_has_same_memory_source(
                        before,
                        memory,
                        candidate,
                        value_type.byte_width(),
                        self,
                    )
                {
                    return true;
                }
            }
            // A state bucket is not a premise list. A selected source must
            // retain its type, address, lifetime, and value-preserving edge.
            if facts.len() != 1 {
                return false;
            }
            let Some(Proposition::MemoryReadDefined {
                at: None,
                memory: before,
                pointer: source,
                ..
            }) = facts.keys().next()
            else {
                return false;
            };
            if source.blocks_proven_distinct(pointer) || !self.pointers_known_equal(source, pointer)
            {
                return false;
            }
            before == memory
                || before.read_region_identity(source) == memory.read_region_identity(source)
                    && crate::kernel::memory_history::typed_read_has_same_memory_source(
                        before,
                        memory,
                        source,
                        value_type.byte_width(),
                        self,
                    )
        };
        if evidence_at(pointer) {
            return true;
        }
        let storage = self.equality_graph.storage_address(pointer);
        if storage != *pointer && evidence_at(&storage) {
            return true;
        }
        if let Some(coordinate) = self.equality_graph.canonical_pointer(pointer)
            && let Some(offset) = coordinate.offset.to_offset_term()
            && evidence_at(&Address::new(coordinate.representative, offset))
        {
            return true;
        }
        // Explicit source selection may use a nonrepresentative spelling.
        // Cached lengths identify that one source without walking its class.
        self.memory_read_defined_facts.len() == 1
            && self
                .memory_read_defined_facts
                .keys()
                .next()
                .is_some_and(|(source, kind)| *kind == value_type && evidence_at(source))
    }

    /// Typed read validity requires initialization as well as a live range.
    /// Specification evaluation and value equalities alone cannot initialize bytes.
    pub(crate) fn proves_memory_read_defined(
        &self,
        memory: &SymbolicMemory,
        point: &crate::kernel::program_point::PathLink,
        pointer: &Address,
        value_type: ProgramType,
    ) -> bool {
        if self.has_memory_read_defined_evidence(memory, point, pointer, value_type) {
            return true;
        }
        let initialized_cell = |address: &Address| {
            memory
                .known_value(address)
                .is_some_and(|value| value_type.read_cell(&value).is_some())
                && !memory.is_ended_local_address(address)
                && !memory.is_deallocated_heap_address(address, self)
                && !memory.is_uninitialized_heap_address(address, value_type.byte_width(), self)
        };
        if initialized_cell(pointer) {
            return true;
        }
        // The equality index selects one concrete storage anchor, including
        // its affine offset. Do not enumerate alternative address spellings.
        let storage = self.equality_graph.storage_address(pointer);
        // Viewability establishes an address range, not initialized contents.
        // A typed read can span several cached cells (for example a pointer
        // in a struct represented by 32-bit cells). Inspect only its selected
        // bytes, never the cache or memory history. Specification evaluation
        // below still checks the typed value, bounds, and lifetime.
        let initialized_bytes = |address: &Address| {
            let width = value_type.byte_width();
            if memory.has_initialized_bytes_at(address, width) {
                return true;
            }
            let mut covered = 0;
            while covered < width {
                crate::instrumentation::record_deterministic_work(1);
                let Some(value) = memory.known_value(&address.offset_by_bytes(covered)) else {
                    return false;
                };
                let bytes = value.byte_width();
                if bytes == 0 {
                    return false;
                }
                covered += bytes.min(width - covered);
            }
            true
        };
        let canonical = self
            .equality_graph
            .canonical_pointer(pointer)
            .and_then(|coordinate| {
                Some(Address::new(
                    coordinate.representative,
                    coordinate.offset.to_offset_term()?,
                ))
            });
        if !initialized_bytes(pointer)
            && (storage == *pointer || !initialized_bytes(&storage))
            && !canonical.as_ref().is_some_and(|address| {
                address != pointer && address != &storage && initialized_bytes(address)
            })
        {
            return false;
        }
        // With no range, alias, or allocation evidence, other materialized
        // cells cannot justify this unknown address. This is also the empty
        // context used by lowering to recognize structurally valid reads.
        if self.condition_facts.is_empty()
            && self.prop_facts.is_empty()
            && self.resource_compositions.is_empty()
            && memory.blocks.is_empty()
        {
            return false;
        }
        // Validity cannot hold without a covering byte range. Check that
        // first: in particular, the empty context used by logical lowering
        // must not resolve aliases across a whole symbolic memory merely to
        // discover that no range was available.
        if !self.proves_memory_access(memory, point, pointer, value_type.byte_width()) {
            return false;
        }
        let paths = crate::kernel::eval::evaluate_spec_memory_load_paths(
            &crate::kernel::ProgramPoint::of_fact(memory, point),
            memory,
            pointer.clone(),
            value_type,
            Vec::new().into(),
            Vec::new(),
            self,
        );
        matches!(paths.as_slice(), [path]
            if matches!(path.outcome, ExpressionOutcome::Value(_))
                // Read equations are certified results of this evaluation,
                // not additional premises the caller must already know.
                && path.facts.iter().all(|fact| fact.is_logical_read_equation()
                    || self.proves_exact(fact.proposition())
                    || crate::kernel::is_load_variable_defining_fact(fact.proposition()))
                && path.obligations.iter().all(|obligation|
                    self.proves_exact(obligation.proposition())
                    || self.proves_atomic_memory_or_resource(obligation.proposition())))
    }

    #[cfg(test)]
    pub(crate) fn reset_proof_aware_pointer_index_queries() {
        PROOF_AWARE_POINTER_INDEX_QUERIES.with(|queries| queries.set(0));
    }

    #[cfg(test)]
    pub(crate) fn proof_aware_pointer_index_queries() -> usize {
        PROOF_AWARE_POINTER_INDEX_QUERIES.with(std::cell::Cell::get)
    }

    pub(crate) fn proves_memory_access(
        &self,
        memory: &SymbolicMemory,
        point: &crate::kernel::program_point::PathLink,
        pointer: &Address,
        byte_width: u32,
    ) -> bool {
        self.proves_memory_loadable(
            memory,
            point,
            pointer,
            &OldMachineTerm::constant(byte_width),
        )
    }

    /// Carry a native liveness range, or a checked subrange, through
    /// memory states. Counts are compared as complete unsigned 64-bit
    /// values; this does not transport byte values. Retirement is checked at
    /// the evidence's address, just as for ordinary read ranges.
    pub(crate) fn proves_native_memory_loadable(
        &self,
        memory: &SymbolicMemory,
        point: &crate::kernel::program_point::PathLink,
        base: &Address,
        bytes: &OldMachineTerm,
    ) -> bool {
        // Exact evidence is an indexed lookup even when its address holds
        // many other views. Choosing a different premise belongs to search.
        crate::instrumentation::record_deterministic_work(1);
        if self.contains_assumed_exact(&Proposition::memory_loadable(
            memory,
            point.clone(),
            base.clone(),
            crate::kernel::StoredMachineTerm::new(
                crate::kernel::MachineIntegerType::UInt64,
                bytes.clone(),
            ),
            true,
        )) {
            return true;
        }

        if bytes.uint64_as_const() == Some(0) {
            return true;
        }
        // A constant count inside the base's own allocation is live by the
        // block rules the 32-bit prover uses; both read only that block.
        if let Some(count) = bytes.uint64_as_const()
            && let Ok(count) = u32::try_from(count)
            && (memory.access_in_bounds(base, count)
                || self.proves_access_from_memory_block(memory, base, count))
        {
            return true;
        }
        // A count no larger than a 32-bit constant range at this base names
        // bytes inside that range, which the narrow prover carries through
        // states. It is consulted only when this base indexes such a
        // range, so a refusal stays independent of other addresses' facts.
        let literal_cover = self
            .string_literal_loadable_span(memory, base)
            .filter(|(origin, _)| self.pointers_known_equal(base, origin))
            .and_then(|(_, size)| size.as_const());
        let narrow_cover = self
            .memory_loadable_exact_candidates_for_base(base)
            .filter_map(|fact| match fact {
                Proposition::MemoryLoadable {
                    bytes, wide: false, ..
                } => match bytes.old_form() {
                    literal_word
                        if let Some((crate::kernel::MachineIntegerType::Int32, held)) =
                            &literal_word.written_literal_bits() =>
                    {
                        Some(constant_u32(*held))
                    }
                    _ => None,
                },
                _ => None,
            })
            .chain(literal_cover)
            .max();
        if let Some(held) = narrow_cover
            && (bytes
                .uint64_as_const()
                .is_some_and(|count| count <= u64::from(held))
                || self.decide_boolean_operand(
                    StoredConditionTerm::uint64_less_equal(
                        bytes.clone(),
                        OldMachineTerm::uint64_constant(u64::from(held)),
                    )
                    .producer_view(),
                ) == Some(true))
            && self.proves_memory_loadable(memory, point, base, &OldMachineTerm::constant(held))
        {
            return true;
        }
        let prefix = self
            .memory_loadable_exact_candidates_for_base(base)
            .any(|fact| {
                let Proposition::MemoryLoadable {
                    memory: before,
                    base: source_base,
                    bytes: source_bytes,
                    wide: true,
                    ..
                } = fact
                else {
                    return false;
                };
                crate::instrumentation::record_deterministic_work(1);
                source_base == base
                    && (source_bytes.old_form() == bytes
                        || self.decide_boolean_operand(
                            StoredConditionTerm::uint64_less_equal(
                                bytes.clone(),
                                source_bytes.old_form().clone(),
                            )
                            .producer_view(),
                        ) == Some(true))
                    && before.read_region_identity(source_base) == memory.read_region_identity(base)
                    && memory_range_still_available(before, memory, source_base, self)
            });
        if prefix {
            return true;
        }
        // A cursor commonly advances from an exact parent offset, or from
        // offset zero in its symbolic block. Query only those structural
        // anchors; do not enumerate the other views in the block.
        let mut offsets = vec![base.offset.clone(), AddressOffset::constant(0)];
        if let OffsetView::Add(left, right) = base.offset.view() {
            offsets.push(left.clone());
            offsets.push(right.clone());
        }
        let mut seen = Vec::new();
        for offset in offsets {
            if seen.contains(&offset) {
                continue;
            }
            seen.push(offset.clone());
            let anchor = base.with_offset(offset);
            if self
                .memory_loadable_exact_candidates_for_base(&anchor)
                .any(|fact| self.native_loadable_subrange_from(fact, memory, base, bytes))
            {
                return true;
            }
        }
        // Explicit transport selects one source view. A lone source can
        // therefore cover a shifted constant base even when normalization
        // has removed the structural parent. Inspect at most two entries to
        // recognize this case, never scan an ambient block's ranges.
        let mut candidates = self.memory_loadable_candidates_for_base(base);
        let first = candidates.next();
        match (first, candidates.next()) {
            (Some(source), None) => self.native_loadable_subrange_from(source, memory, base, bytes),
            _ => false,
        }
    }

    fn native_loadable_subrange_from(
        &self,
        fact: &Proposition,
        memory: &SymbolicMemory,
        base: &Address,
        bytes: &OldMachineTerm,
    ) -> bool {
        crate::instrumentation::record_deterministic_work(1);
        let Proposition::MemoryLoadable {
            memory: before,
            base: source,
            bytes: held,
            wide: true,
            ..
        } = fact
        else {
            return false;
        };
        if base.blocks_proven_distinct(source) {
            return false;
        }
        // The source is selected already. Align these two addresses through
        // the maintained graph instead of trying every spelling of the query.
        let aligned = self.loadable_query_at_source(base, source);
        let Some(delta) = self.shared_wide_element_index_of_access(&aligned, source, 1) else {
            return false;
        };
        self.decide_boolean_operand(
            wide_index_comparison(
                CompareRelation::LessEqual,
                delta.operand_view(),
                MachineOperandView::Old(&OldMachineTerm::uint64_constant(i64::MAX as u64)),
            )
            .producer_view(),
        ) == Some(true)
            && self.decide_boolean_operand(
                wide_index_comparison(
                    CompareRelation::LessEqual,
                    delta.operand_view(),
                    held.operand_view(),
                )
                .producer_view(),
            ) == Some(true)
            && self.window_fits_after(delta.operand_view(), bytes, held.old_form())
            && before.read_region_identity(source) == memory.read_region_identity(source)
            && memory_range_still_available(before, memory, source, self)
    }

    /// Whether `bytes` from `delta` stay inside `held`, given `delta <= held`.
    /// A window `p[a..b]` can instead use its own bounds `a <= b <= held`
    /// when the direct subtraction comparison is not decided.
    fn window_fits_after(
        &self,
        delta: MachineOperandView<'_>,
        bytes: &OldMachineTerm,
        held: &OldMachineTerm,
    ) -> bool {
        let remaining = wide_index_binary(
            MachineBinaryOp::Subtract,
            MachineOperandView::Old(held),
            delta,
        );
        if self.decide_boolean_operand(
            wide_index_comparison(
                CompareRelation::LessEqual,
                MachineOperandView::Old(bytes),
                remaining.operand_view(),
            )
            .producer_view(),
        ) == Some(true)
        {
            return true;
        }
        let OldMachineTerm::RetainedBinary {
            op: MachineBinaryOp::Subtract,
            format: MachineIntegerType::UInt64,
            left: end,
            right: start,
        } = bytes
        else {
            return false;
        };
        MachineOperandView::Old(start).retain(MachineIntegerType::UInt64)
            == delta.retain(MachineIntegerType::UInt64)
            && self.decide_boolean_operand(
                wide_index_comparison(
                    CompareRelation::LessEqual,
                    delta,
                    MachineOperandView::Old(end),
                )
                .producer_view(),
            ) == Some(true)
            && self.decide_boolean_operand(
                StoredConditionTerm::uint64_less_equal(end.as_ref().clone(), held.clone())
                    .producer_view(),
            ) == Some(true)
    }

    pub(crate) fn proves_memory_loadable(
        &self,
        memory: &SymbolicMemory,
        point: &crate::kernel::program_point::PathLink,
        base: &Address,
        bytes: &OldMachineTerm,
    ) -> bool {
        // The loadable prover is the one consumer of the extended DAG
        // bridging: a loadability fact carrying one memory state must
        // discharge a load carrying another. Scoping the power here
        // keeps execution pruning and solve planning byte-identical to the
        // pre-arc path (see api.rs).
        let proved = crate::kernel::api::with_extended_dag_bridging(|| {
            self.proves_memory_loadable_inner(memory, point, base, bytes)
        });
        if proved {
            record_implicit_consulted_premises(
                self,
                &Proposition::memory_loadable(
                    memory,
                    point.clone(),
                    base.clone(),
                    bytes.clone().into(),
                    false,
                ),
            );
        }
        proved
    }

    fn proves_memory_loadable_inner(
        &self,
        memory: &SymbolicMemory,
        point: &crate::kernel::program_point::PathLink,
        base: &Address,
        bytes: &OldMachineTerm,
    ) -> bool {
        // Exact evidence is an indexed lookup even when its address holds
        // many other views. Choosing a different premise belongs to search.
        crate::instrumentation::record_deterministic_work(1);
        if self.contains_assumed_exact(&Proposition::memory_loadable(
            memory,
            point.clone(),
            base.clone(),
            bytes.clone().into(),
            false,
        )) {
            return true;
        }

        let _id_scope = PureFactContextIdScope::enter(self);
        // A loadability claim quantifies over the bytes in the range.  An
        // empty range has no accesses to justify, irrespective of whether
        // its base currently names a live block.
        if bytes.as_const() == Some(0) {
            return true;
        }
        if bytes
            .as_const()
            .is_some_and(|bytes| memory.access_in_bounds(base, bytes))
        {
            return true;
        }
        if let Some(byte_width) = bytes.as_const()
            && self.proves_access_from_memory_block(memory, base, byte_width)
        {
            return true;
        }
        // Candidate lookup uses structural and canonical address keys. It
        // never restates the query at every alias to discover a source view.
        if self
            .memory_loadable_candidates_for_base(base)
            .any(|proposition| {
                crate::instrumentation::record_deterministic_work(1);
                let Proposition::MemoryLoadable {
                    memory: range_memory,
                    base: range_base,
                    bytes: range_bytes,
                    wide: false,
                    ..
                } = proposition
                else {
                    return false;
                };

                memory_range_still_available(range_memory, memory, range_base, self)
                    && self.proves_loadable_region_from_structural_range(
                        range_base,
                        range_bytes.old_form(),
                        base,
                        bytes,
                    )
            })
        {
            return true;
        }

        if self
            .adjacent_loadable_region_facts(memory, point, base, bytes)
            .is_some()
        {
            return true;
        }

        // One whole element of a wide range that is live: the access is at
        // an exact unsigned 64-bit index `i` from the fact's base, with
        // `i < n` where the fact counts `n` elements of this width, and
        // `n` within the object-size limit, which makes the index's byte
        // offset exact.
        if let Some(width) = bytes.as_const().filter(|width| *width > 0)
            && self.memory_loadable_candidates_for_base(base).any(|fact| {
                crate::instrumentation::record_deterministic_work(1);
                let Proposition::MemoryLoadable {
                    memory: range_memory,
                    base: range_base,
                    bytes: range_bytes,
                    wide: true,
                    ..
                } = fact
                else {
                    return false;
                };
                let Some(elements) =
                    crate::kernel::wide_loadable_element_count(range_bytes.old_form(), width)
                else {
                    return false;
                };
                let Some(index) = self.shared_wide_element_index_of_access(base, range_base, width)
                else {
                    return false;
                };
                let limit = OldMachineTerm::uint64_constant(i64::MAX as u64 / u64::from(width));
                memory_range_still_available(range_memory, memory, range_base, self)
                    && self.decide_boolean_operand(
                        wide_index_comparison(
                            CompareRelation::LessThan,
                            index.operand_view(),
                            MachineOperandView::Old(elements),
                        )
                        .producer_view(),
                    ) == Some(true)
                    && self.decide_boolean_operand(
                        StoredConditionTerm::uint64_less_equal(elements.clone(), limit)
                            .producer_view(),
                    ) == Some(true)
            })
        {
            return true;
        }

        if self.proves_memory_loadable_for_memory_resolution(memory, point, base, bytes) {
            return true;
        }

        let mut ranges = self
            .memory_loadable_candidates_for_base(base)
            .filter_map(|proposition| {
                let Proposition::MemoryLoadable {
                    memory: range_memory,
                    base: range_base,
                    bytes: range_bytes,
                    wide: false,
                    ..
                } = proposition
                else {
                    return None;
                };
                memory_range_still_available(range_memory, memory, range_base, self).then(|| {
                    let preferred = bytes.as_const() == Some(4)
                        && self
                            .pointer_element_index_from_base_for_memory_resolution(
                                base,
                                range_base,
                                bytes.as_const().unwrap_or(4),
                            )
                            .is_some();
                    (preferred, range_base, range_bytes)
                })
            })
            .collect::<Vec<_>>();
        ranges.sort_by_key(|(preferred, _, _)| !preferred);
        ranges.into_iter().any(|(_, range_base, range_bytes)| {
            self.proves_loadable_region_from_range(range_base, range_bytes.old_form(), base, bytes)
        }) || bytes.as_const() == Some(4)
            && crate::kernel::api::contract_certification::quantified_int32_fact_certifies_loadable_cell(
                self, memory, base,
            )
    }

    /// A loadable prefix followed immediately by another loadable region
    /// certifies their concatenation. This is the range form produced when a
    /// store initializes the next cell of an already-initialized prefix.
    pub(crate) fn adjacent_loadable_region_facts(
        &self,
        memory: &SymbolicMemory,
        point: &crate::kernel::program_point::PathLink,
        base: &Address,
        bytes: &OldMachineTerm,
    ) -> Option<Vec<Proposition>> {
        let compatible_by_memory = |fact_memory: &SymbolicMemory, fact_base: &Address| {
            fact_memory == memory
                // Stores change cell contents, not whether the surrounding
                // stack blocks or heap allocations are live. Pointer terms
                // retain their source state, so a stored-to index field
                // cannot silently retarget the earlier region.
                || (fact_memory.blocks.get(&fact_base.base)
                    == memory.blocks.get(&fact_base.base)
                    && fact_memory.forgotten.ended_local_blocks == memory.forgotten.ended_local_blocks
                    && fact_memory.heap == memory.heap)
                || memory_range_still_available(fact_memory, memory, fact_base, self)
                || crate::kernel::api::memories_canonically_equal(fact_memory, memory)
        };
        // The memory history connects the fact's point to this one with no
        // step that could end the block's lifetime.
        let compatible = |fact_memory: &SymbolicMemory,
                          fact_point: &crate::kernel::program_point::PathLink,
                          fact_base: &Address| {
            compatible_by_memory(fact_memory, fact_base)
                || crate::kernel::memory_history::liveness_preserved_between_points(
                    fact_point,
                    point,
                    &fact_base.base,
                ) == Some(true)
        };
        let equal = |left: &OldMachineTerm, right: &OldMachineTerm| {
            let left = self.simplify_bitvector_under_assumptions(left);
            let right = self.simplify_bitvector_under_assumptions(right);
            left == right
                || self.decide_boolean_operand(
                    StoredConditionTerm::from_written_machine_comparison(
                        MachineIntegerType::Int32,
                        CompareRelation::Equal,
                        [&left, &right],
                    )
                    .producer_view(),
                ) == Some(true)
                || crate::kernel::reasoning::bitvector_terms_proven_equal_for_memory_resolution(
                    &left, &right, self,
                )
        };
        let mut regions = self
            .memory_loadable_candidates_for_base(base)
            .filter_map(|fact| {
                let Proposition::MemoryLoadable {
                    memory: fact_memory,
                    point: fact_point,
                    base: fact_base,
                    bytes: fact_bytes,
                    wide: false,
                    ..
                } = fact
                else {
                    return None;
                };
                (fact_base.base == base.base && compatible(fact_memory, fact_point, fact_base))
                    .then(|| {
                        (
                            Some(fact),
                            crate::kernel::api::canonicalize_pointer_loads(fact_base),
                            fact_bytes.clone(),
                            fact_memory == memory
                                || crate::kernel::api::memories_canonically_equal(
                                    fact_memory,
                                    memory,
                                ),
                        )
                    })
            })
            .collect::<Vec<_>>();
        // A materialized cell is selected at the requested address, never
        // by enumerating the memory's unrelated cells, runs or union fields.
        let cell_region = |pointer: &Address| {
            memory
                .cells
                .contiguous_bytes_at(pointer)
                .filter(|width| *width > 0)
                .map(|width| {
                    (
                        None,
                        pointer.clone(),
                        crate::kernel::StoredMachineTerm::from(width),
                        true,
                    )
                })
        };
        regions.extend(cell_region(base));
        let base = crate::kernel::api::canonicalize_pointer_loads(base);
        for (prefix_fact, prefix_base, prefix_bytes, prefix_current) in &regions {
            let prefix_starts_at_goal = prefix_base == &base
                || crate::kernel::reasoning::pointers_proven_equal_for_memory_resolution(
                    prefix_base,
                    &base,
                    self,
                )
                || shared_pointer_byte_offset_from_base(prefix_base, &base).is_some_and(|offset| {
                    self.byte_operands_equal(
                        offset.operand_view(),
                        MachineOperandView::Old(&OldMachineTerm::constant(0)),
                    )
                });
            if !prefix_starts_at_goal {
                continue;
            }
            // The prefix names its endpoint, so read suffix evidence at
            // that key instead of pairing it with every range in the block.
            let endpoint = prefix_bytes
                .as_const()
                .map(|width| base.offset_by_bytes(width))
                .or_else(|| {
                    int32_element_count_from_bytes(prefix_bytes.old_form())
                        .map(|count| base.offset_by_int32_elements(count))
                });
            let Some(endpoint) = endpoint else {
                continue;
            };
            let mut suffixes = self
                .memory_loadable_candidates_for_base(&endpoint)
                .filter_map(|fact| {
                    let Proposition::MemoryLoadable {
                        memory: before,
                        base: address,
                        bytes: span,
                        wide: false,
                        ..
                    } = fact
                    else {
                        return None;
                    };
                    compatible_by_memory(before, address).then(|| {
                        (
                            Some(fact),
                            crate::kernel::api::canonicalize_pointer_loads(address),
                            span.clone(),
                            before == memory
                                || crate::kernel::api::memories_canonically_equal(before, memory),
                        )
                    })
                })
                .collect::<Vec<_>>();
            suffixes.extend(cell_region(&endpoint));
            for (suffix_fact, suffix_base, suffix_bytes, suffix_current) in &suffixes {
                if prefix_fact.is_some() && prefix_fact == suffix_fact {
                    continue;
                }
                // Historical proposition facts cannot be concatenated with
                // each other to manufacture a fact at the current state.
                // The cross-state case is specifically an earlier prefix
                // extended by a cell materialized by the current store.
                if prefix_fact.is_some()
                    && suffix_fact.is_some()
                    && !(*prefix_current && *suffix_current)
                {
                    continue;
                }
                let byte_adjacent = if let Some(width) = prefix_bytes.as_const() {
                    // A concrete byte span is an unsigned mathematical
                    // distance, not its signed 32-bit residue. Match the
                    // actual pointer, including spans above INT32_MAX.
                    let expected = base.offset_by_bytes(width);
                    suffix_base == &expected
                        || crate::kernel::reasoning::pointers_proven_equal_for_memory_resolution(
                            suffix_base,
                            &expected,
                            self,
                        )
                } else {
                    shared_pointer_byte_offset_from_base(suffix_base, &base).is_some_and(
                        |suffix_start| {
                            self.byte_operands_equal(
                                suffix_start.operand_view(),
                                prefix_bytes.operand_view(),
                            )
                        },
                    )
                };
                let byte_concatenation = byte_adjacent
                    && equal(
                        bytes,
                        &OldMachineTerm::add(
                            prefix_bytes.old_form().clone(),
                            suffix_bytes.old_form().clone(),
                        ),
                    );
                let element_concatenation = int32_element_count_from_bytes(prefix_bytes.old_form())
                    .zip(int32_element_count_from_bytes(suffix_bytes.old_form()))
                    .zip(int32_element_count_from_bytes(bytes))
                    .is_some_and(|((prefix_count, suffix_count), goal_count)| {
                        if !self.assumed_span_covers_its_element_count((&prefix_count).into(), 4)
                            || !self
                                .assumed_span_covers_its_element_count((&suffix_count).into(), 4)
                        {
                            return false;
                        }
                        let expected_suffix = base.offset_by_int32_elements(prefix_count.clone());
                        (suffix_base == &expected_suffix
                        || crate::kernel::reasoning::pointers_proven_equal_for_memory_resolution(
                            suffix_base,
                            &expected_suffix,
                            self,
                        ))
                        && equal(&goal_count, &OldMachineTerm::add(prefix_count, suffix_count))
                    });
                if byte_concatenation || element_concatenation {
                    return Some(
                        [*prefix_fact, *suffix_fact]
                            .into_iter()
                            .flatten()
                            .cloned()
                            .collect(),
                    );
                }
            }
        }
        None
    }

    pub(crate) fn proves_memory_loadable_for_memory_resolution(
        &self,
        memory: &SymbolicMemory,
        point: &crate::kernel::program_point::PathLink,
        base: &Address,
        bytes: &OldMachineTerm,
    ) -> bool {
        // Exact evidence is an indexed lookup even when its address holds
        // many other views. Choosing a different premise belongs to search.
        crate::instrumentation::record_deterministic_work(1);
        if self.contains_assumed_exact(&Proposition::memory_loadable(
            memory,
            point.clone(),
            base.clone(),
            bytes.clone().into(),
            false,
        )) {
            return true;
        }

        if bytes
            .as_const()
            .is_some_and(|bytes| memory.access_in_bounds(base, bytes))
        {
            return true;
        }
        if let Some((origin, extent)) = self.string_literal_loadable_span(memory, base)
            && self.proves_loadable_region_from_structural_range(&origin, extent, base, bytes)
        {
            return true;
        }
        if bytes.as_const() == Some(4)
            && crate::kernel::api::contract_certification::quantified_int32_fact_certifies_loadable_cell(
                self, memory, base,
            )
        {
            return true;
        }
        self.memory_loadable_candidates_for_base(base)
            .any(|proposition| {
                let Proposition::MemoryLoadable {
                    memory: range_memory,
                    base: range_base,
                    bytes: range_bytes,
                    wide: false,
                    ..
                } = proposition
                else {
                    return false;
                };
                if !memory_range_still_available(range_memory, memory, range_base, self) {
                    return false;
                }
                if self.same_base_and_loadable_span_match(
                    range_base,
                    range_bytes.old_form(),
                    base,
                    bytes,
                ) {
                    return true;
                }
                let Some(byte_width) = bytes.as_const() else {
                    return false;
                };
                let Some(element_count) =
                    element_count_from_bytes(range_bytes.old_form(), byte_width)
                else {
                    return false;
                };
                if !self.assumed_span_covers_its_element_count((&element_count).into(), byte_width)
                {
                    return false;
                }
                pointer_in_range_for_memory_resolution(
                    base,
                    range_base,
                    &OldMachineTerm::constant(0),
                    &element_count,
                    byte_width,
                    self,
                )
            })
    }

    /// Select the literal through the query's block or its indexed storage
    /// spelling. Only the block in the requested snapshot licenses the span.
    fn string_literal_loadable_span<'m>(
        &self,
        memory: &'m SymbolicMemory,
        base: &Address,
    ) -> Option<(Address, &'m OldMachineTerm)> {
        let block = if matches!(base.base, AddressBase::StringLiteral { .. }) {
            base.base.clone()
        } else {
            self.equality_graph.indexed_storage_block(base)?
        };
        if !matches!(block, AddressBase::StringLiteral { .. }) {
            return None;
        }
        let extent = memory
            .blocks
            .get(&block)
            .filter(|entry| entry.is_read_only())?;
        Some((
            Address::new(block, AddressOffset::constant(0)),
            extent.size(),
        ))
    }

    fn nonwrapping_signed_byte_sum_end(
        &self,
        left: MachineOperandView<'_>,
        right: &OldMachineTerm,
    ) -> Option<SharedMachineIntegerTerm> {
        let left = self.simplify_machine_operand_under_assumptions(left, MachineIntegerType::Int32);
        let right = self.simplify_machine_operand_under_assumptions(
            MachineOperandView::Old(right),
            MachineIntegerType::Int32,
        );
        let sum = self.simplify_machine_operand_under_assumptions(
            index_binary(
                MachineBinaryOp::Add,
                left.operand_view(),
                right.operand_view(),
            )
            .operand_view(),
            MachineIntegerType::Int32,
        );
        signed_byte_sum_is_nonwrapping_views(
            left.operand_view(),
            right.operand_view(),
            sum.operand_view(),
            |lower, upper| {
                self.decide_boolean_operand(
                    index_comparison(CompareRelation::LessEqual, lower, upper).producer_view(),
                ) == Some(true)
            },
        )
        .then_some(sum)
    }

    /// Preserve same-block range expressions: their written endpoint guards
    /// refer to those terms, not to a reassociated affine difference. Equality
    /// can replace an exact selected address; otherwise only a different block
    /// needs the indexed coordinate projection.
    fn loadable_query_at_source(&self, query: &Address, source: &Address) -> Address {
        if self.pointers_known_equal(query, source) {
            source.clone()
        } else if query.base == source.base {
            query.clone()
        } else {
            self.equality_graph
                .pointer_at_base(query, source)
                .unwrap_or_else(|| query.clone())
        }
    }

    /// Callers establish that the source range is available in the relevant
    /// state before comparing its base and 32-bit byte span.
    fn same_base_and_loadable_span_match(
        &self,
        range_base: &Address,
        range_bytes: &OldMachineTerm,
        base: &Address,
        bytes: &OldMachineTerm,
    ) -> bool {
        range_base == base
            && (structural_constant_byte_span(range_bytes)
                .zip(structural_constant_byte_span(bytes))
                .is_some_and(|(left, right)| left == right)
                || crate::kernel::reasoning::int32_values_proven_equal_for_memory_resolution(
                    range_bytes,
                    bytes,
                    self,
                ))
    }

    fn proves_loadable_region_from_structural_range(
        &self,
        range_base: &Address,
        range_bytes: &OldMachineTerm,
        base: &Address,
        bytes: &OldMachineTerm,
    ) -> bool {
        if base.blocks_proven_distinct(range_base) {
            return false;
        }
        let aligned = self.loadable_query_at_source(base, range_base);
        let base = &aligned;

        if self.same_base_and_loadable_span_match(range_base, range_bytes, base, bytes) {
            return true;
        }
        if let Some(byte_width) = bytes.as_const()
            // A 64-bit index keeps its own form in the pointer; against
            // this 32-bit count it is read as one where it is proved to fit.
            && let Some(index) = base
                .shared_element_index_from_base_with_width(range_base, byte_width)
                .or_else(|| {
                    crate::kernel::reasoning::shared_element_index_from_offset_with_facts(
                        &base.offset_from_base(range_base)?,
                        byte_width,
                        self,
                    )
                })
            && let Some(element_count) = element_count_from_bytes(range_bytes, byte_width)
            // Every branch below reads the assumed span as `element_count`
            // elements and compares an index against it in signed arithmetic.
            // That reading is the fact's meaning only while the span is a
            // valid byte span; a wrapped one covers fewer bytes than its
            // count claims, and the cell would come from nothing.
            && self.assumed_span_covers_its_element_count((&element_count).into(), byte_width)
        {
            let lower = index_comparison(
                CompareRelation::LessEqual,
                MachineOperandView::Old(&OldMachineTerm::constant(0)),
                index.operand_view(),
            );
            let upper = index_comparison(
                CompareRelation::LessThan,
                index.operand_view(),
                MachineOperandView::Old(&element_count),
            );
            if self.selected_stored_comparison_value(&lower) == Some(true)
                && self.selected_stored_comparison_value(&upper) == Some(true)
            {
                return true;
            }
            if let Some(index_constant) =
                super::exact_signed_constant_view(index.operand_view(), self)
            {
                if let Some(element_count) = signed_bitvector_constant(&element_count) {
                    return 0 <= index_constant && index_constant < element_count;
                }
                if 0 <= index_constant
                    && self.has_exact_order_path_views(
                        index.operand_view(),
                        MachineOperandView::Old(&element_count),
                        true,
                    )
                {
                    return true;
                }
            }
            if let (
                Some((
                    MachineIntegerType::Int32,
                    MachineBinaryOp::Subtract,
                    [target_index, range_start],
                )),
                binary_term!(Int32, Subtract, range_end, count_start),
            ) = (index.operand_view().binary(), &element_count)
                && checked_scalar_facts::ScalarOperandKey::new(range_start)
                    == checked_scalar_facts::ScalarOperandKey::new(MachineOperandView::Old(
                        count_start,
                    ))
                && self.has_exact_order_path_views(range_start, target_index, false)
                && self.has_exact_order_path_views(
                    target_index,
                    MachineOperandView::Old(range_end),
                    true,
                )
            {
                return true;
            }
        }
        if self.proves_loadable_subrange_by_element_endpoints(range_base, range_bytes, base, bytes)
        {
            return true;
        }
        let Some(byte_offset) = shared_pointer_byte_offset_from_base(base, range_base) else {
            return false;
        };
        let Some(access_end) =
            self.nonwrapping_signed_byte_sum_end(byte_offset.operand_view(), bytes)
        else {
            return false;
        };
        self.decide_boolean_operand(
            index_comparison(
                CompareRelation::LessEqual,
                access_end.operand_view(),
                MachineOperandView::Old(range_bytes),
            )
            .producer_view(),
        ) == Some(true)
    }

    /// Range narrowing: a goal range the stated order facts place inside an
    /// assumed loadable range is loadable.
    ///
    /// This is the one rule here whose goal span may stay symbolic. Every
    /// other route needs a constant byte width, which is why a single cell
    /// inside `loadable(p[a..b])` is found while the range `p[c..d]` inside
    /// the same fact is not: a segment `p[x..y]` lowers to the base
    /// `p + x * w` and the byte count `(y - x) * w`, so a symbolic upper
    /// endpoint leaves a symbolic product behind.
    ///
    /// Read both spans at element granularity — the granularity the cell
    /// rules above already use — and the endpoints come back exactly: the
    /// fact covers elements `a..b`, the goal names elements `c..d`, and the
    /// pointer offset says where `c` sits relative to `a`. The rule then
    /// concludes `loadable(p[c..d])` from `loadable(p[a..b])` and the order
    /// facts `a <= c`, `c <= d`, `d <= b`.
    ///
    /// The endpoints come back through [`element_count_endpoints`], so a range
    /// written from `0` reads the same way as any other. Its count term has the
    /// start folded out of it — `n - 0` is `n` — and taking that folded term
    /// for the count itself, with no start, would leave the rule unable to
    /// narrow `loadable(p[0..n])`, which is how a C contract usually states a
    /// range. The pointer offset is compared the same way: it has to be the
    /// difference of the two start endpoints, asked for through the folding
    /// constructor, so the comparison is between one canonical spelling and
    /// another rather than between two term shapes.
    ///
    /// Soundness, in the arithmetic the terms are actually written in. An
    /// span is a `OldMachineTerm`: `(b - a) * w` is modular, so reading the
    /// fact as "the elements `a..b`" is only legitimate while that product is
    /// the true count of bytes. The rule therefore requires the assumed fact's
    /// own byte-count guards —
    /// [`crate::kernel::memory_range_byte_count_span`], the one definition
    /// of "this element range is a valid 32-bit byte span": `a <= b` signed,
    /// and `(b - a) <= u32::MAX / w` unsigned. With those established,
    /// `0 <= b - a` and `(b - a) * w` does not wrap, so the fact's span is
    /// exactly `(b - a) * w` bytes from `p + a * w`.
    ///
    /// The goal's guards then follow rather than being asked for again.
    /// `a <= c`, `c <= d`, `d <= b` give `0 <= d - c <= b - a` with no
    /// intermediate wrap, because each difference is bounded by `b - a`, which
    /// is itself nonnegative and small enough that `(b - a) * w` fits; so
    /// `(d - c) * w <= (b - a) * w` as true integers, `(d - c) * w` does not
    /// wrap either, and `(c - a) * w + (d - c) * w = (d - a) * w <= (b - a) * w`.
    /// The goal's byte interval is therefore a sub-interval of the fact's, at
    /// the same width and in the same block, and every byte it names the fact
    /// already covers.
    ///
    /// `c <= d` is required rather than assumed, so a reversed goal range is
    /// refused instead of being read as a negative span. An empty goal range
    /// (`c == d`) is accepted and claims nothing, matching the empty-range case
    /// in `proves_memory_loadable_inner`. No product is rescaled and no new
    /// byte count is formed: `(d - c) * w` is the goal's own lowered span.
    /// The state side condition stays with the caller, which has already
    /// established that the assumed range is still available in the goal's
    /// memory.
    ///
    /// The fits guard is what makes this rule self-contained. Without it a
    /// wrapped assumed span — `loadable(v[0..n])` at `n == 1 << 30`, whose
    /// `n * 4` is `0` — would be a vacuously true premise that narrowing could
    /// turn into a real one. The sibling cell rules above still read a wrapped
    /// span as its element count, and a witness for that is
    /// `mdtests/wrapped_viewable_span_is_not_a_cell.md`, quarantined.
    fn proves_loadable_subrange_by_element_endpoints(
        &self,
        range_base: &Address,
        range_bytes: &OldMachineTerm,
        base: &Address,
        bytes: &OldMachineTerm,
    ) -> bool {
        if crate::kernel::assumptions::reasoning_interrupted() {
            return false;
        }
        if range_base.base != base.base {
            return false;
        }
        // A range of one-byte elements lowers its span unscaled — the byte
        // count of `p[a..b]` over `uint8` is `b - a` itself — so a span
        // with no width factor is read at byte granularity. The argument
        // below holds at `w = 1` unchanged, and
        // `assumed_range_is_a_valid_byte_span` already answers for it.
        let element_width = scaled_span_element_width(bytes).unwrap_or(1);
        if scaled_span_element_width(range_bytes).unwrap_or(1) != element_width {
            return false;
        }
        let (Some(goal_count), Some(range_count)) = (
            element_count_from_bytes(bytes, element_width),
            element_count_from_bytes(range_bytes, element_width),
        ) else {
            return false;
        };
        let Some(index) = base.shared_element_index_from_base_with_width(range_base, element_width)
        else {
            return false;
        };
        let zero = OldMachineTerm::constant(0);
        let (goal_start, goal_end) = element_count_endpoints(&goal_count, &zero);
        let (range_start, range_end) = element_count_endpoints(&range_count, &zero);
        crate::instrumentation::record_deterministic_work(1);
        // The goal's own byte count names its endpoints; the pointer offset
        // must agree that its start element is the fact's start advanced by
        // that offset. Otherwise the two counts describe unrelated endpoints
        // and nothing follows from comparing them. The offset is built by the
        // same folding constructor the endpoints are read back through, so
        // asking for the difference itself asks the one question in the one
        // spelling both sides already have.
        let offset_agrees = index
            == index_binary(
                MachineBinaryOp::Subtract,
                MachineOperandView::Old(goal_start),
                MachineOperandView::Old(range_start),
            );
        offset_agrees
            && self.proves_element_endpoint_order(range_start, goal_start)
            && self.proves_element_endpoint_order(goal_start, goal_end)
            && self.proves_element_endpoint_order(goal_end, range_end)
            && self.assumed_range_is_a_valid_byte_span(
                range_start.into(),
                range_end.into(),
                element_width,
            )
    }

    /// Whether the assumed range is established here to be a valid 32-bit byte
    /// span — the side condition
    /// [`crate::kernel::memory_range_byte_count_span`] states wherever a
    /// contract supplies a range.
    ///
    /// Constant endpoints are decided by that shared definition, so a constant
    /// range cannot be read one way here and another way in a contract.
    ///
    /// Symbolic endpoints need the element count `b - a` pinned to
    /// `0..=limit`, where `limit` is
    /// [`crate::kernel::memory_range_element_count_limit`] — the same bound the
    /// shared `fits` guard uses, read from the same place. The guard itself is
    /// an unsigned comparison, and Click's surface has no unsigned comparison
    /// to write it with; these two signed facts imply it and a proof can state
    /// both, which is the spelling
    /// [`crate::kernel::memory_range_element_count_guards`] states them in.
    /// `0 <= b - a` is the load-bearing one: without it `a = INT_MIN`,
    /// `b = INT_MAX` satisfies `a <= b` and `b - a <= limit` while `b - a` is
    /// really `-1` and the span has wrapped.
    fn assumed_range_is_a_valid_byte_span(
        &self,
        start: MachineOperandView<'_>,
        end: MachineOperandView<'_>,
        element_width: u32,
    ) -> bool {
        crate::instrumentation::record_deterministic_work(1);
        // One-byte elements: the span is the count, unscaled, so no product
        // can wrap and the fact's byte count is already exact. There is
        // nothing for a proof to establish, and the signed index comparison
        // the readers make handles a count whose bit pattern is negative.
        if element_width == 1 {
            return true;
        }
        match crate::kernel::memory_range_byte_count_span_views(start, end, element_width) {
            crate::kernel::MemoryRangeSpan::ConstantValid => true,
            crate::kernel::MemoryRangeSpan::ConstantInvalid { .. } => false,
            crate::kernel::MemoryRangeSpan::Guards(guards) => {
                // The shared guards themselves, where the range was stated and
                // so carries them: a contract's own `a <= b` and the unsigned
                // `b - a <= limit` are the definition, and an assumed range
                // brings both. This is the route that lets a range fact be
                // used at element granularity without the proof restating a
                // bound the range already promised.
                if guards.iter().all(|guard| self.proves_exact(guard)) {
                    return true;
                }
                let element_count = index_binary(MachineBinaryOp::Subtract, end, start);
                // A count the term itself decides needs no facts: the shared
                // definition above only sees two symbolic endpoints, while
                // `hi - (hi - 1)` is one element for every `hi`.
                if let Some(count) = constant_element_count(element_count.operand_view()) {
                    return (0..=i64::from(crate::kernel::memory_range_element_count_limit(
                        element_width,
                    )))
                        .contains(&count);
                }
                // The count spelling, which is both what a proof can write and
                // what a stated range carries: each guard by the exact routes
                // the loadability rules already use.
                crate::kernel::memory_range_element_count_guard_views(
                    element_count.operand_view(),
                    element_width,
                )
                .iter()
                .all(|guard| self.proves_element_count_guard(guard))
            }
        }
    }

    /// [`Self::assumed_range_is_a_valid_byte_span`] for a span recovered
    /// as an element count rather than as a pair of endpoints.
    ///
    /// A rule that divides an assumed span by an element width has the count
    /// but not always the endpoints: `loadable(p[0..n])` lowers its span to
    /// `n * w`, whose count term is `n` with the zero start already folded
    /// away. The condition is the same one, and it is a condition on the count:
    /// `0 <= count` signed and `count <= u32::MAX / w` unsigned make `count * w`
    /// the true number of bytes the fact covers, so reading the fact as `count`
    /// elements of `w` bytes is exact. Restoring the start as `0` states it in
    /// the shared definition's own terms, and `count - 0` is `count`, so the
    /// facts a proof must supply are spelled over the count the user wrote.
    fn assumed_span_covers_its_element_count(
        &self,
        element_count: MachineOperandView<'_>,
        element_width: u32,
    ) -> bool {
        // When the count still names both endpoints, ask about those: the
        // guards a contract states for `p[a..b]` are written over `a` and `b`,
        // and asking in the same spelling finds them.
        if let Some((MachineIntegerType::Int32, MachineBinaryOp::Subtract, [end, start])) =
            element_count.binary()
            && self.assumed_range_is_a_valid_byte_span(start, end, element_width)
        {
            return true;
        }
        self.assumed_range_is_a_valid_byte_span(
            (&OldMachineTerm::constant(0)).into(),
            element_count,
            element_width,
        )
    }

    /// An upper bound on the number of elements a range can really span, from
    /// the range's own established span facts, or `None` when it has none.
    ///
    /// This is what an affine constant difference needs before it may be read
    /// as an order. [`crate::kernel::assumptions::affine_bitvector_difference_constant`]
    /// works in `i64` while the endpoints are modular `OldMachineTerm`s, so
    /// its result is the true difference only modulo `2^32`; a residue is
    /// outside the range exactly when it is at least the range's element
    /// count, and that comparison needs the count bounded.
    ///
    /// The bound comes from the one shared definition of a valid 32-bit byte
    /// span, [`crate::kernel::memory_range_element_count_guards`]. Its
    /// signed `0 <= count` half is the load-bearing one here: it pins the
    /// count below `2^31`, whatever the element width. The width's own
    /// element-count limit tightens it where that limit constrains an `int32`
    /// count at all — for four-byte elements to `1073741823`.
    pub(super) fn established_range_element_count_bound(
        &self,
        start: &OldMachineTerm,
        end: &OldMachineTerm,
        element_width: u32,
    ) -> Option<i64> {
        crate::instrumentation::record_deterministic_work(1);
        let count = OldMachineTerm::subtract(end.clone(), start.clone());
        let guards = crate::kernel::memory_range_element_count_guards(count, element_width);
        guards
            .iter()
            .all(|guard| self.proves_element_count_guard(guard))
            .then(|| {
                i64::from(crate::kernel::memory_range_element_count_limit(
                    element_width,
                ))
                .min(i64::from(i32::MAX))
            })
    }

    fn proves_element_count_guard(&self, guard: &Proposition) -> bool {
        if let Proposition::ConditionIs(condition, true) = guard
            && let Some((MachineIntegerType::Int32, CompareRelation::LessEqual, [lower, upper])) =
                condition.written_comparison_operands()
        {
            return self.proves_element_endpoint_order(lower, upper);
        }
        self.proves_exact(guard)
    }

    /// `lower <= upper` for two element endpoints, by the exact routes the
    /// loadability rules already use: identical terms, two constants, an
    /// exact assumed comparison, or the bounded order-fact walk. A strict
    /// path also answers the non-strict question.
    pub(super) fn proves_element_endpoint_order(
        &self,
        lower: &OldMachineTerm,
        upper: &OldMachineTerm,
    ) -> bool {
        self.proves_element_endpoint_order_views(
            MachineOperandView::Old(lower),
            MachineOperandView::Old(upper),
        )
    }

    pub(in crate::kernel) fn proves_element_endpoint_order_views(
        &self,
        lower: MachineOperandView<'_>,
        upper: MachineOperandView<'_>,
    ) -> bool {
        crate::instrumentation::record_deterministic_work(1);
        if let (Some(lower), Some(upper)) =
            (signed_index_constant(lower), signed_index_constant(upper))
        {
            return lower <= upper;
        }
        if checked_scalar_facts::ScalarOperandKey::new(lower)
            == checked_scalar_facts::ScalarOperandKey::new(upper)
        {
            return true;
        }
        let condition = index_comparison(CompareRelation::LessEqual, lower, upper);
        if self.selected_stored_comparison_value(&condition) == Some(true)
            || self.has_exact_order_path_views(lower, upper, false)
        {
            return true;
        }
        // `c <= x - d` is `c + d <= x`, and the rewriting is exact when both
        // constants and their sum fit `int32`: `x - d` is then the number it
        // looks like, since `c + d <= x` puts it at or above `c`. This is the
        // shape a range carved one element short leaves — `p[0..n - 1]`, whose
        // own span guard is `0 <= n - 1` while what the contract states is
        // `1 <= n` — and without it such a range has no established count.
        let Some((MachineIntegerType::Int32, MachineBinaryOp::Subtract, [base, decrement])) =
            upper.binary()
        else {
            return false;
        };
        let (Some(lower), Some(decrement)) = (
            signed_index_constant(lower),
            signed_index_constant(decrement),
        ) else {
            return false;
        };
        // Subtracting a negative would be an addition, which can overflow out
        // of the bound rather than into it.
        if decrement < 0 {
            return false;
        }
        let Some(shifted) = lower
            .checked_add(decrement)
            .and_then(|shifted| i32::try_from(shifted).ok())
        else {
            return false;
        };
        self.proves_element_endpoint_order_views(
            MachineOperandView::Old(&OldMachineTerm::constant(shifted as u32)),
            base,
        )
    }

    pub(in crate::kernel) fn proves_loadable_region_from_range(
        &self,
        range_base: &Address,
        range_bytes: &OldMachineTerm,
        base: &Address,
        bytes: &OldMachineTerm,
    ) -> bool {
        if self.same_base_and_loadable_span_match(range_base, range_bytes, base, bytes) {
            return true;
        }

        if let Some(byte_width) = bytes.as_const()
            && self.proves_loadable_cell_from_region(range_base, range_bytes, base, byte_width)
        {
            return true;
        }

        if let Some(byte_offset) = shared_pointer_byte_offset_from_base(base, range_base) {
            let Some(access_end) =
                self.nonwrapping_signed_byte_sum_end(byte_offset.operand_view(), bytes)
            else {
                return false;
            };
            return self.decide_boolean_operand(
                index_comparison(
                    CompareRelation::LessEqual,
                    access_end.operand_view(),
                    MachineOperandView::Old(range_bytes),
                )
                .producer_view(),
            ) == Some(true);
        }

        false
    }

    pub(in crate::kernel) fn proves_access_from_memory_block(
        &self,
        memory: &SymbolicMemory,
        pointer: &Address,
        byte_width: u32,
    ) -> bool {
        // The region proof compares 32-bit sizes.
        let Some(bytes) = memory
            .blocks
            .get(&pointer.base)
            .and_then(|block| block.allocation_size().int32_byte_operand())
        else {
            return false;
        };
        let base = pointer.with_offset(AddressOffset::constant(0));
        self.proves_loadable_cell_from_region_views(&base, bytes, pointer, byte_width)
    }

    /// Coverage through an element count whose byte span has its validity
    /// guards. Unlike the general cell resolver, this does not compare a
    /// potentially wrapped byte-offset sum.
    pub(in crate::kernel) fn proves_loadable_cell_from_region_elements(
        &self,
        base: &Address,
        bytes: MachineOperandView<'_>,
        pointer: &Address,
        byte_width: u32,
    ) -> bool {
        if crate::kernel::assumptions::reasoning_interrupted() {
            return false;
        }
        let Some(pointer) = crate::kernel::reasoning::pointer_in_block_for_memory_resolution(
            pointer, &base.base, self,
        ) else {
            return false;
        };
        let pointer = &pointer;
        if let Some(index) =
            self.pointer_element_index_from_base_with_width(pointer, base, byte_width)
            && let Some(element_count) = element_count_operand(bytes, byte_width)
            && self.assumed_span_covers_its_element_count(element_count.operand_view(), byte_width)
        {
            let lower_condition = index_comparison(
                CompareRelation::LessEqual,
                MachineOperandView::Old(&OldMachineTerm::constant(0)),
                index.operand_view(),
            );
            let upper_condition = index_comparison(
                CompareRelation::LessThan,
                index.operand_view(),
                element_count.operand_view(),
            );
            let lower = self
                .selected_stored_comparison_value(&lower_condition)
                .or_else(|| self.decide_boolean_operand(lower_condition.producer_view()));
            let upper = self
                .selected_stored_comparison_value(&upper_condition)
                .or_else(|| self.decide_boolean_operand(upper_condition.producer_view()));
            if lower == Some(true) && upper == Some(true) {
                return true;
            }
        }

        self.proves_cell_within_strided_region(
            base,
            bytes,
            pointer,
            byte_width,
            &|left, right, strict| {
                let condition = index_comparison(
                    if strict {
                        CompareRelation::LessThan
                    } else {
                        CompareRelation::LessEqual
                    },
                    left,
                    right,
                );
                self.selected_stored_comparison_value(&condition)
                    .or_else(|| self.decide_boolean_operand(condition.producer_view()))
                    == Some(true)
            },
        )
    }

    /// The element rule above for an access narrower than the element it
    /// lands in: a field of a struct-array element, or a cell of an array
    /// inside one.
    ///
    /// The address is `base + index * stride + rest`, with `stride` the
    /// widest scaled summand. It is in the region when `index` is an element
    /// of it, `0 <= index < bytes / stride`, which is the scalar question
    /// with the struct size as the element width, and the access at `rest`
    /// lies within the `stride` bytes of one element, which is this same
    /// question about a region of `stride` bytes. Every byte offset here is
    /// a mathematical sum, so the two bounds compose exactly:
    /// `index * stride + rest + width <= (count - 1) * stride + stride`.
    ///
    /// `holds` is the caller's own exact bound check for the two index
    /// conditions, so a region and a resource range ask them the way their
    /// scalar rules do.
    fn proves_cell_within_strided_region(
        &self,
        base: &Address,
        bytes: MachineOperandView<'_>,
        pointer: &Address,
        byte_width: u32,
        holds: &dyn Fn(MachineOperandView<'_>, MachineOperandView<'_>, bool) -> bool,
    ) -> bool {
        let Some(delta) = pointer.offset_from_base(base) else {
            return false;
        };
        let mut summands = Vec::new();
        let mut pending = vec![&delta];
        while let Some(term) = pending.pop() {
            match term.view() {
                OffsetView::Add(left, right) => {
                    pending.push(right);
                    pending.push(left);
                }
                _ => summands.push(term),
            }
        }
        let scaled = |term: &AddressOffset| match term.view() {
            OffsetView::Int32Scaled { index, byte_width } => {
                u32::try_from(byte_width).ok().map(|stride| (index, stride))
            }
            _ => None,
        };
        let Some(stride) = summands
            .iter()
            .filter_map(|term| scaled(term).map(|(_, stride)| stride))
            .max()
        else {
            return false;
        };
        // An element as wide as the access is the scalar rule's case.
        if stride <= byte_width {
            return false;
        }
        let mut indices = summands.iter().enumerate().filter_map(|(position, term)| {
            scaled(term)
                .filter(|(_, width)| *width == stride)
                .map(|(index, _)| (position, index))
        });
        let (Some((position, index)), None) = (indices.next(), indices.next()) else {
            return false;
        };
        let Some(element_count) = element_count_operand(bytes, stride) else {
            return false;
        };
        if !self.assumed_span_covers_its_element_count(element_count.operand_view(), stride) {
            return false;
        }
        if !holds(
            MachineOperandView::Old(&OldMachineTerm::constant(0)),
            index.operand_view(),
            false,
        ) || !holds(index.operand_view(), element_count.operand_view(), true)
        {
            return false;
        }
        let rest = summands
            .iter()
            .enumerate()
            .filter(|(other, _)| *other != position)
            .map(|(_, term)| (*term).clone())
            .reduce(AddressOffset::add)
            .unwrap_or(AddressOffset::constant(0));
        let element = base.with_offset(AddressOffset::constant(0));
        let within = base.with_offset(rest);
        self.proves_loadable_cell_from_region(
            &element,
            &OldMachineTerm::constant(stride),
            &within,
            byte_width,
        )
    }

    pub(in crate::kernel) fn proves_loadable_cell_from_region(
        &self,
        base: &Address,
        bytes: &OldMachineTerm,
        pointer: &Address,
        byte_width: u32,
    ) -> bool {
        self.proves_loadable_cell_from_region_views(
            base,
            MachineOperandView::Old(bytes),
            pointer,
            byte_width,
        )
    }

    fn proves_loadable_cell_from_region_views(
        &self,
        base: &Address,
        bytes: MachineOperandView<'_>,
        pointer: &Address,
        byte_width: u32,
    ) -> bool {
        if crate::kernel::assumptions::reasoning_interrupted() {
            return false;
        }
        let Some(pointer) = crate::kernel::reasoning::pointer_in_block_for_memory_resolution(
            pointer, &base.base, self,
        ) else {
            return false;
        };
        let pointer = &pointer;

        if self.proves_loadable_cell_from_region_elements(base, bytes, pointer, byte_width) {
            return true;
        }

        if let Some(byte_offset) = shared_pointer_byte_offset_from_base(pointer, base) {
            let byte_width = OldMachineTerm::constant(byte_width);
            let Some(access_end) =
                self.nonwrapping_signed_byte_sum_end(byte_offset.operand_view(), &byte_width)
            else {
                return false;
            };
            return self.decide_boolean_operand(
                index_comparison(CompareRelation::LessEqual, access_end.operand_view(), bytes)
                    .producer_view(),
            ) == Some(true);
        }

        false
    }

    /// Prepare ownership separation for a store of `bytes` at `write`.
    /// Explicit store owners supply singleton containing members once per
    /// written base. Crowded member buckets decline automatic preservation.
    /// Without them, retain the write's base spellings until
    /// [`Self::access_owned_apart_from_store`] can select stated compositions
    /// through the member index under both the write and the cached read.
    ///
    /// Members are found through each composition's base index under the
    /// additive base spellings of `write` (see [`additive_base_spellings`]),
    /// never by walking a block bucket: every object a parameter reaches
    /// shares the one `ExternalArgument` block, so a bucket walk would visit
    /// every owned object in the function for each cell.
    pub(in crate::kernel) fn owned_store_footprint(
        &self,
        write: &Address,
        bytes: impl Into<AccessExtent>,
    ) -> OwnedStoreFootprint<'_> {
        let bytes = bytes.into();
        if self.resource_compositions.is_empty() {
            return OwnedStoreFootprint::Members(Vec::new());
        }
        let spellings = self.written_base_spellings(write);
        match self.store_owners() {
            Some(owners) => OwnedStoreFootprint::Members(self.store_members_in(
                owners.iter(),
                &spellings,
                bytes,
            )),
            // Select the root and singleton historical buckets only once the
            // read's written bases are known too. Ambiguous buckets decline.
            None => OwnedStoreFootprint::Indexed {
                spellings,
                bytes,
                members: Default::default(),
            },
        }
    }

    fn store_members_in<'a>(
        &self,
        compositions: impl IntoIterator<Item = &'a ResourceContext>,
        spellings: &[(Address, Address)],
        bytes: AccessExtent,
    ) -> OwnedStoreMembers<'a> {
        let mut members = Vec::new();
        // A range restated by multiple candidate compositions needs only
        // one containment decision.
        let mut decided = BTreeMap::<&MemoryRange, bool>::new();
        for resources in compositions {
            crate::instrumentation::record_deterministic_work(1);
            for (base, access) in spellings {
                if let Some((entry, range)) = resources.unique_owned_memory_member_with_base(base) {
                    let contains = *decided
                        .entry(range)
                        .or_insert_with(|| self.access_held_by_range(access, bytes, range));
                    if contains {
                        members.push((resources, entry, range));
                    }
                }
            }
        }
        members
    }

    /// Only bases written in the access itself. Derive separation under a
    /// different spelling explicitly and transport the needed read across the
    /// store; automatic ownership lookup never enumerates pointer aliases.
    fn written_base_spellings(&self, pointer: &Address) -> Vec<(Address, Address)> {
        additive_base_spellings(pointer)
            .into_iter()
            .map(|base| {
                crate::instrumentation::record_deterministic_work(1);
                (base, pointer.clone())
            })
            .collect()
    }

    /// A flat parameter partition without path equalities. Non-atomic bases
    /// and accesses needing facts stay on the ordinary store ladder.
    pub(in crate::kernel) fn parameter_store_partition(
        &self,
        write: &Address,
        bytes: u32,
    ) -> Option<(&ResourceContext, Address)> {
        if self
            .equality_graph
            .offset_has_source_dependencies(&write.offset)
        {
            return None;
        }
        let members = match self.owned_store_footprint(write, bytes) {
            OwnedStoreFootprint::Members(members) => members,
            OwnedStoreFootprint::Indexed {
                spellings, bytes, ..
            } => {
                // This optimization needs any composition holding the write,
                // not all compositions that could separate a pair. The first
                // admission of its member is listed under the write or is
                // the index's root.
                let candidates = self
                    .composition_members
                    .directly_listed_under_bases(spellings.iter().map(|(base, _)| base));
                self.store_members_in(candidates, &spellings, bytes)
            }
        };
        members.into_iter().find_map(|(resources, _, range)| {
            parameter_partition_root(range.base()).map(|base| (resources, base))
        })
    }

    /// Reuse the live owner already checked by the C store. This route needs
    /// a direct parameter spelling and the same whole element checked there.
    pub(in crate::kernel) fn checked_parameter_store_partition(
        &self,
        write: &Address,
        bytes: u32,
        authorized: &MemoryRange,
    ) -> Option<(&ResourceContext, Address)> {
        let OffsetView::Add(anchor, displacement) = write.offset.view() else {
            return None;
        };
        let owner = authorized.base();
        if displacement.as_const().is_some()
            || bytes != authorized.element_width()
            || write.base != owner.base
            || *anchor != owner.offset
            || self
                .equality_graph
                .offset_has_source_dependencies(&write.offset)
            || self.equality_graph.has_parameter_store_alias_sources(write)
        {
            return None;
        }
        let base = parameter_partition_root(owner)?;
        if self.equality_graph.has_parameter_store_alias_sources(&base) {
            return None;
        }
        let resources = self.store_owners()?.first()?;
        let (_, member) = resources.unique_owned_memory_member_with_base(owner)?;
        (member == authorized).then_some((resources, base))
    }

    pub(in crate::kernel) fn parameter_store_numeric_connectivity(
        &self,
        base: Option<&Address>,
    ) -> Option<&crate::kernel::equality_graph::NumericAddressConnectivity> {
        self.equality_graph
            .parameter_store_numeric_connectivity(base)
    }

    /// Cross-block equalities are filed under their exact endpoints, so a
    /// parameter follows only its own aliases rather than the shared external
    /// block's entire class. Same-block and scalar alias premises fall back.
    pub(in crate::kernel) fn parameter_store_alias_bases(
        &self,
        base: &Address,
    ) -> Option<BTreeSet<Address>> {
        self.equality_graph.parameter_store_alias_bases(base)
    }

    /// Whether stated numeric-address equalities connect these object buckets.
    /// A connection requires a byte-level check before retaining a cached value.
    pub(in crate::kernel) fn addresses_numerically_connected(
        &self,
        left: &Address,
        right: &Address,
    ) -> bool {
        self.equality_graph
            .addresses_numerically_connected(left, right)
    }

    pub(in crate::kernel) fn parameter_partition_cell_base(
        &self,
        resources: &ResourceContext,
        pointer: &Address,
        bytes: u32,
    ) -> Option<Address> {
        additive_base_spellings(pointer)
            .iter()
            .find_map(|written_base| {
                let (_, range) = resources.unique_owned_memory_member_with_base(written_base)?;
                if !self.access_within_memory_range(pointer, bytes, range) {
                    return None;
                }
                let base = parameter_partition_root(range.base())?;
                (parameter_partition_root(pointer)? == base).then_some(base)
            })
    }

    /// Whether ownership alone keeps an access of `bytes` at `pointer` off a
    /// store's written bytes: some composition owns the write through one
    /// member and every byte of this access through a different one.
    ///
    /// This is the partition law of a valid composition, the one
    /// [`crate::kernel::memory_history::owned_composition_store_separated_evidence`]
    /// and [`Self::composition_separated_members`] already apply; only the
    /// route to the two members differs. Both memberships
    /// are full, assumption-checked containments of the whole access, not
    /// of its first element, and the same guards apply: the two addresses
    /// must not be proven equal, and ranges whose distinct base spellings
    /// were later proven equal must not overlap. Lookup is by base, so the
    /// question checks only singleton member buckets under the written bases.
    /// Without explicit owners it also checks the root and singleton historical
    /// composition buckets. Crowded buckets need explicit frame reasoning.
    pub(in crate::kernel) fn access_owned_apart_from_store<'a>(
        &'a self,
        footprint: &OwnedStoreFootprint<'a>,
        write: &Address,
        pointer: &Address,
        bytes: impl Into<AccessExtent>,
    ) -> bool {
        let bytes = bytes.into();
        if matches!(footprint, OwnedStoreFootprint::Members(members) if members.is_empty()) {
            return false;
        }
        let spellings = self.written_base_spellings(pointer);
        let selected;
        let members = match footprint {
            OwnedStoreFootprint::Members(members) => members,
            OwnedStoreFootprint::Indexed {
                spellings: write_spellings,
                bytes: write_bytes,
                members,
            } => {
                let candidates = self.composition_members.directly_listed_under_bases(
                    write_spellings
                        .iter()
                        .chain(&spellings)
                        .map(|(base, _)| base),
                );
                // One immutable context and write own this footprint. A
                // composition selected by several cached reads needs its
                // write-containment result only once, including a miss.
                let mut cached = members.borrow_mut();
                selected = candidates
                    .into_iter()
                    .flat_map(|resources| {
                        crate::instrumentation::record_deterministic_work(1);
                        let identity = std::sync::Arc::as_ptr(&resources.storage) as usize;
                        cached
                            .entry(identity)
                            .or_insert_with(|| {
                                self.store_members_in(
                                    std::iter::once(resources),
                                    write_spellings,
                                    *write_bytes,
                                )
                            })
                            .clone()
                    })
                    .collect::<Vec<_>>();
                &selected
            }
        };
        let separated = members
            .iter()
            .find(|(resources, write_entry, write_range)| {
                spellings.iter().any(|(base, access)| {
                    resources
                        .unique_owned_memory_member_with_base(base)
                        .is_some_and(|(entry, range)| {
                            entry != *write_entry
                                && self.access_held_by_range(access, bytes, range)
                                && !self
                                    .memory_ranges_overlap_after_base_equality(write_range, range)
                        })
                })
            });
        let Some((resources, _, _)) = separated else {
            return false;
        };
        if self.pointers_proven_equal_ignoring_memory_separation(pointer, write) {
            return false;
        }
        record_implicit_consulted_premises(
            self,
            &Proposition::ResourceComposition((*resources).clone()),
        );
        true
    }

    /// Whether `range` holds every byte an access of `extent` at `access`
    /// reaches: a whole object of abstract type is held when the range
    /// covers `[access, access + sizeof(T))`, empty or not.
    pub(in crate::kernel) fn access_held_by_range(
        &self,
        access: &Address,
        extent: AccessExtent,
        range: &MemoryRange,
    ) -> bool {
        // A field of a symbolic layout's object lies inside it by the
        // layout's rule.
        if crate::kernel::primitives::symbolic_object_holds_field_access(range, access, extent) {
            return true;
        }
        match extent {
            AccessExtent::Bytes(bytes) => self.access_within_memory_range(access, bytes, range),
            AccessExtent::Object(parameter) => crate::kernel::memory_range_covers(
                range,
                &MemoryRange::access(
                    access.clone(),
                    crate::kernel::ProgramType::Parameter(parameter),
                ),
                self,
            ),
        }
    }

    /// Whether one owned memory member of `resources` holds every byte of an
    /// access of `bytes` at `pointer`, found through the composition's base
    /// index under the access's additive base spellings, as
    /// [`Self::owned_store_footprint`] finds a store's member.
    pub(in crate::kernel) fn access_held_by_owned_member(
        &self,
        resources: &ResourceContext,
        pointer: &Address,
        bytes: u32,
    ) -> bool {
        self.owned_member_holding_access(resources, pointer, bytes)
            .is_some()
    }

    /// The owned memory member of `resources` that holds every byte of an
    /// access of `bytes` at `pointer`, as [`Self::access_held_by_owned_member`]
    /// finds it.
    pub(in crate::kernel) fn owned_member_holding_access<'a>(
        &self,
        resources: &'a ResourceContext,
        pointer: &Address,
        bytes: u32,
    ) -> Option<&'a MemoryRange> {
        additive_base_spellings(pointer).iter().find_map(|base| {
            resources
                .owned_memory_members_with_base(base)
                .find(|(_, range)| self.access_within_memory_range(pointer, bytes, range))
                .map(|(_, range)| range)
        })
    }

    /// A flat caller owner or surviving view selected by the access's own
    /// base spellings, without resolving ambient aliases or memory history.
    pub(in crate::kernel) fn readable_member_holding_access<'a>(
        &self,
        resources: &'a ResourceContext,
        pointer: &Address,
        bytes: u32,
    ) -> Option<&'a MemoryRange> {
        additive_base_spellings(pointer).iter().find_map(|base| {
            resources
                .memory_members_with_base(base, true)
                .find(|(_, range)| self.access_within_memory_range(pointer, bytes, range))
                .map(|(_, range)| range)
        })
    }

    /// The range of `ranges` -- memory a caller kept owning across a call --
    /// that holds every byte of an access of `bytes` at `pointer`.
    ///
    /// The prepared address index selects a member first. Raw contexts use
    /// singleton base buckets under the access's structural and indexed
    /// coordinates. Only a selected candidate builds the placement context;
    /// unrelated aliases and block members never trigger placement.
    pub(in crate::kernel) fn kept_range_holding_access<'a>(
        &self,
        ranges: &'a ResourceContext,
        placement: impl FnOnce() -> Option<PureFactContext>,
        pointer: &Address,
        bytes: u32,
    ) -> Option<&'a MemoryRange> {
        self.kept_memory_range_holding_access(ranges, placement, pointer, bytes, false)
    }

    /// A surviving caller view preserves values without supplying write access.
    pub(in crate::kernel) fn kept_read_range_holding_access<'a>(
        &self,
        ranges: &'a ResourceContext,
        placement: impl FnOnce() -> Option<PureFactContext>,
        pointer: &Address,
        bytes: u32,
    ) -> Option<&'a MemoryRange> {
        self.kept_memory_range_holding_access(ranges, placement, pointer, bytes, true)
    }

    fn kept_memory_range_holding_access<'a>(
        &self,
        ranges: &'a ResourceContext,
        placement: impl FnOnce() -> Option<PureFactContext>,
        pointer: &Address,
        bytes: u32,
        include_views: bool,
    ) -> Option<&'a MemoryRange> {
        // Folded resources supply no flat memory to this lookup. Avoid
        // resolving a read's history just to query that empty index;
        // composite ownership is queried separately by the caller.
        let empty = if include_views {
            ranges.memory_input_facts().is_empty()
        } else {
            ranges.flat_owned_memory_ranges().is_empty()
        };
        if empty {
            return None;
        }
        // Checked pointer classes select readable memory for ordinary accesses.
        // A kept call frame must use that same selection: one-hop aliases
        // and a block-local fallback miss transitive model-pointer aliases
        // crossing symbolic blocks. Coverage remains the selected access's
        // whole byte span. A kept view preserves values without granting writes.
        if let Some(range) =
            ranges.kept_range_via_address_class(pointer, bytes, self, include_views)
        {
            return Some(range);
        }
        let candidates = self
            .kept_frame_address_keys(pointer)
            .into_iter()
            .filter_map(|key| ranges.unique_memory_member_with_base(&key, include_views))
            .collect::<Vec<_>>();
        if candidates.is_empty() {
            return None;
        }
        let placed = placement();
        let context = placed.as_ref().unwrap_or(self);
        candidates
            .into_iter()
            .find(|range| context.kept_range_holds_access(range, pointer, bytes))
    }

    /// Bounded raw keys for kept frame queries, including the storage and
    /// class representatives when the address does not name an opaque read.
    pub(in crate::kernel) fn kept_frame_address_keys(&self, pointer: &Address) -> Vec<Address> {
        let mut keys = Vec::new();
        for base in additive_base_spellings(pointer) {
            crate::instrumentation::record_deterministic_work(1);
            keys.push(base.clone());
            let opaque = matches!(&base.base, AddressBase::Load(_) | AddressBase::SliceData(_))
                || matches!(&base.base, AddressBase::Symbolic(variable)
                    if crate::kernel::is_load_variable(variable));
            if !opaque {
                keys.push(self.equality_graph.storage_address(&base));
                if let Some(coordinate) = self.equality_graph.canonical_pointer(&base)
                    && let Some(offset) = coordinate.offset.to_offset_term()
                {
                    keys.push(Address::new(coordinate.representative, offset));
                }
            }
            if let Some(alias) = self.equality_graph.unique_exact_pointer_alias(&base) {
                keys.push(alias.clone());
            }
        }
        keys
    }

    /// Whether every byte of an access of `bytes` at `pointer` lies in the
    /// kept `range`, decided in this context: the placement step of
    /// [`Self::kept_range_holding_access`].
    pub(in crate::kernel) fn kept_range_holds_access(
        &self,
        range: &MemoryRange,
        pointer: &Address,
        bytes: u32,
    ) -> bool {
        // A range with holes holds only its other fields, by the field rules.
        if range.has_holes() {
            return false;
        }
        let width = range.element_width();
        if width == 0 {
            return false;
        }
        if self.access_within_memory_range(pointer, bytes, range)
            || crate::kernel::resource_tracker::cell_source::AccessInRangeEvidence::for_access(
                pointer, bytes, range, self,
            )
            .is_some()
        {
            return true;
        }
        if range.has_wide_bounds() {
            return false;
        }
        let contains = |pointer: &Address| {
            self.pointer_in_range_with_width(
                pointer,
                range.base(),
                range.start(),
                range.end(),
                width,
            )
        };
        let elements = bytes.max(1).div_ceil(width);
        if contains(pointer)
            && (elements == 1
                || contains(
                    &pointer.offset_by_elements(OldMachineTerm::constant(elements - 1), width),
                ))
        {
            return true;
        }
        // A field of a struct-array element inside a range that starts at its
        // base: the range is `end * width` bytes there, and the strided rule
        // asks the element and field questions with this rule's bound check.
        range.constant_start() == Some(0)
            && self.proves_cell_within_strided_region(
                range.base(),
                (&OldMachineTerm::multiply(range.end().clone(), OldMachineTerm::constant(width)))
                    .into(),
                pointer,
                bytes,
                &|left, right, strict| {
                    self.proves_range_bound(index_comparison(
                        if strict {
                            CompareRelation::LessThan
                        } else {
                            CompareRelation::LessEqual
                        },
                        left,
                        right,
                    ))
                },
            )
    }

    /// Whether every byte of an access of `bytes` at `pointer` lies in
    /// `range`: its first element and, for an access wider than one element,
    /// its last. Element membership places `pointer` exactly on an element
    /// boundary, so the elements in between are in the range as well.
    ///
    /// Membership is read structurally: `pointer` must be the range's base
    /// itself or that base plus one displacement, the direct route of
    /// [`Self::pointer_in_range_with_width`], and only the two endpoint
    /// bounds are then proved. The other routes there compare offsets that
    /// are *not* syntactically related, and on a miss that comparison is a
    /// failing distinctness search, which is exactly the cost this rung
    /// exists to avoid; a pointer spelled some other way leaves the
    /// decision to the caller's full ladder.
    fn access_within_memory_range(
        &self,
        pointer: &Address,
        bytes: u32,
        range: &MemoryRange,
    ) -> bool {
        // A range with holes holds only its other fields, by the field rules.
        if range.has_holes() {
            return false;
        }
        if range.has_wide_bounds() {
            return self.pointer_access_in_wide_range(pointer, bytes, range);
        }
        let width = range.element_width();
        if width == 0 {
            return false;
        }
        let contains = |pointer: &Address| {
            structural_element_index(pointer, range.base(), width, self).is_some_and(|index| {
                if let (Some(start), Some(at), Some(end)) = (
                    range.start_operand().written_word32(),
                    index.operand_view().written_word32(),
                    range.end_operand().written_word32(),
                ) {
                    let at = at as i32;
                    return start as i32 <= at && at < end as i32;
                }
                self.proves_range_bound(index_comparison(
                    CompareRelation::LessEqual,
                    range.start_operand(),
                    index.operand_view(),
                )) && self.proves_range_bound(index_comparison(
                    CompareRelation::LessThan,
                    index.operand_view(),
                    range.end_operand(),
                ))
            })
        };
        let elements = bytes.max(1).div_ceil(width);
        contains(pointer)
            && (elements == 1
                || contains(
                    &pointer.offset_by_elements(OldMachineTerm::constant(elements - 1), width),
                ))
    }

    pub(in crate::kernel) fn pointers_proven_disjoint_by_shallow_explicit_range(
        &self,
        left: &Address,
        right: &Address,
    ) -> bool {
        if self.pointers_proven_equal_ignoring_memory_separation(left, right) {
            return false;
        }
        let contains = |pointer: &Address, range: &MemoryRange| {
            // A wide range has its one membership rule.
            if range.has_wide_bounds() {
                return self.pointer_access_in_wide_range(pointer, range.element_width(), range);
            }
            self.pointer_in_range_by_shallow_fact_graph_with_width(
                pointer,
                range.base(),
                range.start(),
                range.end(),
                range.element_width(),
            )
        };
        self.memory_separation_candidates(&left.base, &right.base)
            .any(|(proposition, left_range, right_range)| {
                let proved = contains(left, left_range) && contains(right, right_range)
                    || contains(right, left_range) && contains(left, right_range);
                let proved = proved
                    && !self.memory_ranges_overlap_after_base_equality(left_range, right_range);
                if proved {
                    record_implicit_consulted_premises(self, proposition);
                }
                proved
            })
            || self
                .composition_separated_members(
                    left,
                    right,
                    |range| contains(left, range),
                    |range| contains(right, range),
                    |left_range, right_range| {
                        !self.memory_ranges_overlap_after_base_equality(left_range, right_range)
                    },
                )
                .inspect(|(resources, _, _)| {
                    record_implicit_consulted_premises(
                        self,
                        &Proposition::ResourceComposition((*resources).clone()),
                    );
                })
                .is_some()
            // Two owned members, one in each pointer's block: a composition
            // holding both is listed under both blocks
            // (`CompositionMemberIndex`).
            || self
                .composition_members
                .listed_under([], [&left.base, &right.base])
                .into_iter()
                .any(|resources| resources.proves_owned_pointers_separate_shallow(left, right))
    }

    pub(in crate::kernel) fn pointer_in_range_by_shallow_fact_graph_with_width(
        &self,
        pointer: &Address,
        base: &Address,
        start: &OldMachineTerm,
        end: &OldMachineTerm,
        element_width: u32,
    ) -> bool {
        if pointer_in_range_shallow(pointer, base, start, end, element_width, Some(self)) {
            return true;
        }
        let Some(pointer) = self.pointer_in_block(pointer, &base.base) else {
            return false;
        };
        let pointer = &pointer;
        let offset_matches = |left: &AddressOffset, right: &AddressOffset| {
            pointer_offsets_match_by_shallow_fact_graph(left, right, self)
        };
        // The exact split, not `element_index_from_offset`: this rule ends in a
        // membership conclusion, and the index that function returns names the
        // pointer's element delta only modulo `2^32`.
        let delta = match pointer.offset.view() {
            OffsetView::Add(left, right) if offset_matches(left, &base.offset) => {
                exact_element_delta_from_offset(right, element_width)
            }
            OffsetView::Add(left, right) if offset_matches(right, &base.offset) => {
                exact_element_delta_from_offset(left, element_width)
            }
            _ if offset_matches(&pointer.offset, &base.offset) => Some(ExactElementDelta::zero()),
            _ => None,
        };
        let Some(delta) = delta else {
            return false;
        };
        // The exact bounds arm still wants the index as one term, which is what
        // a wholly symbolic or wholly constant delta already is.
        if let Some(index) = delta.as_index_term()
            && self.selected_stored_comparison_value(&index_comparison(
                CompareRelation::LessEqual,
                MachineOperandView::Old(start),
                index.operand_view(),
            )) == Some(true)
            && self.selected_stored_comparison_value(&index_comparison(
                CompareRelation::LessThan,
                index.operand_view(),
                MachineOperandView::Old(end),
            )) == Some(true)
        {
            return true;
        }
        let Some(count) = affine_range_element_count(start, end) else {
            return false;
        };
        exact_affine_index_difference_views(
            delta.index.operand_view(),
            MachineOperandView::Old(start),
            Some(self),
        )
        .and_then(|difference| difference.checked_add(delta.constant))
        .is_some_and(|offset| 0 <= offset && offset < count)
    }

    /// One indexed explicit-fact step beyond structural containment. This is
    /// intentionally narrower than the general shallow fact-graph helper:
    /// it accepts only an exact base-offset alias and the two exact range
    /// bounds, so a named separation candidate does not need recursive
    /// memory resolution merely because its member index is symbolic.
    fn pointer_in_range_by_exact_facts(&self, pointer: &Address, range: &MemoryRange) -> bool {
        if pointer_in_memory_range_shallow_with_facts(pointer, range, self) {
            return true;
        }
        // The shallow check above is a wide range's whole membership rule.
        if range.has_wide_bounds() {
            return false;
        }
        let Some(pointer) = self.pointer_in_block(pointer, &range.base().base) else {
            return false;
        };
        let pointer = &pointer;
        let offset_matches = |left: &AddressOffset, right: &AddressOffset| {
            pointer_offsets_match_by_shallow_fact_graph(left, right, self)
        };
        let index = pointer
            .shared_element_index_from_base_with_width(range.base(), range.element_width())
            .or_else(|| match pointer.offset.view() {
                OffsetView::Add(left, right) if offset_matches(left, &range.base().offset) => {
                    shared_element_index_from_offset(right, range.element_width())
                }
                OffsetView::Add(left, right) if offset_matches(right, &range.base().offset) => {
                    shared_element_index_from_offset(left, range.element_width())
                }
                _ if offset_matches(&pointer.offset, &range.base().offset) => Some(
                    MachineOperandView::Old(&OldMachineTerm::constant(0))
                        .retain(MachineIntegerType::Int32),
                ),
                _ => None,
            });
        let Some(index) = index else {
            return false;
        };
        self.selected_stored_comparison_value(&index_comparison(
            CompareRelation::LessEqual,
            range.start_operand(),
            index.operand_view(),
        )) == Some(true)
            && self.selected_stored_comparison_value(&index_comparison(
                CompareRelation::LessThan,
                index.operand_view(),
                range.end_operand(),
            )) == Some(true)
    }

    pub(in crate::kernel) fn pointers_proven_disjoint_by_explicit_range_for_memory_resolution(
        &self,
        left: &Address,
        right: &Address,
    ) -> bool {
        if self.pointers_proven_equal_ignoring_memory_separation(left, right) {
            return false;
        }
        let Some(_query) = crate::kernel::reasoning::ResolutionQueryGuard::enter(
            crate::kernel::reasoning::ResolutionQuery::RangeDisjoint(left.clone(), right.clone()),
        ) else {
            return false;
        };
        // Most execution-time separation certificates name the exact ranges
        // being accessed. Resolve those structurally before asking the
        // state-aware containment prover, which may itself inspect memory
        // loads and is deliberately the more expensive second phase.
        let mut candidates = self.memory_separation_candidates(&left.base, &right.base);
        let record_candidate = |proposition: &Proposition| {
            record_implicit_consulted_premises(self, proposition);
        };
        // The same law asked of each held composition, with a phase's own
        // membership relation: two owned members, one holding each pointer.
        let composition_candidate = |contains: &dyn Fn(&Address, &MemoryRange) -> bool| {
            let found = self.composition_separated_members(
                left,
                right,
                |range| {
                    #[cfg(test)]
                    MEMORY_SEPARATION_CANDIDATE_CHECKS.with(|checks| checks.set(checks.get() + 1));
                    contains(left, range)
                },
                |range| contains(right, range),
                |left_range, right_range| {
                    !self.memory_ranges_overlap_after_base_equality(left_range, right_range)
                },
            );
            if let Some((resources, _, _)) = found {
                record_implicit_consulted_premises(
                    self,
                    &Proposition::ResourceComposition(resources.clone()),
                );
            }
            found.is_some()
        };
        if crate::instrumentation::measure_operation(
            "kernel",
            "explicit range arms",
            "explicit range: shallow candidates",
            || {
                candidates
                    .clone()
                    .any(|(proposition, left_range, right_range)| {
                        #[cfg(test)]
                        MEMORY_SEPARATION_CANDIDATE_CHECKS
                            .with(|checks| checks.set(checks.get() + 1));
                        let proved =
                            pointer_in_memory_range_shallow_with_facts(left, left_range, self)
                                && pointer_in_memory_range_shallow_with_facts(
                                    right,
                                    right_range,
                                    self,
                                )
                                || pointer_in_memory_range_shallow_with_facts(
                                    right, left_range, self,
                                ) && pointer_in_memory_range_shallow_with_facts(
                                    left,
                                    right_range,
                                    self,
                                );
                        let proved = proved
                            && !self
                                .memory_ranges_overlap_after_base_equality(left_range, right_range);
                        if proved {
                            record_candidate(proposition);
                        }
                        proved
                    })
                    || composition_candidate(&|pointer, range| {
                        pointer_in_memory_range_shallow_with_facts(pointer, range, self)
                    })
            },
        ) {
            return true;
        }
        if crate::instrumentation::measure_operation(
            "kernel",
            "explicit range arms",
            "explicit range: exact-fact candidates",
            || {
                candidates
                    .clone()
                    .any(|(proposition, left_range, right_range)| {
                        #[cfg(test)]
                        MEMORY_SEPARATION_CANDIDATE_CHECKS
                            .with(|checks| checks.set(checks.get() + 1));
                        let proved = self.pointer_in_range_by_exact_facts(left, left_range)
                            && self.pointer_in_range_by_exact_facts(right, right_range)
                            || self.pointer_in_range_by_exact_facts(right, left_range)
                                && self.pointer_in_range_by_exact_facts(left, right_range);
                        let proved = proved
                            && !self
                                .memory_ranges_overlap_after_base_equality(left_range, right_range);
                        if proved {
                            record_candidate(proposition);
                        }
                        proved
                    })
                    || composition_candidate(&|pointer, range| {
                        self.pointer_in_range_by_exact_facts(pointer, range)
                    })
            },
        ) {
            return true;
        }
        if crate::instrumentation::measure_operation(
            "kernel",
            "explicit range arms",
            "explicit range: resource shallow",
            || {
                self.composition_members
                    .listed_under([], [&left.base, &right.base])
                    .into_iter()
                    .any(|resources| {
                        let proved = resources.proves_owned_pointers_separate_shallow(left, right);
                        if proved {
                            record_implicit_consulted_premises(
                                self,
                                &Proposition::ResourceComposition(resources.clone()),
                            );
                        }
                        proved
                    })
            },
        ) {
            return true;
        }
        if crate::instrumentation::measure_operation(
            "kernel",
            "explicit range arms",
            "explicit range: resource fact graph",
            || {
                // The members `proves_owned_pointers_separate_by` finds are in
                // the two pointers' blocks, the keys a composition holding
                // both is listed under (`CompositionMemberIndex`).
                self.composition_members
                    .listed_under([], [&left.base, &right.base])
                    .into_iter()
                    .any(|resources| {
                        let proved = resources.proves_owned_pointers_separate_by(
                            left,
                            right,
                            |pointer, range| {
                                if range.has_wide_bounds() {
                                    self.pointer_access_in_wide_range(
                                        pointer,
                                        range.element_width(),
                                        range,
                                    )
                                } else {
                                    self.pointer_in_range_by_shallow_fact_graph_with_width(
                                        pointer,
                                        range.base(),
                                        range.start(),
                                        range.end(),
                                        range.element_width(),
                                    )
                                }
                            },
                        );
                        if proved {
                            record_implicit_consulted_premises(
                                self,
                                &Proposition::ResourceComposition(resources.clone()),
                            );
                        }
                        proved
                    })
            },
        ) {
            return true;
        }

        // The recursive second phase re-enters offset-equality reasoning.
        crate::instrumentation::measure_operation(
            "kernel",
            "explicit range arms",
            "explicit range: recursive candidates",
            || {
                candidates.any(|(proposition, left_range, right_range)| {
                    #[cfg(test)]
                    {
                        MEMORY_SEPARATION_CANDIDATE_CHECKS
                            .with(|checks| checks.set(checks.get() + 1));
                        MEMORY_SEPARATION_RECURSIVE_CANDIDATE_CHECKS
                            .with(|checks| checks.set(checks.get() + 1));
                    }
                    let proved =
                        pointer_in_memory_range_for_memory_resolution(left, left_range, self)
                            && pointer_in_memory_range_for_memory_resolution(
                                right,
                                right_range,
                                self,
                            )
                            || pointer_in_memory_range_for_memory_resolution(
                                right, left_range, self,
                            ) && pointer_in_memory_range_for_memory_resolution(
                                left,
                                right_range,
                                self,
                            );
                    let proved = proved
                        && !self.memory_ranges_overlap_after_base_equality(left_range, right_range);
                    if proved {
                        record_candidate(proposition);
                    }
                    proved
                }) || composition_candidate(&|pointer, range| {
                    pointer_in_memory_range_for_memory_resolution(pointer, range, self)
                })
            },
        )
    }

    pub(in crate::kernel) fn memory_ranges_proven_disjoint_by_explicit_separation_for_memory_resolution(
        &self,
        left: &MemoryRange,
        right: &MemoryRange,
    ) -> bool {
        if left.base().blocks_proven_distinct(right.base()) {
            return true;
        }
        // Exact byte overlap cannot be undone by a separation certificate.
        // Coverage and call transfer frequently ask this of a held range and
        // its own subrange; do not search unrelated authority for that pair.
        if crate::kernel::primitives::constant_memory_overlap(left, right) == Some(true) {
            return false;
        }
        if self.memory_ranges_overlap_after_base_equality(left, right) {
            return false;
        }
        let Some(_query) = crate::kernel::reasoning::ResolutionQueryGuard::enter(
            crate::kernel::reasoning::ResolutionQuery::RangesSeparate(left.clone(), right.clone()),
        ) else {
            return false;
        };
        if self
            .borrow_partition_separated_members(
                left.base(),
                right.base(),
                |range| memory_range_contained_for_memory_resolution(left, range, self),
                |range| memory_range_contained_for_memory_resolution(right, range, self),
            )
            .is_some()
        {
            return true;
        }
        // Separate sides need not have the same logical element width.
        // Each query is contained in its own certificate side below.
        // Two owned members in the ranges' blocks: listed under both
        // (`CompositionMemberIndex`).
        if self
            .composition_members
            .listed_under([], [&left.base().base, &right.base().base])
            .into_iter()
            .any(|resources| resources.proves_owned_memory_ranges_separate_shallow(left, right))
        {
            return true;
        }
        // Prefer certificates where one queried range is structurally inside
        // one side. This gives the other side a single, directed equivalence
        // check instead of exploring both orientations of every separation
        // fact before reaching the structurally relevant certificate.
        let directed = |proposition: &Proposition| {
            let Some((fact_left, fact_right)) = proposition.memory_separation() else {
                return false;
            };
            (memory_range_shallowly_contained_with_facts(left, fact_left, self)
                && memory_range_contained_for_memory_resolution(right, fact_right, self)
                || memory_range_shallowly_contained_with_facts(right, fact_right, self)
                    && memory_range_contained_for_memory_resolution(left, fact_left, self)
                || memory_range_shallowly_contained_with_facts(right, fact_left, self)
                    && memory_range_contained_for_memory_resolution(left, fact_right, self)
                || memory_range_shallowly_contained_with_facts(left, fact_right, self)
                    && memory_range_contained_for_memory_resolution(right, fact_left, self))
                && !self.memory_ranges_overlap_after_base_equality(fact_left, fact_right)
        };
        // Each certificate shape has one shallow side, which a narrow query
        // range meets only in its own block.
        if if !left.has_wide_bounds() && !right.has_wide_bounds() {
            self.memory_separations_near(
                [&left.base().base, &right.base().base],
                [left.base(), right.base()],
            )
            .into_iter()
            .any(directed)
        } else {
            self.separation_facts_related_to(left, right, directed)
        } {
            return true;
        }
        // Both sides by memory resolution, which can cross blocks through
        // any proven base equality.
        self.separation_facts_related_to(left, right, |proposition| {
            let Some((fact_left, fact_right)) = proposition.memory_separation() else {
                return false;
            };
            (memory_range_contained_for_memory_resolution(left, fact_left, self)
                && memory_range_contained_for_memory_resolution(right, fact_right, self)
                || memory_range_contained_for_memory_resolution(right, fact_left, self)
                    && memory_range_contained_for_memory_resolution(left, fact_right, self))
                && !self.memory_ranges_overlap_after_base_equality(fact_left, fact_right)
        }) || self.composition_separates_owned_ranges(left, right)
    }

    /// Whether `certifies` holds of a stated memory separation that can
    /// contain `left` and `right`. A side contains a queried range only up
    /// to memory resolution, which reaches a block through a proven base
    /// equality, so the candidates are the separations filed under the
    /// blocks related to either queried base, including wide sides
    /// (`memory_separations_near`). Debug builds compare every answer with
    /// the scan of every separation.
    fn separation_facts_related_to(
        &self,
        left: &MemoryRange,
        right: &MemoryRange,
        certifies: impl Fn(&Proposition) -> bool,
    ) -> bool {
        let blocks = [left.base(), right.base()]
            .into_iter()
            .flat_map(|base| crate::kernel::primitives::related_pointer_root_blocks(base, self))
            .collect::<BTreeSet<_>>();
        let indexed = self
            .memory_separations_near(blocks.iter(), [left.base(), right.base()])
            .into_iter()
            .any(&certifies);
        #[cfg(debug_assertions)]
        if !crate::instrumentation::in_uncharged_debug_check() {
            crate::instrumentation::uncharged_debug_check(|| {
                let scanned = self.separation_facts.scan_for_upkeep().any(&certifies);
                assert_eq!(
                    indexed, scanned,
                    "the related blocks' separations differ from every separation"
                );
            });
        }
        indexed
    }

    /// Two ranges are separate as distinct owned members of one held
    /// composition, each found among the members under its related roots
    /// (`proves_owned_memory_ranges_separate_by`). Those members are in the
    /// roots' blocks, and owned members of a valid composition are disjoint,
    /// so a composition holding the two finds them; the compositions listed
    /// under those blocks reach one (`CompositionMemberIndex`). Debug builds
    /// compare every answer with the scan.
    fn composition_separates_owned_ranges(&self, left: &MemoryRange, right: &MemoryRange) -> bool {
        let separates = |resources: &ResourceContext| {
            resources.proves_owned_memory_ranges_separate_by(left, right, self, |child, parent| {
                memory_range_contained_for_memory_resolution(child, parent, self)
            })
        };
        let blocks = [left.base(), right.base()]
            .into_iter()
            .flat_map(|base| crate::kernel::primitives::related_pointer_root_blocks(base, self))
            .collect::<BTreeSet<_>>();
        let indexed = self
            .composition_members
            .listed_under([], blocks.iter())
            .into_iter()
            .any(separates);
        #[cfg(debug_assertions)]
        if !crate::instrumentation::in_uncharged_debug_check() {
            crate::instrumentation::uncharged_debug_check(|| {
                let scanned = self.resource_compositions.scan_for_upkeep().any(separates);
                assert_eq!(
                    indexed, scanned,
                    "the listed compositions' owned separation differs from every composition's"
                );
            });
        }
        indexed
    }

    fn pointer_element_index_from_base_with_width(
        &self,
        pointer: &Address,
        base: &Address,
        byte_width: u32,
    ) -> Option<SharedMachineIntegerTerm> {
        let pointer = &self.pointer_in_block(pointer, &base.base)?;
        // Exact syntax and direct offset arithmetic are authoritative on
        // their own. Resolve them before state-aware equality: generated
        // range endpoints commonly retain a literal base plus an index, and
        // sending that shape through memory resolution first recursively
        // compares every nested load in the base expression.
        if let Some(index) = pointer.shared_element_index_from_base_with_width(base, byte_width)
            && index.operand_view().word32_constant().is_some()
        {
            return Some(index);
        }
        if let Some(index) =
            self.pointer_element_index_from_base_for_memory_resolution(pointer, base, byte_width)
        {
            return Some(index);
        }

        let offsets_equal = |left: &AddressOffset, right: &AddressOffset| {
            self.decide_boolean_operand(
                StoredConditionTerm::address_offset_equal(left, right).producer_view(),
            ) == Some(true)
        };
        if let OffsetView::Add(left, right) = pointer.offset.view() {
            if offsets_equal(left, &base.offset) {
                return shared_element_index_from_offset_with_facts(right, byte_width, self);
            }
            if offsets_equal(right, &base.offset) {
                return shared_element_index_from_offset_with_facts(left, byte_width, self);
            }
        }

        if let OffsetView::Add(left, right) = base.offset.view() {
            if offsets_equal(&pointer.offset, left) {
                return shared_element_index_from_offset_with_facts(right, byte_width, self).map(
                    |index| {
                        index_binary(
                            MachineBinaryOp::Subtract,
                            MachineOperandView::Old(&OldMachineTerm::constant(0)),
                            index.operand_view(),
                        )
                    },
                );
            }
            if offsets_equal(&pointer.offset, right) {
                return shared_element_index_from_offset_with_facts(left, byte_width, self).map(
                    |index| {
                        index_binary(
                            MachineBinaryOp::Subtract,
                            MachineOperandView::Old(&OldMachineTerm::constant(0)),
                            index.operand_view(),
                        )
                    },
                );
            }
        }

        if offsets_equal(&pointer.offset, &base.offset) {
            return Some(
                MachineOperandView::Old(&OldMachineTerm::constant(0))
                    .retain(MachineIntegerType::Int32),
            );
        }
        None
    }

    fn pointer_element_index_from_base_for_memory_resolution(
        &self,
        pointer: &Address,
        base: &Address,
        byte_width: u32,
    ) -> Option<SharedMachineIntegerTerm> {
        #[cfg(test)]
        PROOF_AWARE_POINTER_INDEX_QUERIES.with(|queries| queries.set(queries.get() + 1));
        let pointer = &crate::kernel::reasoning::pointer_in_block_for_memory_resolution(
            pointer, &base.base, self,
        )?;
        if pointer.offset == base.offset {
            return Some(
                MachineOperandView::Old(&OldMachineTerm::constant(0))
                    .retain(MachineIntegerType::Int32),
            );
        }
        // A zero-offset object base leaves the pointer's scaled offset as
        // the exact element index. Preserve that symbolic index so the
        // ordinary endpoint checks can certify an in-bounds access directly.
        if matches!(base.offset.view(), OffsetView::Constant(0)) {
            return shared_element_index_from_offset_with_facts(&pointer.offset, byte_width, self);
        }
        let offsets_match_for_resolution = |left: &AddressOffset, right: &AddressOffset| {
            left == right
                || crate::kernel::reasoning::pointer_offsets_proven_equal_for_memory_resolution(
                    left, right, self,
                )
        };
        if let OffsetView::Add(left, right) = pointer.offset.view() {
            if offsets_match_for_resolution(left, &base.offset) {
                return shared_element_index_from_offset_with_facts(right, byte_width, self);
            }
            if offsets_match_for_resolution(right, &base.offset) {
                return shared_element_index_from_offset_with_facts(left, byte_width, self);
            }
        }
        if let OffsetView::Add(left, right) = base.offset.view() {
            if offsets_match_for_resolution(&pointer.offset, left) {
                return shared_element_index_from_offset_with_facts(right, byte_width, self).map(
                    |index| {
                        index_binary(
                            MachineBinaryOp::Subtract,
                            MachineOperandView::Old(&OldMachineTerm::constant(0)),
                            index.operand_view(),
                        )
                    },
                );
            }
            if offsets_match_for_resolution(&pointer.offset, right) {
                return shared_element_index_from_offset_with_facts(left, byte_width, self).map(
                    |index| {
                        index_binary(
                            MachineBinaryOp::Subtract,
                            MachineOperandView::Old(&OldMachineTerm::constant(0)),
                            index.operand_view(),
                        )
                    },
                );
            }
        }
        None
    }

    /// One endpoint bound of a range-membership question, by the exact
    /// routes first and the decision procedure last.
    fn proves_range_bound(&self, field: StoredConditionTerm) -> bool {
        if let Some(known) = self.selected_stored_comparison_value(&field) {
            return known;
        }
        let view = field.producer_view();
        if self.exact_ordering_modulo_canonical_atoms(view)
            || self.nonnegative_successor_by_exact_facts(view)
        {
            return true;
        }
        if view.is_integer_comparison() || view.comparison().is_some() {
            return self.decide_boolean_operand(view) == Some(true);
        }
        field
            .is_pointer_equality()
            .then_some(field)
            .is_some_and(|condition| self.decide(&condition) == Some(true))
    }

    pub(in crate::kernel) fn pointer_in_range_with_width(
        &self,
        pointer: &Address,
        base: &Address,
        start: &OldMachineTerm,
        end: &OldMachineTerm,
        element_width: u32,
    ) -> bool {
        // A loop invariant can establish that a havoced pointer local names
        // an address in an argument-backed range. Its symbolic block cannot
        // be indexed against that range directly, so follow the explicit
        // equality once to the concrete argument block. Restricting the
        // transport to symbolic blocks keeps this bounded and avoids walking
        // equality cycles back into the havoced pointer.
        // The true pointer equalities naming this pointer are filed under it
        // (`address_base_aliases`), so the hop reads them by key.
        if matches!(pointer.base, AddressBase::Symbolic(_))
            && self.exact_pointer_aliases(pointer).any(|equivalent| {
                crate::instrumentation::record_deterministic_work(1);
                super::count_condition_fact_visit();
                !matches!(equivalent.base, AddressBase::Symbolic(_))
                    && self.pointer_in_range_with_width(equivalent, base, start, end, element_width)
            })
        {
            return true;
        }
        let proves = |condition| self.proves_range_bound(condition);
        let range_base = base.offset_by_elements(start.clone(), element_width);
        if let Some(index) =
            self.pointer_element_index_from_base_with_width(pointer, &range_base, element_width)
        {
            let range_length = OldMachineTerm::subtract(end.clone(), start.clone());
            if proves(index_comparison(
                CompareRelation::LessEqual,
                MachineOperandView::Old(&OldMachineTerm::constant(0)),
                index.operand_view(),
            )) && proves(index_comparison(
                CompareRelation::LessThan,
                index.operand_view(),
                MachineOperandView::Old(&range_length),
            )) {
                return true;
            }
        }

        let Some(index) =
            self.pointer_element_index_from_base_with_width(pointer, base, element_width)
        else {
            return false;
        };
        proves(index_comparison(
            CompareRelation::LessEqual,
            MachineOperandView::Old(start),
            index.operand_view(),
        )) && proves(index_comparison(
            CompareRelation::LessThan,
            index.operand_view(),
            MachineOperandView::Old(end),
        ))
    }

    /// An exact ordering fact whose operands match the queried condition's
    /// operands modulo load variables: facts may write a load atom at
    /// a recorded state while the query carries the placeholder load or
    /// the load variable, and all of those are one atom. Bounded by
    /// the exact fact set and term size.
    pub(in crate::kernel) fn exact_ordering_modulo_canonical_atoms<'a>(
        &self,
        condition: impl Into<BooleanOperandView<'a>>,
    ) -> bool {
        let Some((
            MachineIntegerType::Int32,
            relation @ (CompareRelation::LessEqual | CompareRelation::LessThan),
            operands,
        )) = condition.into().comparison()
        else {
            return false;
        };
        let [Some(left), Some(right)] = operands.map(written_order_operand) else {
            return false;
        };
        let key =
            super::word_comparison_match_key(MachineIntegerType::Int32, relation, &left, &right);
        // The index also files the mirrored order under this key. Only a
        // true written machine comparison in that bucket supplies evidence.
        self.condition_facts_by_sides
            .get(&key)
            .is_some_and(|facts| {
                facts.iter().any(|(fact, value)| {
                    crate::instrumentation::record_deterministic_work(1);
                    super::count_condition_fact_visit();
                    *value && fact.0.producer_view().comparison().is_some()
                })
            })
    }

    /// Proves `0 <= t + 1` from two exact facts: `0 <= t` and any exact
    /// strict upper bound `t < u`. The upper bound is the no-overflow
    /// witness — a signed int32 strictly below another cannot be the
    /// maximum, so its successor does not wrap. Exact-fact-only, so range
    /// membership over successor indices (`data[len + 1]` under
    /// `0 <= len` and `len < cap` requires) decides without the general
    /// prover.
    fn nonnegative_successor_by_exact_facts(&self, condition: BooleanOperandView<'_>) -> bool {
        let Some((MachineIntegerType::Int32, CompareRelation::LessEqual, [low, sum])) =
            condition.comparison()
        else {
            return false;
        };
        let Some((MachineIntegerType::Int32, MachineBinaryOp::Add, [term, one])) = sum.binary()
        else {
            return false;
        };
        if low.written_word32() != Some(0) || one.written_word32() != Some(1) {
            return false;
        }
        // The canonical load index is keyed by the written word. Only the
        // selected addend is needed from the outer comparison.
        let Some(term) = written_order_operand(term) else {
            return false;
        };
        let named = match term.as_ref() {
            OldMachineTerm::MemoryLoad(memory, pointer, kind) => Some(
                crate::kernel::canonical_form_of_load_at(memory, pointer.as_ref().clone(), *kind),
            ),
            _ => None,
        };
        let mut forms = std::iter::once(term.as_ref())
            .chain(named.as_ref().filter(|word| *word != term.as_ref()));
        forms.any(|form| {
            let nonnegative =
                StoredConditionTerm::signed_less_equal(OldMachineTerm::constant(0), form.clone());
            (self.selected_stored_comparison_value(&nonnegative) == Some(true)
                || self.exact_ordering_modulo_canonical_atoms(nonnegative.producer_view()))
                // A true `left < _` fact is an order fact filed under the
                // canonical form of `left` (`OrderFactsByLower`).
                && self
                    .order_facts_by_lower
                    .canonical_from(&crate::kernel::eval::canonical_term(form))
                    .any(|fact| {
                        self.condition_facts.stored_value(fact) == Some(true)
                            && fact.producer_view().comparison().is_some_and(|comparison| {
                                let (MachineIntegerType::Int32, CompareRelation::LessThan, [left, _]) = comparison else {
                                    return false;
                                };
                                written_order_operand(left).is_some_and(|left| crate::kernel::eval::terms_have_same_canonical_form(&left, form))
                            })
                    })
        })
    }

    pub(crate) fn proves_resource_contains(&self, parent: &Resource, child: &Resource) -> bool {
        self.proves_resource_contains_inner(parent, child)
    }

    fn proves_resource_contains_inner(&self, parent: &Resource, child: &Resource) -> bool {
        if self.resource_contains_builtin(parent, child) {
            return true;
        }

        let mut seen = BTreeSet::new();
        let mut stack = vec![parent.clone()];
        while let Some(current) = stack.pop() {
            if !seen.insert(current.clone()) {
                continue;
            }
            if self.resource_contains_builtin(&current, child) {
                return true;
            }
            for proposition in self.resource_contains_candidates(&current) {
                let Proposition::ResourceContains {
                    parent: fact_parent,
                    child: fact_child,
                } = proposition
                else {
                    continue;
                };
                if self.resource_contains_builtin(&current, fact_parent) {
                    stack.push(*fact_child.clone());
                }
            }
        }
        false
    }

    /// Address equality from the path facts, intentionally before consulting
    /// any resource-separation premise. A stale separation must not veto the
    /// equality that makes that same premise invalid.
    pub(in crate::kernel) fn pointers_proven_equal_ignoring_memory_separation(
        &self,
        left: &Address,
        right: &Address,
    ) -> bool {
        if left == right {
            return true;
        }
        // SymbolicMemory is addressed: two pointers with equal addresses name the
        // same bytes, whatever objects they designate. A C pointer comparison
        // states exactly that (`program_pointer_comparison_condition`). Such a
        // fact files its address endpoints by object, so a context with none
        // filed asks nothing.
        if self.equality_graph.has_wide_pointer_sources()
            && self.equality_graph.numeric_pointer_words_equal(left, right)
        {
            return true;
        }
        if left.blocks_proven_distinct(right) {
            return false;
        }
        self.pointers_known_equal(left, right)
    }

    /// Physical byte geometry from numeric address classes. A spelling from
    /// a different pointer origin is useful here without transferring that
    /// origin, ownership, or permission to either operand.
    pub(in crate::kernel) fn numeric_access_byte_overlap(
        &self,
        left: &Address,
        left_bytes: u32,
        right: &Address,
        right_bytes: u32,
    ) -> Option<crate::kernel::reasoning::AccessByteOverlap> {
        if !self.equality_graph.has_wide_pointer_sources() {
            return None;
        }
        let (left, right) = self.equality_graph.numeric_address_spellings(left, right);
        if left.base != right.base {
            return None;
        }
        crate::kernel::reasoning::exact_access_byte_overlap(&left, left_bytes, &right, right_bytes)
    }

    /// Whether a recorded separation between these ranges contradicts pointer
    /// equalities now known in this context. Separation is path evidence, so
    /// an entry-time fact is usable only while the ranges it names still miss
    /// each other. When their bases are proven equal, decide overlap in bytes;
    /// unknown bounds fail closed because they cannot validate the separation.
    pub(in crate::kernel) fn memory_ranges_overlap_after_base_equality(
        &self,
        left: &MemoryRange,
        right: &MemoryRange,
    ) -> bool {
        // A separation between ranges already written against the exact same
        // base was not made stale by a later alias. Keep that range authority;
        // the check here is only for formerly distinct base spellings.
        if left.base() == right.base()
            || !self.pointers_proven_equal_ignoring_memory_separation(left.base(), right.base())
        {
            return false;
        }
        if left.has_wide_bounds() || right.has_wide_bounds() {
            if left.element_width() != right.element_width() {
                return true;
            }
            let bounds = |range: &MemoryRange| {
                crate::kernel::primitives::shared_wide_range_bounds(range, self)
            };
            let (Some((left_start, left_end)), Some((right_start, right_end))) =
                (bounds(left), bounds(right))
            else {
                return true;
            };
            return !(self.decide_boolean_operand(
                wide_index_comparison(
                    CompareRelation::LessEqual,
                    left_end.operand_view(),
                    right_start.operand_view(),
                )
                .producer_view(),
            ) == Some(true)
                || self.decide_boolean_operand(
                    wide_index_comparison(
                        CompareRelation::LessEqual,
                        right_end.operand_view(),
                        left_start.operand_view(),
                    )
                    .producer_view(),
                ) == Some(true));
        }
        if left.element_width() == right.element_width()
            && (self.decide_boolean_operand(
                StoredConditionTerm::signed_less_equal(left.end().clone(), right.start().clone())
                    .producer_view(),
            ) == Some(true)
                || self.decide_boolean_operand(
                    StoredConditionTerm::signed_less_equal(
                        right.end().clone(),
                        left.start().clone(),
                    )
                    .producer_view(),
                ) == Some(true))
        {
            return false;
        }
        let (Some(left_start), Some(left_end), Some(right_start), Some(right_end)) = (
            left.signed_constant_start(),
            left.signed_constant_end(),
            right.signed_constant_start(),
            right.signed_constant_end(),
        ) else {
            return true;
        };
        if left_start >= left_end || right_start >= right_end {
            return false;
        }
        let left_width = i64::from(left.element_width());
        let right_width = i64::from(right.element_width());
        let Some(left_start) = left_start.checked_mul(left_width) else {
            return true;
        };
        let Some(left_end) = left_end.checked_mul(left_width) else {
            return true;
        };
        let Some(right_start) = right_start.checked_mul(right_width) else {
            return true;
        };
        let Some(right_end) = right_end.checked_mul(right_width) else {
            return true;
        };
        left_start < right_end && right_start < left_end
    }

    pub(in crate::kernel) fn pointer_overlaps_range_after_path_equality(
        &self,
        pointer: &Address,
        range: &MemoryRange,
    ) -> bool {
        if pointer_in_memory_range_shallow_with_facts(pointer, range, self) {
            return true;
        }
        if self.pointers_proven_equal_ignoring_memory_separation(pointer, range.base()) {
            let (Some(start), Some(end)) =
                (range.signed_constant_start(), range.signed_constant_end())
            else {
                return true;
            };
            return start <= 0 && 0 < end && range.element_width() > 0;
        }
        // A field of an object the range is spelled through another alias of:
        // `arena + 16` against `x[4..5)` of width 4 under `arena == x`. The
        // displacement is a constant, so the element it lands on is decided
        // without a search, and a cell inside the range is never separate
        // from it.
        let OffsetView::Add(object, displacement) = pointer.offset.view() else {
            return false;
        };
        let (OffsetView::Constant(displacement), Some(start), Some(end)) = (
            displacement.view(),
            range.signed_constant_start(),
            range.signed_constant_end(),
        ) else {
            return false;
        };
        let width = i64::from(range.element_width());
        if width == 0 || displacement % width != 0 {
            return false;
        }
        let element = displacement / width;
        let object = pointer.with_offset(object.clone());
        start <= element
            && element < end
            && self.pointers_proven_equal_ignoring_memory_separation(&object, range.base())
    }

    pub(in crate::kernel) fn resource_separation_conflicts_with_equalities(
        &self,
        left: &Resource,
        right: &Resource,
    ) -> bool {
        match (left, right) {
            (Resource::Memory(left), Resource::Memory(right)) => {
                self.memory_ranges_overlap_after_base_equality(left, right)
            }
            _ => false,
        }
    }

    /// A stated separation covering two physical byte spans. Allocation sizes
    /// are unsigned; never reinterpret their high bit as a signed range bound.
    /// Only the matching block-pair bucket is visited. Clause bounds retain
    /// their signed Click meaning and are widened before multiplying widths.
    pub(in crate::kernel) fn proves_stated_byte_separation(
        &self,
        left: &Address,
        left_bytes: u32,
        right: &Address,
        right_bytes: u32,
    ) -> bool {
        let covers = |fact: &MemoryRange, base: &Address, bytes: u32| {
            let Some(delta) = fact
                .base()
                .exact_element_delta_from_base(base, 1, Some(self))
            else {
                return false;
            };
            if !delta.is_constant() {
                return false;
            }
            let bounds = (|| {
                let start = i64::from(fact.constant_start()? as i32)
                    .checked_mul(i64::from(fact.element_width()))?
                    .checked_add(delta.constant)?;
                let end = i64::from(fact.constant_end()? as i32)
                    .checked_mul(i64::from(fact.element_width()))?
                    .checked_add(delta.constant)?;
                Some(start <= 0 && i64::from(bytes) <= end && start < end)
            })();
            bounds == Some(true)
        };
        self.memory_separation_candidates(&left.base, &right.base)
            .any(|(proposition, fact_left, fact_right)| {
                let entails = (covers(fact_left, left, left_bytes)
                    && covers(fact_right, right, right_bytes))
                    || (covers(fact_left, right, right_bytes)
                        && covers(fact_right, left, left_bytes));
                if entails {
                    record_implicit_consulted_premises(self, proposition);
                }
                entails
            })
    }

    pub(crate) fn proves_resource_separate(&self, left: &Resource, right: &Resource) -> bool {
        self.proves_resource_separate_inner(left, right)
    }

    /// Project one selected separation from the live ownership partition.
    /// Each operand must be a different exact owned member, or a memory
    /// range fully contained in a different owned member; views and two
    /// slices of the same member provide no such evidence.
    /// Member lookup uses exact resources or the queried bases and aliases,
    /// without publishing or scanning the whole frame.
    pub(crate) fn proves_held_resources_separate(
        &self,
        resources: &ResourceContext,
        left: &Resource,
        right: &Resource,
    ) -> bool {
        if left == right || self.resource_separation_conflicts_with_equalities(left, right) {
            return false;
        }
        // Two different resources the state owns exactly are separate,
        // whatever kind each is: a folded instance beside a cell as much as
        // two cells.
        if resources
            .exact_resource_facts(left)
            .iter()
            .any(ResourceFact::is_own)
            && resources
                .exact_resource_facts(right)
                .iter()
                .any(ResourceFact::is_own)
        {
            return true;
        }
        // Finding an operand inside a larger owned member is a memory rule.
        let (Resource::Memory(left_range), Resource::Memory(right_range)) = (left, right) else {
            return false;
        };
        let (Some((left_entry, left_owner)), Some((right_entry, right_owner))) = (
            self.held_member_covering_range(resources, left_range),
            self.held_member_covering_range(resources, right_range),
        ) else {
            return false;
        };
        left_entry != right_entry
            && !self.resource_separation_conflicts_with_equalities(
                &Resource::Memory(left_owner.clone()),
                &Resource::Memory(right_owner.clone()),
            )
    }

    fn held_member_covering_range<'a>(
        &self,
        resources: &'a ResourceContext,
        requested: &MemoryRange,
    ) -> Option<(u64, &'a MemoryRange)> {
        // Keep symbolic and wide exact ownership on the fast path above.
        // A fixed-size field/range uses the same complete-access membership
        // judgment as memory framing, including mixed element widths. A
        // range of symbolic size is a member only as itself.
        let (Some(end), Some(start)) = (
            requested.signed_constant_end(),
            requested.signed_constant_start(),
        ) else {
            return resources.exact_owned_memory_member(requested);
        };
        let elements = end.checked_sub(start)?;
        let bytes = u32::try_from(elements)
            .ok()?
            .checked_mul(requested.element_width())?;
        if bytes == 0 {
            return None;
        }
        let pointer = requested.start_pointer();
        for base in additive_base_spellings(&pointer) {
            for alias in std::iter::once(&base).chain(self.exact_pointer_aliases(&base)) {
                for (entry, range) in resources.owned_memory_members_with_base(alias) {
                    if self.kept_range_holds_access(range, &pointer, bytes) {
                        return Some((entry, range));
                    }
                }
            }
        }
        // The immediate spelling index is only a fast path. A transitive
        // address equality must select the same live owner as a checked read
        // or write; do not search unrelated resources or enumerate aliases.
        resources.owned_memory_member_covering_access(&pointer, bytes, self)
    }

    fn proves_resource_separate_inner(&self, left: &Resource, right: &Resource) -> bool {
        if self.resource_separation_conflicts_with_equalities(left, right) {
            return false;
        }
        // Iterated ownership is separate from a range its elements provably
        // miss: another block, or outside the span of every element. One
        // decision, whatever the index range's size; a range that might hold
        // an element is never proved separate.
        match (left, right) {
            (Resource::Iterated(iterated), Resource::Memory(range))
            | (Resource::Memory(range), Resource::Iterated(iterated)) => {
                return crate::kernel::iterated::iterated_separate_from_range(
                    iterated, range, self,
                );
            }
            (Resource::Iterated(_), _) | (_, Resource::Iterated(_)) => return false,
            _ => {}
        }
        // Separation is a claim about bytes, so a range may be spelled at the
        // coordinate its base is proven equal to: the argument block or a
        // storage block its class has, where held ranges are spelled. Address
        // equality decides bytes; it grants no access, which ownership
        // coverage checks separately.
        if let (Resource::Memory(left_range), Resource::Memory(right_range)) = (left, right) {
            let rebase = |range: &MemoryRange| {
                // A union-find representative need not itself be storage:
                // typed local blocks can order after a loaded pointer in the
                // class. Use its maintained storage anchor before the class
                // coordinate, preserving exact allocation identities.
                let storage = self.equality_graph.storage_address(range.base());
                if storage != *range.base() {
                    let (start, end) = range.bound_terms();
                    return Some(range.with_bounds(storage, start.clone(), end.clone()));
                }
                let coordinate = self.equality_graph.canonical_pointer(range.base())?;
                if coordinate.representative == range.base().base
                    || !matches!(coordinate.representative, AddressBase::ExternalArgument)
                        && !matches!(
                            coordinate.representative,
                            AddressBase::Heap(_)
                                | AddressBase::StaticObject { .. }
                                | AddressBase::AutomaticLocal { .. }
                                | AddressBase::ReferenceCarrier { .. }
                                | AddressBase::Temporary(_)
                                | AddressBase::StringLiteral { .. }
                        )
                        && !matches!(&coordinate.representative, AddressBase::Concrete(name) if name != "null")
                {
                    return None;
                }
                let base = Address::new(
                    coordinate.representative,
                    coordinate.offset.to_offset_term()?,
                );
                let (start, end) = range.bound_terms();
                Some(range.with_bounds(base, start.clone(), end.clone()))
            };
            let (rebased_left, rebased_right) = (rebase(left_range), rebase(right_range));
            if (rebased_left.is_some() || rebased_right.is_some())
                && self.proves_resource_separate_inner(
                    &Resource::Memory(rebased_left.unwrap_or_else(|| left_range.clone())),
                    &Resource::Memory(rebased_right.unwrap_or_else(|| right_range.clone())),
                )
            {
                return true;
            }
        }
        if let (Resource::Memory(left), Resource::Memory(right)) = (left, right)
            && (left.base().blocks_proven_distinct(right.base())
                || crate::kernel::primitives::symbolic_ranges_disjoint(left, right))
        {
            return true;
        }

        // Constructor fields and their padding can share an allocation while
        // being spelled at different byte offsets and element widths.
        if let (Resource::Memory(left), Resource::Memory(right)) = (left, right)
            && crate::kernel::primitives::constant_memory_overlap(left, right) == Some(false)
        {
            return true;
        }

        // Exact physical spans keep stated separation across pointer copies.
        // The address-class/span index constructs this selected authority;
        // no alias enumeration or unrelated separation bucket is consulted.
        if let (Resource::Memory(left), Resource::Memory(right)) = (left, right)
            && let Some(fact) =
                self.separated_address_classes
                    .exact_spans(left, right, &self.equality_graph)
        {
            record_implicit_consulted_premises(self, &fact);
            return true;
        }
        if let (Resource::Memory(a), Resource::Memory(b)) = (left, right)
            && self
                .borrow_partition_separated_members(
                    a.base(),
                    b.base(),
                    |range| {
                        self.proves_resource_contains_inner(&Resource::Memory(range.clone()), left)
                    },
                    |range| {
                        self.proves_resource_contains_inner(&Resource::Memory(range.clone()), right)
                    },
                )
                .is_some()
        {
            return true;
        }

        let separation_fact_entails = |fact_left: &Resource, fact_right: &Resource| {
            (self.proves_resource_contains_inner(fact_left, left)
                && self.proves_resource_contains_inner(fact_right, right)
                || self.proves_resource_contains_inner(fact_left, right)
                    && self.proves_resource_contains_inner(fact_right, left))
                && !self.resource_separation_conflicts_with_equalities(fact_left, fact_right)
        };
        // For a memory-memory query, memory-memory separation facts live in
        // the block-pair index and are consulted by the indexed pass below;
        // the linear pass covers only the residual facts with a non-memory
        // side, whose containment can still entail memory separation
        // through a composite body. Any other query shape scans every
        // separation fact: the indexed pass below does not run for it.
        // A non-memory side's containers are found upward from it
        // (`separations_with_side_containing`).
        let memory_memory_query =
            matches!((left, right), (Resource::Memory(_), Resource::Memory(_)));
        let scan_facts: &dyn Fn(&dyn Fn(&Proposition) -> bool) -> bool = &|entails| {
            if memory_memory_query {
                return self.nonmemory_separation_facts.iter().any(entails);
            }
            let keyed = if matches!(left, Resource::Memory(_)) {
                right
            } else {
                left
            };
            let indexed = self
                .separations_with_side_containing(keyed)
                .into_iter()
                .any(entails);
            #[cfg(debug_assertions)]
            if !crate::instrumentation::in_uncharged_debug_check() {
                crate::instrumentation::uncharged_debug_check(|| {
                    let scanned = self.separation_facts.scan_for_upkeep().any(entails);
                    assert_eq!(
                        indexed, scanned,
                        "the separations containing a side differ from every separation"
                    );
                });
            }
            indexed
        };
        let residual_hit = crate::instrumentation::measure_operation(
            "kernel",
            "resource separation",
            "resource separation: residual facts",
            || {
                scan_facts(&|proposition| {
                    let Proposition::ResourceSeparate {
                        left: fact_left,
                        right: fact_right,
                    } = proposition
                    else {
                        return false;
                    };
                    separation_fact_entails(fact_left, fact_right)
                })
            },
        );
        if residual_hit {
            return true;
        }
        // The stated memory separations of this block pair, then the same law
        // asked of each held composition: two owned members of one valid
        // composition are separate.
        if let (Resource::Memory(left_range), Resource::Memory(right_range)) = (left, right)
            && (crate::instrumentation::measure_operation(
                "kernel",
                "resource separation",
                "resource separation: stated block pair",
                || {
                    self.memory_separation_candidates(
                        &left_range.base().base,
                        &right_range.base().base,
                    )
                    .any(|(_, fact_left, fact_right)| {
                        separation_fact_entails(
                            &Resource::Memory(fact_left.clone()),
                            &Resource::Memory(fact_right.clone()),
                        )
                    })
                },
            ) || crate::instrumentation::measure_operation(
                "kernel",
                "resource separation",
                "resource separation: composition members",
                || {
                    self.composition_separated_members(
                        &left_range.start_pointer(),
                        &right_range.start_pointer(),
                        |member| {
                            self.proves_resource_contains_inner(
                                &Resource::Memory(member.clone()),
                                left,
                            )
                        },
                        |member| {
                            self.proves_resource_contains_inner(
                                &Resource::Memory(member.clone()),
                                right,
                            )
                        },
                        |member_left, member_right| {
                            !self.resource_separation_conflicts_with_equalities(
                                &Resource::Memory(member_left.clone()),
                                &Resource::Memory(member_right.clone()),
                            )
                        },
                    )
                    .is_some()
                },
            ))
        {
            return true;
        }

        if crate::instrumentation::measure_operation(
            "kernel",
            "resource separation",
            "resource separation: owned resources",
            || {
                // Two memory sides find their owners in their ranges' blocks,
                // the keys `CompositionMemberIndex` lists a composition
                // under; other resources are matched by identity, which it
                // does not index.
                if let (Resource::Memory(left_range), Resource::Memory(right_range)) = (left, right)
                {
                    self.composition_members
                        .listed_under([], [&left_range.base().base, &right_range.base().base])
                        .into_iter()
                        .any(|resources| {
                            resources.proves_owned_resources_separate(left, right, self)
                        })
                } else {
                    // Each side is matched in its own bucket: a memory side
                    // by block, another by the `OwnedMemberKey`s that hold
                    // every member able to entail it, the keys
                    // `CompositionMemberIndex` lists a composition under.
                    let mut blocks = Vec::new();
                    let mut members = Vec::new();
                    for side in [left, right] {
                        match side {
                            Resource::Memory(range) => blocks.push(range.base().base.clone()),
                            other => members.extend(OwnedMemberKey::probed(
                                &crate::kernel::ResourceFact::View(other.clone()),
                                self,
                            )),
                        }
                    }
                    let separates = |resources: &ResourceContext| {
                        resources.proves_owned_resources_separate(left, right, self)
                    };
                    let indexed = self
                        .composition_members
                        .listed_under_members(blocks.iter(), members.iter())
                        .into_iter()
                        .any(separates);
                    #[cfg(debug_assertions)]
                    if !crate::instrumentation::in_uncharged_debug_check() {
                        crate::instrumentation::uncharged_debug_check(|| {
                            let scanned =
                                self.resource_compositions.scan_for_upkeep().any(separates);
                            assert_eq!(
                                indexed, scanned,
                                "the listed compositions' owned separation differs from every \
                                 composition's"
                            );
                        });
                    }
                    indexed
                }
            },
        ) {
            return true;
        }

        if let (Resource::Memory(left), Resource::Memory(right)) = (left, right) {
            let composition_covers = |target: &MemoryRange, other: &MemoryRange| {
                if target.has_wide_bounds() {
                    return false;
                }
                let covers = |resources: &ResourceContext| {
                    let cover = |ranges: Vec<MemoryRange>| {
                        let intervals = ranges
                            .into_iter()
                            .filter_map(|range| {
                                if range.has_wide_bounds() {
                                    return None;
                                }
                                self.fact_range_interval_on_target(
                                    target,
                                    range.base(),
                                    range.start(),
                                    range.end(),
                                )
                            })
                            .collect();
                        range_intervals_cover_target(target, intervals)
                    };
                    let indexed = cover(resources.owned_memory_ranges_separate_from(
                        target,
                        other,
                        self,
                        |owner, child| self.proves_resource_contains_inner(owner, child),
                    ));
                    #[cfg(debug_assertions)]
                    if crate::instrumentation::separation_candidate_cross_checks_enabled()
                        && !crate::instrumentation::in_uncharged_debug_check()
                    {
                        crate::instrumentation::uncharged_debug_check(|| {
                            let full =
                                cover(resources.owned_memory_ranges_separate_from_full_scan(
                                    &target.base().base,
                                    &Resource::Memory(other.clone()),
                                    |owner, child| {
                                        self.proves_resource_contains_inner(owner, child)
                                    },
                                ));
                            assert_eq!(
                                indexed, full,
                                "indexed separation interval cover differs from full scan"
                            );
                        });
                    }
                    indexed
                };
                // A composition covers `target` with its owned members in
                // `target`'s block, apart from an owner of `other`: a member
                // in `other`'s block or in one its address equals, or a
                // container of such memory through containment facts,
                // walked upward from `other`'s blocks (`memory_containers`,
                // `resource_containers`). The compositions listed under
                // those blocks and the non-memory containers' keys are
                // enough (`CompositionMemberIndex`): one listed under none
                // of them holds no member there beyond its predecessor,
                // which then covers whatever it covers.
                let mut blocks = Vec::new();
                let mut pending_blocks = Vec::new();
                let add_blocks = |range: &MemoryRange,
                                  blocks: &mut Vec<AddressBase>,
                                  pending: &mut Vec<AddressBase>| {
                    let mut add = |block: AddressBase| {
                        if !blocks.contains(&block) {
                            blocks.push(block.clone());
                            pending.push(block);
                        }
                    };
                    add(range.base().base.clone());
                    for pointer in [range.base().clone(), range.start_pointer()] {
                        for (alias, _) in self.pointer_equality_component(&pointer) {
                            add(alias.base.clone());
                        }
                    }
                };
                add_blocks(other, &mut blocks, &mut pending_blocks);
                let mut containers = BTreeSet::new();
                let mut pending_containers = Vec::new();
                loop {
                    let facts = if let Some(block) = pending_blocks.pop() {
                        self.memory_containers.get(&block)
                    } else if let Some(container) = pending_containers.pop() {
                        self.resource_containers.get(container)
                    } else {
                        break;
                    };
                    for fact in facts
                        .into_iter()
                        .flat_map(crate::persistent::PersistentSet::iter)
                    {
                        crate::instrumentation::record_deterministic_work(1);
                        let Proposition::ResourceContains { parent, .. } = fact else {
                            continue;
                        };
                        match &**parent {
                            Resource::Memory(range) => {
                                add_blocks(range, &mut blocks, &mut pending_blocks);
                            }
                            container => {
                                if containers.insert(container) {
                                    pending_containers.push(container);
                                }
                            }
                        }
                    }
                }
                if !blocks.contains(&target.base().base) {
                    blocks.push(target.base().base.clone());
                }
                let members = containers
                    .into_iter()
                    .filter_map(|container| {
                        OwnedMemberKey::exact(&crate::kernel::ResourceFact::View(container.clone()))
                    })
                    .collect::<Vec<_>>();
                let indexed = self
                    .composition_members
                    .listed_under_members(blocks.iter(), members.iter())
                    .into_iter()
                    .any(covers);
                #[cfg(debug_assertions)]
                if !crate::instrumentation::in_uncharged_debug_check() {
                    crate::instrumentation::uncharged_debug_check(|| {
                        let scanned = self.resource_compositions.scan_for_upkeep().any(covers);
                        assert_eq!(
                            indexed, scanned,
                            "the listed compositions' cover differs from every composition's"
                        );
                    });
                }
                indexed
            };
            if crate::instrumentation::measure_operation(
                "kernel",
                "resource separation",
                "resource separation: composition covers",
                || composition_covers(left, right) || composition_covers(right, left),
            ) {
                return true;
            }
            return crate::instrumentation::measure_operation(
                "kernel",
                "resource separation",
                "resource separation: separate-range covers",
                || {
                    self.range_covered_by_resource_separate_ranges(left, right)
                        || self.range_covered_by_resource_separate_ranges(right, left)
                },
            );
        }

        false
    }

    fn resource_contains_builtin(&self, parent: &Resource, child: &Resource) -> bool {
        if parent == child {
            return true;
        }
        let (Resource::Memory(parent), Resource::Memory(child)) = (parent, child) else {
            return false;
        };
        if self.memory_ranges_proven_equal(parent, child) {
            return true;
        }
        if parent.has_wide_bounds() || child.has_wide_bounds() {
            return crate::kernel::primitives::wide_memory_range_covers(parent, child, self);
        }
        // Constant byte intervals can cross element-width boundaries. Compare
        // the complete child span, not merely its first addressed element.
        fn constant_delta(offset: &AddressOffset, base: &AddressOffset) -> Option<i64> {
            if offset == base {
                return Some(0);
            }
            match (offset.view(), base.view()) {
                (OffsetView::Constant(a), OffsetView::Constant(b)) => a.checked_sub(b),
                (OffsetView::Add(a, b), _) => match b.view() {
                    OffsetView::Constant(bytes) => constant_delta(a, base)?.checked_add(bytes),
                    _ => match a.view() {
                        OffsetView::Constant(bytes) => constant_delta(b, base)?.checked_add(bytes),
                        _ => None,
                    },
                },
                (_, OffsetView::Add(a, b)) => match b.view() {
                    OffsetView::Constant(bytes) => constant_delta(offset, a)?.checked_sub(bytes),
                    _ => None,
                },
                _ => None,
            }
        }
        if parent.base().base == child.base().base
            && let (Some(delta), Some(lo), Some(hi), Some(inner_lo), Some(inner_hi)) = (
                constant_delta(&child.base().offset, &parent.base().offset),
                parent.start().as_const(),
                parent.end().as_const(),
                child.start().as_const(),
                child.end().as_const(),
            )
        {
            let lo = i128::from(lo as i32) * i128::from(parent.element_width());
            let hi = i128::from(hi as i32) * i128::from(parent.element_width());
            let inner_lo =
                i128::from(delta) + i128::from(inner_lo as i32) * i128::from(child.element_width());
            let inner_hi =
                i128::from(delta) + i128::from(inner_hi as i32) * i128::from(child.element_width());
            return lo <= hi
                && inner_lo <= inner_hi
                && (inner_lo == inner_hi || lo <= inner_lo && inner_hi <= hi);
        }
        // The element-membership rule below checks one parent element. A
        // differently sized child needs a byte-span proof, not that rule.
        if parent.element_width() != child.element_width() {
            return false;
        }
        if OldMachineTerm::subtract(child.end().clone(), child.start().clone()).as_const()
            == Some(1)
        {
            let child_pointer = child
                .base
                .offset_by_elements(child.start().clone(), child.element_width());
            return self.pointer_in_range_with_width(
                &child_pointer,
                parent.base(),
                parent.start(),
                parent.end(),
                parent.element_width(),
            );
        }
        self.range_covered_by_fact_range(child, parent.base(), parent.start(), parent.end())
    }

    fn memory_ranges_proven_equal(&self, left: &MemoryRange, right: &MemoryRange) -> bool {
        if left.has_wide_bounds() || right.has_wide_bounds() {
            return crate::kernel::primitives::wide_memory_range_covers(left, right, self)
                && crate::kernel::primitives::wide_memory_range_covers(right, left, self);
        }
        let left_length = memory_range_length_term(left);
        let right_length = memory_range_length_term(right);
        left.element_width() == right.element_width()
            && self.pointers_proven_equal_for_fact_transport(left.base(), right.base())
            && self.bitvector_terms_equal_for_fact_transport(left.start(), right.start())
            && self.bitvector_terms_equal_for_fact_transport(&left_length, &right_length)
    }

    fn pointers_proven_equal_for_fact_transport(&self, left: &Address, right: &Address) -> bool {
        if pointers_proven_equal_by_reasoning(left, right, self) {
            return true;
        }
        if left.base != right.base {
            return false;
        }
        let Some(element_width) = common_pointer_offset_element_width(&left.offset, &right.offset)
        else {
            return false;
        };
        let (Some(left), Some(right)) = (
            shared_element_index_from_offset(&left.offset, element_width),
            shared_element_index_from_offset(&right.offset, element_width),
        ) else {
            return false;
        };
        self.bitvector_terms_equal_for_fact_transport_views(
            left.operand_view(),
            right.operand_view(),
        )
    }

    fn bitvector_terms_equal_for_fact_transport(
        &self,
        left: &OldMachineTerm,
        right: &OldMachineTerm,
    ) -> bool {
        self.bitvector_terms_equal_for_fact_transport_views(
            MachineOperandView::Old(left),
            MachineOperandView::Old(right),
        )
    }

    fn bitvector_terms_equal_for_fact_transport_views(
        &self,
        left: MachineOperandView<'_>,
        right: MachineOperandView<'_>,
    ) -> bool {
        if self.bitvector_terms_equal_for_transport_views(left, right) {
            return true;
        }
        if memory_operand_reads_equal_for_fact_transport(left, right, self) {
            return true;
        }
        match (left.binary(), right.binary()) {
            (Some((lf, lo, [la, lb])), Some((rf, ro, [ra, rb])))
                if lf == rf
                    && lf.format().bits() == 32
                    && lo == ro
                    && matches!(
                        lo,
                        MachineBinaryOp::Add
                            | MachineBinaryOp::Subtract
                            | MachineBinaryOp::Multiply
                    ) =>
            {
                self.bitvector_terms_equal_for_fact_transport_views(la, ra)
                    && self.bitvector_terms_equal_for_fact_transport_views(lb, rb)
            }
            _ => false,
        }
    }

    fn range_covered_by_resource_separate_ranges(
        &self,
        target: &MemoryRange,
        other: &MemoryRange,
    ) -> bool {
        if target.has_wide_bounds() {
            return false;
        }
        let mut intervals = Vec::new();
        // The separations between the blocks of the target's base and
        // `other`'s, each with its exact aliases, and those with a non-memory
        // side, which may contain `other` through a composite body: the
        // block-pair index and its residue.
        let blocks = |base: &Address| {
            let mut blocks = vec![base.base.clone()];
            for alias in self.exact_pointer_aliases(base) {
                if !blocks.contains(&alias.base) {
                    blocks.push(alias.base.clone());
                }
            }
            blocks
        };
        let mut candidates = Vec::new();
        for target_block in blocks(target.base()) {
            for other_block in blocks(other.base()) {
                for (proposition, _, _) in
                    self.memory_separation_candidates(&target_block, &other_block)
                {
                    crate::instrumentation::record_deterministic_work(1);
                    if !candidates.contains(&proposition) {
                        candidates.push(proposition);
                    }
                }
            }
        }
        candidates.extend(self.nonmemory_separation_facts.iter());
        for proposition in candidates {
            let Proposition::ResourceSeparate { left, right } = proposition else {
                continue;
            };
            if self.resource_separation_conflicts_with_equalities(left, right) {
                continue;
            }

            if self.proves_resource_contains(right, &Resource::Memory(other.clone()))
                && let Resource::Memory(left) = &**left
                && !left.has_wide_bounds()
                && let Some(interval) = self.fact_range_interval_on_target(
                    target,
                    left.base(),
                    left.start(),
                    left.end(),
                )
            {
                intervals.push(interval);
            }

            if self.proves_resource_contains(left, &Resource::Memory(other.clone()))
                && let Resource::Memory(right) = &**right
                && !right.has_wide_bounds()
                && let Some(interval) = self.fact_range_interval_on_target(
                    target,
                    right.base(),
                    right.start(),
                    right.end(),
                )
            {
                intervals.push(interval);
            }
        }
        range_intervals_cover_target(target, intervals)
    }

    fn fact_range_interval_on_target(
        &self,
        target: &MemoryRange,
        base: &Address,
        start: &OldMachineTerm,
        end: &OldMachineTerm,
    ) -> Option<(i64, i64)> {
        let base = &self.pointer_in_block(base, &target.base.base)?;
        let base_delta = self.pointer_element_index_from_base_with_width(
            base,
            &target.base,
            target.element_width(),
        )?;
        let start = index_binary(
            MachineBinaryOp::Add,
            base_delta.operand_view(),
            MachineOperandView::Old(start),
        );
        let end = index_binary(
            MachineBinaryOp::Add,
            base_delta.operand_view(),
            MachineOperandView::Old(end),
        );
        Some((
            signed_index_constant(start.operand_view())?,
            signed_index_constant(end.operand_view())?,
        ))
    }

    /// Whether an access of `byte_width` bytes at element `index` of a range
    /// whose elements are `element_width` bytes lies wholly outside
    /// `start..end`.
    ///
    /// The access spans [`access_element_span`] elements from `index`, not
    /// one. It is outside the range when it ends at or before the range
    /// starts, or starts at or after the range ends. Deciding it from `index`
    /// alone — `index < start || end <= index` — let an `int64` read at the
    /// element just below a range be called separate from it, while its upper
    /// half sits on the range's first element; every framing route that asks
    /// this question then carried the read across a write there.
    ///
    /// `access_element_span` is the exclusion side's count and deliberately
    /// not [`authorized_access_element_length`]: eight bytes at an address
    /// could be a pointer or an `int64`, and the permission side's struct
    /// field rule reads that width as one four-byte field. The two may
    /// disagree only in this direction — a range may authorize an access it is
    /// not proven separate from, which costs a framing conclusion, while the
    /// reverse is the false theorem.
    ///
    /// Returns `None` when the access has no element span in this range's
    /// coordinates, which is the same declining that
    /// [`Self::pointer_access_in_range`] does rather than rounding onto a
    /// boundary.
    fn constant_access_outside_range(
        index: i64,
        start: i64,
        end: i64,
        byte_width: u32,
        element_width: u32,
    ) -> Option<bool> {
        let length = crate::kernel::memory_history::access_element_span(byte_width, element_width)?;
        Some(
            index
                .checked_add(length)
                .is_some_and(|access_end| access_end <= start)
                || end <= index,
        )
    }

    /// The unsigned 64-bit element index of an access at `pointer` from
    /// `base`. Beside the exact wide forms
    /// ([`Address::shared_wide_element_index_from_base`]), an offset already
    /// rewritten to a signed 32-bit index is read back: `(int32)i` scaled,
    /// or `(int32)i + c`, is the offset of `i` or `i + c` when that 64-bit
    /// value is decided to be at most `INT_MAX`, since truncation commutes
    /// with the addition and is then exact and nonnegative. Any other `int32`
    /// index is read as its sign extension.
    pub(in crate::kernel) fn shared_wide_element_index_of_access(
        &self,
        pointer: &Address,
        base: &Address,
        element_width: u32,
    ) -> Option<SharedMachineIntegerTerm> {
        let literal = |value| {
            let root = KernelTerm::retained_native_machine_operand(
                MachineIntegerType::UInt64,
                &OldMachineTerm::uint64_constant(value),
            );
            MachineOperandView::Shared(&root).retain(MachineIntegerType::UInt64)
        };
        let cast = |value: MachineOperandView<'_>, source, encoding| {
            let root = KernelTerm::machine_cast_shared(
                encoding,
                source,
                MachineIntegerType::UInt64,
                KernelTerm::retained_machine_operand(source, value),
            );
            MachineOperandView::Shared(&root).retain(MachineIntegerType::UInt64)
        };
        if let Some(index) = pointer.shared_wide_element_index_from_base(base, element_width) {
            return Some(index);
        }
        // A negative signed index has its high bit set when read unsigned,
        // placing it beyond every permitted wide range endpoint.
        if let Some(delta) = pointer.offset_from_base(base)
            && let OffsetView::Int64Scaled {
                index: value,
                byte_width,
                unsigned: false,
            } = delta.view()
            && byte_width == i64::from(element_width)
        {
            return Some(if let Some(value) = value.operand_view().int64_constant() {
                literal(value as u64)
            } else {
                cast(
                    value.operand_view(),
                    MachineIntegerType::Int64,
                    MachineCastSpelling::UInt64FromInt64,
                )
            });
        }
        if let Some(delta) = pointer.offset_from_base(base)
            && let OffsetView::Add(first, second) = delta.view()
        {
            let width = i64::from(element_width);
            let whole_elements = |offset: &AddressOffset| match offset.view() {
                OffsetView::Constant(bytes) if bytes >= 0 && bytes % width == 0 => {
                    Some((bytes / width) as u64)
                }
                OffsetView::Int64Scaled {
                    index,
                    byte_width,
                    unsigned: true,
                } if byte_width == width => index.operand_view().uint64_constant(),
                _ => None,
            };
            let symbolic_index = |offset: &AddressOffset| match offset.view() {
                OffsetView::Int64Scaled {
                    index,
                    byte_width,
                    unsigned: true,
                } if byte_width == width && index.operand_view().uint64_constant().is_none() => {
                    Some(index)
                }
                _ => None,
            };
            let stepped = symbolic_index(first)
                .zip(whole_elements(second))
                .or_else(|| symbolic_index(second).zip(whole_elements(first)));
            // Advancing a native index requires the same complete no-wrap bound.
            if let Some((index, elements)) = stepped
                && self.decide_boolean_operand(
                    wide_index_comparison(
                        CompareRelation::LessEqual,
                        index.operand_view(),
                        literal(u64::MAX - elements).operand_view(),
                    )
                    .producer_view(),
                ) == Some(true)
            {
                return Some(wide_index_binary(
                    MachineBinaryOp::Add,
                    index.operand_view(),
                    literal(elements).operand_view(),
                ));
            }
            if let (Some(outer), Some(inner)) = (symbolic_index(first), symbolic_index(second)) {
                let small = |index: &SharedMachineIntegerTerm| {
                    self.decide_boolean_operand(
                        wide_index_comparison(
                            CompareRelation::LessEqual,
                            index.operand_view(),
                            literal(i64::MAX as u64).operand_view(),
                        )
                        .producer_view(),
                    ) == Some(true)
                };
                if small(&outer) && small(&inner) {
                    return Some(wide_index_binary(
                        MachineBinaryOp::Add,
                        outer.operand_view(),
                        inner.operand_view(),
                    ));
                }
            }
        }
        let delta = pointer.offset_from_base(base)?;
        let OffsetView::Int32Scaled {
            index: value,
            byte_width,
        } = delta.view()
        else {
            return None;
        };
        if byte_width != i64::from(element_width) {
            return None;
        }
        Some(
            crate::kernel::primitives::checked_shared_native_range_endpoint(
                value.operand_view(),
                self,
            )
            .unwrap_or_else(|| {
                cast(
                    value.operand_view(),
                    MachineIntegerType::Int32,
                    MachineCastSpelling::UInt64FromInt32,
                )
            }),
        )
    }

    /// A complete aligned access lies outside a native range. Both byte
    /// spans remain non-wrapping; a low-word index supplies no separation.
    fn pointer_access_outside_wide_range(
        &self,
        pointer: &Address,
        bytes: u32,
        range: &MemoryRange,
    ) -> bool {
        if !range.has_wide_bounds() {
            return false;
        }
        let (start, end) = range.retained_bounds();
        let start = start.operand_view();
        let end = end.operand_view();
        let width = range.element_width();
        let Some(span) = crate::kernel::memory_history::access_element_span(bytes, width)
            .and_then(|span| u64::try_from(span).ok())
        else {
            return false;
        };
        let selected = self
            .equality_graph
            .pointer_at_base(pointer, range.base())
            .unwrap_or_else(|| pointer.clone());
        let Some(index) = self.shared_wide_element_index_of_access(&selected, range.base(), width)
        else {
            return false;
        };
        let limit = i64::MAX as u64 / u64::from(width);
        let Some(last_start) = limit.checked_sub(span) else {
            return false;
        };
        let holds = |lower: MachineOperandView<'_>, upper: MachineOperandView<'_>| {
            lower
                .try_retain(MachineIntegerType::UInt64)
                .zip(upper.try_retain(MachineIntegerType::UInt64))
                .is_some_and(|(lower, upper)| lower == upper)
                || self.decide_boolean_operand(
                    wide_index_comparison(CompareRelation::LessEqual, lower, upper).producer_view(),
                ) == Some(true)
        };
        holds(
            end,
            MachineOperandView::Old(&OldMachineTerm::uint64_constant(limit)),
        ) && holds(
            index.operand_view(),
            MachineOperandView::Old(&OldMachineTerm::uint64_constant(last_start)),
        ) && (holds(end, index.operand_view()) || {
            let access_end = wide_index_binary(
                MachineBinaryOp::Add,
                index.operand_view(),
                MachineOperandView::Old(&OldMachineTerm::uint64_constant(span)),
            );
            holds(access_end.operand_view(), start)
        })
    }

    /// [`Self::pointer_access_in_range`] or [`Self::pointer_access_in_wide_range`],
    /// as `range`'s index kind requires. A wide range places whole-element
    /// accesses, and fields of a struct-array byte range.
    pub(in crate::kernel) fn pointer_access_in_held_range(
        &self,
        pointer: &Address,
        byte_width: u32,
        range: &MemoryRange,
    ) -> bool {
        if range.has_wide_bounds() {
            return self.pointer_access_in_wide_range(pointer, byte_width, range);
        }
        self.pointer_access_in_range(
            pointer,
            byte_width,
            range.base(),
            range.start(),
            range.end(),
            range.element_width(),
        )
    }

    /// Whether an access of `byte_width` bytes at `pointer` lies in a wide
    /// range holding `m` structs of `k` bytes ([`wide_struct_array_count`]:
    /// the byte range `base[0..m * k]` or the `k`-byte element range
    /// `base[0..m]`), for an access inside one struct: a constant byte offset
    /// `c` with
    /// `ceil((c + byte_width) / k) <= m`, or a field of element `i`,
    /// `i * k + c` ([`scaled_element_offset`]) with `c + byte_width <= k`,
    /// with `0 <= i < m` ([`wide_index_bound_conditions`]). False when the
    /// range or the offset has another shape or a comparison is not decided;
    /// the caller then tries the whole-element rule.
    ///
    /// The byte comparison `offset + byte_width <= m * k` reads the wrapping
    /// `uint64` product, which the facts about `m` do not decide. The element
    /// comparisons are equivalent once `m <= i64::MAX / k` is decided, which
    /// this rule decides itself: then `m * k` is the mathematical byte count
    /// and at most `i64::MAX`, the object-size limit the whole-element rule
    /// asks of its end. (A heap block's range ends at its size, which was
    /// admitted with that bound decided; an element range's own span guard
    /// is the same bound.)
    ///
    /// [`scaled_element_offset`]: crate::kernel::reasoning::scaled_element_offset
    /// [`wide_index_bound_conditions`]: crate::kernel::reasoning::wide_index_bound_conditions
    pub(in crate::kernel) fn field_access_in_wide_struct_array(
        &self,
        pointer: &Address,
        byte_width: u32,
        range: &MemoryRange,
    ) -> bool {
        byte_width > 0 && self.place_in_wide_struct_array(pointer, byte_width, range)
    }

    /// Whether `pointer` is a position in a wide struct array
    /// ([`wide_struct_array_count`]) that may be formed: the formation rule
    /// a heap block's 64-bit size uses (`wide_element_block_bounds` in
    /// `eval/operators.rs`), over a held range's own struct count. A constant
    /// byte offset `c` is `ceil(c / k) <= m`, and `i * k + c` with
    /// `0 <= c < k` is `i <= m` when `c == 0` (the one-past position), else
    /// `i < m`. The bound `m <= i64::MAX / k` is decided as for an access.
    pub(in crate::kernel) fn position_in_wide_struct_array(
        &self,
        pointer: &Address,
        range: &MemoryRange,
    ) -> bool {
        self.place_in_wide_struct_array(pointer, 0, range)
    }

    /// An access of `byte_width` bytes, or with `byte_width == 0` a formed
    /// position, inside one struct of a wide struct array.
    fn place_in_wide_struct_array(
        &self,
        pointer: &Address,
        byte_width: u32,
        range: &MemoryRange,
    ) -> bool {
        let Some((count, stride)) = wide_struct_array_count(range) else {
            return false;
        };
        let bytes = i64::from(byte_width);
        let holds = |condition: StoredConditionTerm| {
            self.decide_boolean_operand(condition.producer_view()) == Some(true)
        };
        let exact = || {
            holds(wide_index_comparison(
                CompareRelation::LessEqual,
                count,
                MachineOperandView::Old(&OldMachineTerm::uint64_constant(
                    (i64::MAX / stride) as u64,
                )),
            ))
        };
        let Some(offset) = pointer.offset_from_base(range.base()) else {
            return false;
        };
        if let OffsetView::Constant(field) = offset.view() {
            // A constant offset before the range is never inside it.
            let Some(last) = (field >= 0)
                .then(|| field.checked_add(bytes))
                .flatten()
                .and_then(|last| u64::try_from(last).ok())
            else {
                return false;
            };
            let bound = OldMachineTerm::uint64_constant(last.div_ceil(stride as u64));
            return exact()
                && holds(wide_index_comparison(
                    CompareRelation::LessEqual,
                    MachineOperandView::Old(&bound),
                    count,
                ));
        }
        let Some(element) = crate::kernel::reasoning::scaled_element_offset(&offset) else {
            return false;
        };
        if element.stride != stride
            || !(0..stride).contains(&element.field)
            || element
                .field
                .checked_add(bytes)
                .is_none_or(|last| last > stride)
        {
            return false;
        }
        // Only the start of an element may be one past the last one.
        let strict = bytes > 0 || element.field != 0;
        exact()
            && crate::kernel::reasoning::wide_index_bound_conditions(
                &element.index,
                element.signed,
                count,
                strict,
                self,
            )
            .into_iter()
            .all(holds)
    }

    /// Whether an access of `byte_width` bytes at `pointer` lies in the wide
    /// range `base[start..end]` of `element_width`-byte elements.
    ///
    /// A field of a struct in a byte range `base[0..m * k]` or a struct
    /// range `base[0..m]` is placed over the struct count
    /// ([`Self::field_access_in_wide_struct_array`]). A byte range can also
    /// cover a wider access by containing its entire byte interval.
    /// Otherwise the access must be one whole element at an exact offset `i *
    /// element_width` from the base, where `i` is an unsigned 64-bit index
    /// (or a constant), with `start <= i`, `i < end` and `end <= i64::MAX /
    /// element_width` decided as 64-bit unsigned comparisons. The last is
    /// the object-size limit: under it `i * element_width` does not exceed
    /// `i64::MAX`, so the offset term is the mathematical offset and the
    /// two comparisons place the access. No 32-bit reading of an index or a
    /// bound takes part.
    pub(in crate::kernel) fn pointer_access_in_wide_range(
        &self,
        pointer: &Address,
        byte_width: u32,
        range: &MemoryRange,
    ) -> bool {
        // A range with holes holds only its other fields, by the field rules.
        if range.has_holes() {
            return false;
        }
        if !range.has_wide_bounds() {
            return false;
        }
        let (start, end) = range.retained_bounds();
        let start = start.operand_view();
        let end_view = end.operand_view();
        let base = range.base();
        let element_width = range.element_width();
        // Byte ranges may cover a wider access. Apart from byte ranges,
        // only a struct array places an access with a different width.
        if byte_width != element_width
            && element_width != 1
            && wide_struct_array_count(range).is_none()
        {
            return false;
        }
        let resolved = if pointer == base || self.pointers_known_equal(pointer, base) {
            base.clone()
        } else {
            self.equality_graph
                .pointer_at_base(pointer, base)
                .unwrap_or_else(|| pointer.clone())
        };
        if self.field_access_in_wide_struct_array(&resolved, byte_width, range) {
            return true;
        }
        if element_width == 1 && byte_width > 1 {
            let bytes =
                MemoryRange::new_with_element_width(resolved, 0u32.into(), byte_width.into(), 1);
            return crate::kernel::primitives::wide_memory_range_covers(range, &bytes, self);
        }
        if byte_width != element_width {
            return false;
        }
        let Some(index) = self.shared_wide_element_index_of_access(&resolved, base, element_width)
        else {
            return false;
        };
        let limit = i64::MAX as u64 / u64::from(element_width);
        let holds = |relation, left: MachineOperandView<'_>, right: MachineOperandView<'_>| {
            self.decide_boolean_operand(
                wide_index_comparison(relation, left, right).producer_view(),
            ) == Some(true)
        };
        let below_equal_spelling = || {
            let Some((MachineIntegerType::UInt64, MachineBinaryOp::Subtract, [whole, taken])) =
                index.operand_view().binary()
            else {
                return false;
            };
            (holds(CompareRelation::Equal, whole, end_view)
                || holds(CompareRelation::Equal, end_view, whole))
                && (holds(
                    CompareRelation::LessThan,
                    wide_index_binary(MachineBinaryOp::Subtract, end_view, taken).operand_view(),
                    end_view,
                ) || (holds(
                    CompareRelation::LessEqual,
                    MachineOperandView::Old(&OldMachineTerm::uint64_constant(1)),
                    taken,
                ) && holds(CompareRelation::LessEqual, taken, end_view)))
        };
        // A successor endpoint must still owe its original no-wrap guard.
        let below_unwrapped_successor = || {
            let Some((MachineIntegerType::UInt64, MachineBinaryOp::Add, [whole, added])) =
                end_view.binary()
            else {
                return false;
            };
            let Some(added) = added.uint64_constant().filter(|value| *value >= 1) else {
                return false;
            };
            holds(
                CompareRelation::LessEqual,
                whole,
                MachineOperandView::Old(&OldMachineTerm::uint64_constant(u64::MAX - added)),
            ) && (index
                .operand_view()
                .uint64_constant()
                .is_some_and(|value| value < added)
                || holds(CompareRelation::LessEqual, index.operand_view(), whole)
                || holds(CompareRelation::Equal, index.operand_view(), whole))
        };
        (start.uint64_constant() == Some(0)
            || holds(CompareRelation::LessEqual, start, index.operand_view()))
            && (holds(CompareRelation::LessThan, index.operand_view(), end_view)
                || below_equal_spelling()
                || below_unwrapped_successor())
            && holds(
                CompareRelation::LessEqual,
                end_view,
                MachineOperandView::Old(&OldMachineTerm::uint64_constant(limit)),
            )
    }

    /// Check an access in the range's declared index domain.
    pub(in crate::kernel) fn pointer_access_in_memory_range(
        &self,
        pointer: &Address,
        bytes: u32,
        range: &MemoryRange,
    ) -> bool {
        match range.int32_bounds() {
            Some((start, end)) => self.pointer_access_in_range(
                pointer,
                bytes,
                range.base(),
                start,
                end,
                range.element_width(),
            ),
            None => self.pointer_access_in_wide_range(pointer, bytes, range),
        }
    }

    /// Coverage of a complete pointer's opaque domain. Numeric address
    /// classes select candidates; only full bounds identity admits evidence.
    pub(in crate::kernel) fn opaque_pointer_covers(
        &self,
        value: &Pointer,
        position: &Address,
        bytes: u32,
    ) -> bool {
        let Some(origin) = value.bounds_owner() else {
            return false;
        };
        self.opaque_domain_covers(origin, value.address(), position, bytes)
    }

    /// Coverage evidence that the opaque domain `origin` contains the
    /// `bytes` at `position`, for a pointer at `address` in that domain.
    pub(in crate::kernel) fn opaque_domain_covers(
        &self,
        origin: &Address,
        address: &Address,
        position: &Address,
        bytes: u32,
    ) -> bool {
        self.equality_graph
            .subobject_coverage_facts(origin)
            .iter()
            .any(|fact| {
                let Proposition::Predicate { arguments, .. } = fact else {
                    return false;
                };
                let Some(term_source_0 @ Term::ProgramValue(_)) = arguments.first() else {
                    return false;
                };
                let (Some(ProgramValue::Pointer(source)),) =
                    (term_source_0.program_value_native(),)
                else {
                    return false;
                };
                if !self.bounds_owners_equal(origin, source.address()) {
                    return false;
                }
                let covered = if let Some(range) = SubobjectBounds::covered_wide_range(fact) {
                    // A field of the symbolic object these bounds cover is
                    // inside it, by the layout's rule.
                    if crate::kernel::primitives::symbolic_object_covers_field(
                        &range,
                        &MemoryRange::new_with_element_width(
                            position.clone(),
                            0u32.into(),
                            bytes.into(),
                            1,
                        ),
                    ) {
                        return true;
                    }
                    let contains = |pointer| {
                        crate::kernel::primitives::pointer_formation_in_range(
                            pointer, address, &range, self,
                        )
                    };
                    contains(position) && (bytes == 0 || contains(&position.offset_by_bytes(bytes)))
                } else {
                    SubobjectBounds::covered_range(fact).is_some_and(|(from, count, width)| {
                        let contains = |position: &Address, bytes| {
                            self.pointer_access_in_range(
                                position,
                                bytes,
                                &from,
                                &OldMachineTerm::constant(0),
                                &count,
                                width,
                            )
                        };
                        contains(position, bytes)
                            && (bytes > 0
                                || contains(address, 0)
                                || contains(position, 1)
                                || self.decide_boolean_operand(
                                    StoredConditionTerm::signed_less_than(
                                        OldMachineTerm::constant(0),
                                        count,
                                    )
                                    .producer_view(),
                                ) == Some(true))
                    })
                };
                if covered {
                    record_consulted_premises(self, fact);
                }
                covered
            })
    }

    pub(in crate::kernel) fn pointer_access_in_range(
        &self,
        pointer: &Address,
        byte_width: u32,
        base: &Address,
        start: &OldMachineTerm,
        end: &OldMachineTerm,
        element_width: u32,
    ) -> bool {
        // An owned range keeps its own base spelling. Once the trusted graph
        // proves the access names that base, use that spelling for the range
        // check; a late or transitive equality needs no alias walk. This
        // changes address matching only: the range still supplies authority
        // and its bounds still decide whether the access is covered.
        let resolved = if pointer == base || self.pointers_known_equal(pointer, base) {
            base.clone()
        } else {
            self.equality_graph
                .pointer_at_base(pointer, base)
                .unwrap_or_else(|| pointer.clone())
        };
        let pointer = &resolved;
        // A byte-indexed range uses the same units as the access. Wider
        // elements have their own logical slot rule, including pointer reads.
        if byte_width > 0
            && element_width == 1
            && pointer.base == base.base
            && let (Some(at), Some(origin), Some(start), Some(end)) = (
                pointer.offset.as_const(),
                base.offset.as_const(),
                MachineOperandView::from(start).written_word32(),
                MachineOperandView::from(end).written_word32(),
            )
        {
            let delta = i128::from(at) - i128::from(origin);
            return i128::from(start as i32) <= delta
                && delta + i128::from(byte_width) <= i128::from(end as i32);
        }
        if byte_width > 0 && byte_width < element_width {
            let available = MemoryRange::new_with_element_width(
                base.clone(),
                start.clone(),
                end.clone(),
                element_width,
            );
            let required = MemoryRange::new_with_element_width(
                pointer.clone(),
                0u32.into(),
                byte_width.into(),
                1,
            );
            if crate::kernel::primitives::memory_range_covers_interior_element(
                &available, &required, self,
            ) && !self
                .memory_ranges_proven_disjoint_by_explicit_separation_for_memory_resolution(
                    &available, &required,
                )
            {
                return true;
            }
        }
        let proves_order = |left: MachineOperandView<'_>,
                            right: MachineOperandView<'_>,
                            strict: bool| {
            let condition = if strict {
                index_comparison(CompareRelation::LessThan, left, right)
            } else {
                index_comparison(CompareRelation::LessEqual, left, right)
            };
            self.selected_stored_comparison_value(&condition) == Some(true)
                || self.decide_from_variable_chain(condition.producer_view()) == Some(true)
                || crate::instrumentation::measure_operation(
                    "kernel",
                    "resource read",
                    "resource read: exact order path",
                    || self.has_exact_order_path_views(left, right, strict),
                )
                || crate::instrumentation::measure_operation(
                    "kernel",
                    "resource read",
                    "resource read: fallback order decision",
                    || self.decide_boolean_operand(condition.producer_view()) == Some(true),
                )
                || !strict && self.nonnegative_successor_by_exact_facts(condition.producer_view())
        };
        // Ranges count logical elements, while accesses are measured in
        // bytes. A pointer-sized field is therefore two int32-width
        // elements, but a byte access is one byte element.
        if element_width > 0
            && byte_width.is_multiple_of(element_width)
            && let Some(index) =
                pointer.shared_element_index_from_base_with_width(base, element_width)
            && let Some(logical_access_length) = if byte_width == 0 {
                Some(0)
            } else {
                authorized_access_element_length(byte_width, element_width)
            }
        {
            let exact_within_range = match (
                super::exact_signed_constant_view(index.operand_view(), self),
                super::exact_signed_constant(start, self),
                super::exact_signed_constant(end, self),
            ) {
                (Some(index), Some(start), Some(end)) => {
                    let access_length = i64::from(logical_access_length);
                    start <= index
                        && index
                            .checked_add(access_length)
                            .is_some_and(|access_end| access_end <= end)
                }
                _ => false,
            };
            let within_range = exact_within_range
                || if byte_width == element_width {
                    // A one-element access occupies the half-open interval
                    // [index, index + 1), so its endpoint is expressed by the
                    // strict element-membership check below. Wider accesses
                    // need their successor endpoint to be at most `end`.
                    proves_order(MachineOperandView::Old(start), index.operand_view(), false)
                        && proves_order(index.operand_view(), MachineOperandView::Old(end), true)
                } else {
                    proves_order(MachineOperandView::Old(start), index.operand_view(), false) && {
                        let length = KernelTerm::int32_literal(logical_access_length);
                        let end_index = index_binary(
                            MachineBinaryOp::Add,
                            index.operand_view(),
                            MachineOperandView::Shared(&length),
                        );
                        proves_order(
                            end_index.operand_view(),
                            MachineOperandView::Old(end),
                            false,
                        )
                    }
                };
            if within_range {
                return true;
            }
        }

        // A held range describes a physical byte footprint even when its
        // public bounds use another logical element width. This matters for
        // ABI structs: the allocation's complete int32-indexed access can
        // authorize a uint8 field or a pointer field at its byte offset.
        // Keep this fallback read-only; resource consumption still requires
        // matching logical range units so splitting ownership remains exact.
        let range_base = base.offset_by_elements(start.clone(), element_width);
        let range_bytes = OldMachineTerm::multiply(
            OldMachineTerm::subtract(end.clone(), start.clone()),
            OldMachineTerm::constant(element_width),
        );
        if let Some(byte_offset) = shared_pointer_byte_offset_from_base(pointer, &range_base) {
            let access_end = index_binary(
                MachineBinaryOp::Add,
                byte_offset.operand_view(),
                MachineOperandView::Old(&OldMachineTerm::constant(byte_width)),
            );
            if self.decide_boolean_operand(
                index_comparison(
                    CompareRelation::GreaterEqual,
                    byte_offset.operand_view(),
                    MachineOperandView::Old(&OldMachineTerm::constant(0)),
                )
                .producer_view(),
            ) == Some(true)
                && self.decide_boolean_operand(
                    index_comparison(
                        CompareRelation::LessEqual,
                        access_end.operand_view(),
                        MachineOperandView::Old(&range_bytes),
                    )
                    .producer_view(),
                ) == Some(true)
            {
                return true;
            }
        }
        // The same footprint holding a struct-array element's field: the
        // element index and the field are bounded separately.
        if self.proves_cell_within_strided_region(
            &range_base,
            (&range_bytes).into(),
            pointer,
            byte_width,
            &proves_order,
        ) {
            return true;
        }

        if element_width > 0 && byte_width.is_multiple_of(element_width) {
            let range_base = base.offset_by_elements(start.clone(), element_width);
            let access_length = OldMachineTerm::constant(byte_width / element_width);
            if pointer == &range_base
                && end == &OldMachineTerm::add(start.clone(), access_length.clone())
            {
                return true;
            }
            if let Some(index) =
                self.pointer_element_index_from_base_with_width(pointer, &range_base, element_width)
            {
                let range_length = OldMachineTerm::subtract(end.clone(), start.clone());
                let access_end = index_binary(
                    MachineBinaryOp::Add,
                    index.operand_view(),
                    MachineOperandView::Old(&access_length),
                );
                if self.decide_boolean_operand(
                    index_comparison(
                        CompareRelation::LessEqual,
                        MachineOperandView::Old(&OldMachineTerm::constant(0)),
                        index.operand_view(),
                    )
                    .producer_view(),
                ) == Some(true)
                    && self.decide_boolean_operand(
                        index_comparison(
                            CompareRelation::LessEqual,
                            access_end.operand_view(),
                            MachineOperandView::Old(&range_length),
                        )
                        .producer_view(),
                    ) == Some(true)
                {
                    return true;
                }
            }
        }

        if byte_width == 1 && element_width == 1 {
            let Some(index) = shared_pointer_byte_offset_from_base(pointer, base) else {
                return false;
            };
            return self.decide_boolean_operand(
                index_comparison(
                    CompareRelation::LessEqual,
                    MachineOperandView::Old(start),
                    index.operand_view(),
                )
                .producer_view(),
            ) == Some(true)
                && self.decide_boolean_operand(
                    index_comparison(
                        CompareRelation::LessThan,
                        index.operand_view(),
                        MachineOperandView::Old(end),
                    )
                    .producer_view(),
                ) == Some(true);
        }

        false
    }

    pub(in crate::kernel) fn ranges_proven_disjoint_from_pointer(
        &self,
        ranges: &[MemoryRange],
        pointer: &Address,
    ) -> bool {
        // A range the pointer is decided to lie in is never separate from
        // it; find one before any range's separation search runs, since
        // `all` would otherwise search the ranges ahead of it first.
        !self.pointer_overlaps_one_of_ranges(ranges, pointer)
            && ranges
                .iter()
                .all(|range| self.range_proven_disjoint_from_pointer(range, pointer))
    }

    /// Whether the pointer is decided to lie inside one of `ranges` by the
    /// cheap overlap rules of [`Self::pointer_overlaps_range_after_path_equality`].
    /// Linear in the ranges, with no separation search.
    fn pointer_overlaps_one_of_ranges(&self, ranges: &[MemoryRange], pointer: &Address) -> bool {
        ranges.iter().any(|range| {
            !range.base.blocks_proven_distinct(pointer)
                && self.pointer_overlaps_range_after_path_equality(pointer, range)
        })
    }

    #[cfg(test)]
    pub(in crate::kernel) fn ranges_directly_disjoint_from_pointer(
        &self,
        ranges: &[MemoryRange],
        pointer: &Address,
    ) -> bool {
        self.ranges_directly_disjoint_from_access(
            ranges,
            pointer,
            access_byte_width_for_separation(pointer),
        )
    }

    /// [`Self::ranges_directly_disjoint_from_pointer`] for a caller that knows
    /// how many bytes the access reads. Separation is a question about bytes,
    /// and the callers above hold only an address, so they recover the width
    /// from the record every typed C load writes.
    pub(in crate::kernel) fn ranges_directly_disjoint_from_access(
        &self,
        ranges: &[MemoryRange],
        pointer: &Address,
        byte_width: u32,
    ) -> bool {
        ranges.iter().all(|range| {
            if range.base.blocks_proven_distinct(pointer) {
                return true;
            }
            if range.has_wide_bounds() {
                return self.pointer_access_outside_wide_range(pointer, byte_width, range);
            }
            if pointer_in_memory_range_shallow_with_facts(pointer, range, self) {
                return false;
            }
            // The owners are in the range's and the pointer's blocks, the
            // keys a composition holding both is listed under
            // (`CompositionMemberIndex`).
            if self
                .composition_members
                .listed_under([], [&range.base().base, &pointer.base])
                .into_iter()
                .any(|resources| {
                    resources.proves_owned_range_separate_from_pointer_shallow(
                        range,
                        pointer,
                        self,
                        |pointer, available| {
                            (!available.has_wide_bounds()
                                && self.pointer_in_range_by_shallow_fact_graph_with_width(
                                    pointer,
                                    available.base(),
                                    available.start(),
                                    available.end(),
                                    available.element_width(),
                                ))
                                || self.pointer_directly_in_memory_range(pointer, available)
                        },
                    )
                })
            {
                return true;
            }
            let direct_index = self.direct_pointer_element_index_from_base_with_width(
                pointer,
                &range.base,
                range.element_width(),
            );
            if let Some(index) = direct_index.as_ref()
                && let (Some(index), Some(start), Some(end)) = (
                    signed_index_constant(index.operand_view()),
                    signed_bitvector_constant(range.start()),
                    signed_bitvector_constant(range.end()),
                )
                && let Some(outside) = Self::constant_access_outside_range(
                    index,
                    start,
                    end,
                    byte_width,
                    range.element_width(),
                )
            {
                return outside;
            }
            // `range` is narrow here. Each certificate shape has a shallow
            // side in its block or `pointer`'s, or a direct side in a block of
            // `pointer`'s class (`pointer_in_block`).
            let mut blocks = self.equality_graph.pointer_class_blocks(&pointer.base);
            blocks.push(range.base().base.clone());
            blocks.push(pointer.base.clone());
            let candidates = self.memory_separations_near(blocks.iter(), [range.base(), pointer]);
            if let Some(proposition) = candidates.into_iter().find(|proposition| match proposition
                .memory_separation()
            {
                Some((left_range, right_range)) => {
                    (memory_range_shallowly_contained_with_facts(range, left_range, self)
                        && (pointer_in_memory_range_shallow_with_facts(pointer, right_range, self)
                            || self.pointer_directly_in_memory_range(pointer, right_range))
                        || memory_range_shallowly_contained_with_facts(range, right_range, self)
                            && (pointer_in_memory_range_shallow_with_facts(
                                pointer, left_range, self,
                            ) || self.pointer_directly_in_memory_range(pointer, left_range))
                        || pointer_in_memory_range_shallow_with_facts(pointer, left_range, self)
                            && memory_range_contained_for_memory_resolution(
                                range,
                                right_range,
                                self,
                            )
                        || pointer_in_memory_range_shallow_with_facts(pointer, right_range, self)
                            && memory_range_contained_for_memory_resolution(
                                range, left_range, self,
                            )
                        || self.pointer_directly_in_memory_range(pointer, left_range)
                            && memory_range_contained_for_memory_resolution(
                                range,
                                right_range,
                                self,
                            )
                        || self.pointer_directly_in_memory_range(pointer, right_range)
                            && memory_range_contained_for_memory_resolution(
                                range, left_range, self,
                            ))
                        && !self.memory_ranges_overlap_after_base_equality(left_range, right_range)
                }
                _ => false,
            }) {
                record_implicit_consulted_premises(self, proposition);
                return true;
            }

            let Some(index) = direct_index else {
                return false;
            };
            bitvector_index_outside_range_shallow_view(
                index.operand_view(),
                range.start(),
                range.end(),
                range.element_width(),
                self,
            )
        })
    }

    /// Whether two pointer offsets name the same displacement, by equality of
    /// the offsets themselves or of two equally scaled indices.
    fn pointer_offsets_equal_from_facts(
        &self,
        left: &AddressOffset,
        right: &AddressOffset,
    ) -> bool {
        if left == right {
            return true;
        }
        match (left.view(), right.view()) {
            (
                OffsetView::Int32Scaled {
                    index: left,
                    byte_width: left_width,
                },
                OffsetView::Int32Scaled {
                    index: right,
                    byte_width: right_width,
                },
            ) => {
                left_width == right_width
                    && self
                        .equality_graph
                        .are_int32_equal(left.operand_view(), right.operand_view())
            }
            _ => false,
        }
    }

    fn direct_pointer_element_index_from_base_with_width(
        &self,
        pointer: &Address,
        base: &Address,
        element_width: u32,
    ) -> Option<SharedMachineIntegerTerm> {
        let pointer = &self.pointer_in_block(pointer, &base.base)?;
        if self.pointer_offsets_equal_from_facts(&pointer.offset, &base.offset) {
            return Some(
                MachineOperandView::Old(&OldMachineTerm::constant(0))
                    .retain(MachineIntegerType::Int32),
            );
        }
        if let OffsetView::Add(left, right) = pointer.offset.view() {
            if self.pointer_offsets_equal_from_facts(left, &base.offset) {
                return shared_element_index_from_offset(right, element_width);
            }
            if self.pointer_offsets_equal_from_facts(right, &base.offset) {
                return shared_element_index_from_offset(left, element_width);
            }
        }
        pointer.shared_element_index_from_base_with_width(base, element_width)
    }

    /// [`Self::direct_pointer_element_index_from_base_with_width`] for a caller
    /// that concludes *membership* rather than exclusion.
    ///
    /// The same shapes, refusing the ones where the index it would return is
    /// the pointer's element delta only modulo `2^32`. An exclusion survives
    /// that reduction and a membership does not; see
    /// [`crate::kernel::reasoning::ExactElementDelta`].
    fn direct_pointer_exact_element_delta_from_base_with_width(
        &self,
        pointer: &Address,
        base: &Address,
        element_width: u32,
    ) -> Option<ExactElementDelta> {
        let pointer = &self.pointer_in_block(pointer, &base.base)?;
        if self.pointer_offsets_equal_from_facts(&pointer.offset, &base.offset) {
            return Some(ExactElementDelta::zero());
        }
        if let OffsetView::Add(left, right) = pointer.offset.view() {
            if self.pointer_offsets_equal_from_facts(left, &base.offset) {
                return exact_element_delta_from_offset(right, element_width);
            }
            if self.pointer_offsets_equal_from_facts(right, &base.offset) {
                return exact_element_delta_from_offset(left, element_width);
            }
        }
        pointer.exact_element_delta_from_base(base, element_width, Some(self))
    }

    fn pointer_directly_in_memory_range(&self, pointer: &Address, range: &MemoryRange) -> bool {
        // A wide range has its one membership rule.
        if range.has_wide_bounds() {
            return self.pointer_access_in_wide_range(pointer, range.element_width(), range);
        }
        let Some(delta) = self.direct_pointer_exact_element_delta_from_base_with_width(
            pointer,
            &range.base,
            range.element_width(),
        ) else {
            return false;
        };
        // The rule below states the index as a term, so a delta that is one
        // term — a symbolic index, or a wholly constant one — gets all of it.
        // A symbolic index beside a nonzero constant can only be joined by a
        // modular add, so that shape takes the affine tail directly, which
        // keeps the constant in `i64`.
        let Some(index) = delta.as_index_term() else {
            return element_delta_in_range_by_affine_arithmetic(
                &delta,
                range.start(),
                range.end(),
                self,
            );
        };
        if let (Some(index), Some(start), Some(end)) = (
            super::exact_signed_constant_view(index.operand_view(), self),
            signed_bitvector_constant(range.start()),
            signed_bitvector_constant(range.end()),
        ) {
            return start <= index && index < end;
        }
        bitvector_index_in_range_shallow_views(
            index.operand_view(),
            range.start_operand(),
            range.end_operand(),
            self,
        )
    }

    /// The armed compositions with their composites definitionally expanded,
    /// for frame evidence only.
    ///
    /// Expansion is definitional and runs against no assumptions, so it
    /// cannot re-enter the prover that called it, and its result is a pure
    /// function of the composition and the armed definitions — memoized per
    /// thread. Composite bodies are evaluated over an empty state: the
    /// segments this answers for are the ones whose addresses do not depend
    /// on field values, and a body that needs a live state simply does
    /// not expand here.
    fn range_proven_disjoint_from_pointer(&self, range: &MemoryRange, pointer: &Address) -> bool {
        if range.base.blocks_proven_distinct(pointer) {
            return true;
        }
        if range.has_wide_bounds() {
            return self.pointer_access_outside_wide_range(
                pointer,
                access_byte_width_for_separation(pointer),
                range,
            );
        }
        if self.pointer_overlaps_range_after_path_equality(pointer, range) {
            return false;
        }
        if self
            .borrow_partition_separated_members(
                range.base(),
                pointer,
                |available| memory_range_shallowly_contained_with_facts(range, available, self),
                |available| self.pointer_directly_in_memory_range(pointer, available),
            )
            .is_some()
        {
            return true;
        }
        let owned_member_holds_pointer = |resources: &ResourceContext| {
            resources.proves_owned_range_separate_from_pointer_shallow(
                range,
                pointer,
                self,
                |pointer, available| {
                    (!available.has_wide_bounds()
                        && self.pointer_in_range_by_shallow_fact_graph_with_width(
                            pointer,
                            available.base(),
                            available.start(),
                            available.end(),
                            available.element_width(),
                        ))
                        || self.pointer_directly_in_memory_range(pointer, available)
                },
            )
        };
        if self
            .composition_members
            .listed_under([], [&range.base().base, &pointer.base])
            .into_iter()
            .any(owned_member_holds_pointer)
        {
            return true;
        }
        // `range` is narrow here, and both certificate shapes contain it
        // shallowly in one side, so that side is in its block.
        let candidates =
            self.memory_separations_near([&range.base().base], [range.base(), pointer]);
        if let Some(proposition) =
            candidates
                .into_iter()
                .find(|proposition| match proposition.memory_separation() {
                    Some((left_range, right_range)) => {
                        (memory_range_shallowly_contained_with_facts(range, left_range, self)
                            && pointer_in_memory_range_shallow_with_facts(
                                pointer,
                                right_range,
                                self,
                            )
                            || memory_range_shallowly_contained_with_facts(
                                range,
                                right_range,
                                self,
                            ) && pointer_in_memory_range_shallow_with_facts(
                                pointer, left_range, self,
                            ))
                            && !self
                                .memory_ranges_overlap_after_base_equality(left_range, right_range)
                    }
                    _ => false,
                })
        {
            record_implicit_consulted_premises(self, proposition);
            return true;
        }
        if let Some(index) = self.direct_pointer_element_index_from_base_with_width(
            pointer,
            &range.base,
            range.element_width(),
        ) {
            // Literal constants first; otherwise resolve each bound through
            // equality facts with per-load state bridging, so a range
            // like data[split..split+1] with split provably 1 proves
            // disjoint from data[0].
            let resolve = |term: MachineOperandView<'_>| {
                signed_index_constant(term)
                    .or_else(|| self.known_signed_constant_after_normalization_view(term))
            };
            let byte_width = access_byte_width_for_separation(pointer);
            if let (Some(index), Some(start), Some(end)) = (
                resolve(index.operand_view()),
                resolve(range.start_operand()),
                resolve(range.end_operand()),
            ) && Self::constant_access_outside_range(
                index,
                start,
                end,
                byte_width,
                range.element_width(),
            ) == Some(true)
            {
                return true;
            }
            // `index < start` says the access *starts* below the range, which
            // places the whole of it below only while the access is one
            // element wide. A wider one is declined here rather than restated
            // as `index + length <= start`: that sum is a modular add, and
            // `ad1a0050`/`b92ab3c0` are what reading a wrapped sum as an order
            // costs. The range's upper side needs no length, because an access
            // at or above `end` extends away from the range.
            let single_element = crate::kernel::memory_history::access_element_span(
                byte_width,
                range.element_width(),
            ) == Some(1);
            if single_element
                && self.decide_boolean_operand(
                    index_comparison(
                        CompareRelation::LessThan,
                        index.operand_view(),
                        range.start_operand(),
                    )
                    .producer_view(),
                ) == Some(true)
                || self.decide_boolean_operand(
                    index_comparison(
                        CompareRelation::LessEqual,
                        range.end_operand(),
                        index.operand_view(),
                    )
                    .producer_view(),
                ) == Some(true)
            {
                return true;
            }
        }
        let pointer_range = MemoryRange::new(
            pointer.clone(),
            OldMachineTerm::constant(0),
            OldMachineTerm::constant(1),
        );
        if self.memory_ranges_proven_disjoint_by_explicit_separation_for_memory_resolution(
            range,
            &pointer_range,
        ) {
            return true;
        }
        // Direct address arithmetic on the range's base offset, last: it
        // decides only what the layers above could not name, and each
        // attempt costs two decisions.
        if let OffsetView::Add(left, right) = range.base.offset.view() {
            let forward_offset = if self.decide_boolean_operand(
                StoredConditionTerm::address_offset_equal(&pointer.offset, left).producer_view(),
            ) == Some(true)
            {
                shared_element_index_from_offset(right, range.element_width())
            } else if self.decide_boolean_operand(
                StoredConditionTerm::address_offset_equal(&pointer.offset, right).producer_view(),
            ) == Some(true)
            {
                shared_element_index_from_offset(left, range.element_width())
            } else {
                None
            };
            if let Some(forward_offset) = forward_offset {
                let range_start = index_binary(
                    MachineBinaryOp::Add,
                    forward_offset.operand_view(),
                    range.start_operand(),
                );
                if self.decide_boolean_operand(
                    index_comparison(
                        CompareRelation::LessThan,
                        MachineOperandView::Old(&OldMachineTerm::constant(0)),
                        range_start.operand_view(),
                    )
                    .producer_view(),
                ) == Some(true)
                {
                    return true;
                }
            }
        }
        false
    }

    pub(in crate::kernel) fn range_covered_by_fact_range(
        &self,
        range: &MemoryRange,
        base: &Address,
        start: &OldMachineTerm,
        end: &OldMachineTerm,
    ) -> bool {
        if range.has_wide_bounds() {
            let available = MemoryRange::new_with_element_width(
                base.clone(),
                start.clone(),
                end.clone(),
                range.element_width(),
            );
            return crate::kernel::primitives::wide_memory_range_covers(&available, range, self);
        }
        if &range.base == base {
            let same_base_timing = crate::instrumentation::OperationTiming::new(
                "kernel",
                "fact range coverage",
                "fact range coverage: exact base",
            );
            let base_delta = MachineOperandView::Old(&relative_range_offset(range.start(), start))
                .retain(MachineIntegerType::Int32);
            let range_length = OldMachineTerm::subtract(range.end().clone(), range.start().clone());
            let fact_length = OldMachineTerm::subtract(end.clone(), start.clone());
            let end_is_covered = if range_length == OldMachineTerm::constant(1) {
                self.decide_boolean_operand(
                    index_comparison(
                        CompareRelation::LessThan,
                        base_delta.operand_view(),
                        MachineOperandView::Old(&fact_length),
                    )
                    .producer_view(),
                ) == Some(true)
            } else {
                let range_end = index_binary(
                    MachineBinaryOp::Add,
                    base_delta.operand_view(),
                    MachineOperandView::Old(&range_length),
                );
                self.decide_boolean_operand(
                    index_comparison(
                        CompareRelation::LessEqual,
                        range_end.operand_view(),
                        MachineOperandView::Old(&fact_length),
                    )
                    .producer_view(),
                ) == Some(true)
            };
            if self.decide_boolean_operand(
                index_comparison(
                    CompareRelation::LessEqual,
                    MachineOperandView::Old(&OldMachineTerm::constant(0)),
                    base_delta.operand_view(),
                )
                .producer_view(),
            ) == Some(true)
                && end_is_covered
            {
                return true;
            }
            drop(same_base_timing);
        }

        let fact_base = base.offset_by_elements(start.clone(), range.element_width());
        let range_base = range
            .base
            .offset_by_elements(range.start().clone(), range.element_width());
        let shifted_base_delta = crate::instrumentation::measure_operation(
            "kernel",
            "fact range coverage",
            "fact range coverage: shifted base relation",
            || {
                self.pointer_element_index_from_base_with_width(
                    &range_base,
                    &fact_base,
                    range.element_width(),
                )
            },
        );
        if let Some(base_delta) = shifted_base_delta {
            let range_length = OldMachineTerm::subtract(range.end().clone(), range.start().clone());
            let fact_length = OldMachineTerm::subtract(end.clone(), start.clone());
            let range_end = index_binary(
                MachineBinaryOp::Add,
                base_delta.operand_view(),
                MachineOperandView::Old(&range_length),
            );
            if crate::instrumentation::measure_operation(
                "kernel",
                "fact range coverage",
                "fact range coverage: shifted bounds",
                || {
                    self.decide_boolean_operand(
                        index_comparison(
                            CompareRelation::LessEqual,
                            MachineOperandView::Old(&OldMachineTerm::constant(0)),
                            base_delta.operand_view(),
                        )
                        .producer_view(),
                    ) == Some(true)
                        && self.decide_boolean_operand(
                            index_comparison(
                                CompareRelation::LessEqual,
                                range_end.operand_view(),
                                MachineOperandView::Old(&fact_length),
                            )
                            .producer_view(),
                        ) == Some(true)
                },
            ) {
                return true;
            }
        }

        let base_delta = crate::instrumentation::measure_operation(
            "kernel",
            "fact range coverage",
            "fact range coverage: direct base relation",
            || {
                self.pointer_element_index_from_base_with_width(
                    &range.base,
                    base,
                    range.element_width(),
                )
            },
        );
        let Some(base_delta) = base_delta else {
            return false;
        };
        let range_start = index_binary(
            MachineBinaryOp::Add,
            base_delta.operand_view(),
            range.start_operand(),
        );
        let range_end = index_binary(
            MachineBinaryOp::Add,
            base_delta.operand_view(),
            range.end_operand(),
        );

        crate::instrumentation::measure_operation(
            "kernel",
            "fact range coverage",
            "fact range coverage: direct bounds",
            || {
                self.decide_boolean_operand(
                    index_comparison(
                        CompareRelation::LessEqual,
                        MachineOperandView::Old(start),
                        range_start.operand_view(),
                    )
                    .producer_view(),
                ) == Some(true)
                    && self.decide_boolean_operand(
                        index_comparison(
                            CompareRelation::LessEqual,
                            range_end.operand_view(),
                            MachineOperandView::Old(end),
                        )
                        .producer_view(),
                    ) == Some(true)
            },
        )
    }
}

/// Current store owners' containing members, or the write keys needed to
/// select historical compositions once the read is known; see
/// [`PureFactContext::owned_store_footprint`].
pub(in crate::kernel) use crate::kernel::AccessExtent;

/// The extent an access of `value`, stored or read whole, reaches.
pub(in crate::kernel) fn access_extent_of_value(
    value: &crate::kernel::ProgramValue,
) -> AccessExtent {
    access_extent_of_type(value.program_type(), value.byte_width())
}

pub(in crate::kernel) fn access_extent_of_type(
    ty: crate::kernel::ProgramType,
    bytes: u32,
) -> AccessExtent {
    match ty {
        crate::kernel::ProgramType::Parameter(parameter) if parameter.has_abstract_size() => {
            AccessExtent::Object(parameter)
        }
        _ => AccessExtent::Bytes(crate::kernel::reasoning::nonzero_cell_access_width(bytes)),
    }
}

pub(in crate::kernel) enum OwnedStoreFootprint<'a> {
    Members(OwnedStoreMembers<'a>),
    Indexed {
        spellings: Vec<(Address, Address)>,
        bytes: AccessExtent,
        // Keys are storage identities; the borrowed context keeps all their
        // compositions alive, even cached misses with no member reference.
        members: std::cell::RefCell<BTreeMap<usize, OwnedStoreMembers<'a>>>,
    },
}

type OwnedStoreMembers<'a> = Vec<(&'a ResourceContext, u64, &'a MemoryRange)>;

pub(in crate::kernel) fn parameter_partition_variable(base: &Address) -> Option<Variable> {
    if base.base != crate::kernel::AddressBase::ExternalArgument {
        return None;
    }
    let variable = match base.offset.view() {
        OffsetView::Variable(variable) => variable,
        OffsetView::Int32Scaled { index, byte_width } if byte_width > 0 => {
            *index.operand_view().variable()?
        }
        _ => return None,
    };
    crate::kernel::registered_load_for_variable(&variable)
        .is_none()
        .then_some(variable)
}

pub(in crate::kernel) fn parameter_alias_bucket(pointer: &Address) -> Address {
    let mut stem = &pointer.offset;
    if pointer.base != crate::kernel::AddressBase::ExternalArgument {
        return pointer.with_offset(AddressOffset::constant(0));
    }
    while let OffsetView::Add(left, right) = stem.view() {
        if right.as_const().is_none() {
            break;
        }
        stem = left;
    }
    pointer.with_offset(stem.clone())
}

pub(in crate::kernel) fn parameter_partition_root(pointer: &Address) -> Option<Address> {
    let mut stem = &pointer.offset;
    while let OffsetView::Add(left, right) = stem.view() {
        right.as_const()?;
        stem = left;
    }
    let base = pointer.with_offset(stem.clone());
    parameter_partition_variable(&base)?;
    Some(base)
}

/// The element index of `pointer` from `base` when `pointer` is `base`
/// itself or `base` plus one displacement: the syntactic branches of the
/// proof-aware index, with no offset comparison that could fail slowly.
fn structural_element_index(
    pointer: &Address,
    base: &Address,
    element_width: u32,
    assumptions: &PureFactContext,
) -> Option<SharedMachineIntegerTerm> {
    crate::instrumentation::record_deterministic_work(1);
    if pointer.base != base.base {
        return None;
    }
    if pointer.offset == base.offset {
        return Some(
            MachineOperandView::Old(&OldMachineTerm::constant(0)).retain(MachineIntegerType::Int32),
        );
    }
    // From a base at offset zero, such as a loaded pointer's own read or a
    // symbolic pointer, the whole offset is the displacement.
    if matches!(base.offset.view(), OffsetView::Constant(0)) {
        return shared_element_index_from_offset_with_facts(
            &pointer.offset,
            element_width,
            assumptions,
        );
    }
    let OffsetView::Add(left, right) = pointer.offset.view() else {
        return None;
    };
    if left != &base.offset {
        return None;
    }
    shared_element_index_from_offset_with_facts(right, element_width, assumptions)
}

/// The owned instances of `resources` whose C pointer arguments name one of
/// the additive base spellings of `pointer` (see [`additive_base_spellings`]),
/// each once, keyed by entry: the instances whose body a cell at `pointer`
/// could be owned by one layer down, found through the argument index. Cost
/// is the access's spellings and the instances they name, never the
/// context's other instances.
pub(in crate::kernel) fn owned_instances_naming_access_base<'a>(
    resources: &'a ResourceContext,
    pointer: &Address,
    found: &mut BTreeMap<u64, &'a ResourceFact>,
) {
    for base in additive_base_spellings(pointer) {
        for (entry, fact) in resources.owned_instances_with_pointer_argument(&base) {
            found.entry(entry).or_insert(fact);
        }
    }
}

/// The bases an owned range could be stated over for an access at `pointer`:
/// the pointer itself and each left operand down its offset's additive spine.
///
/// Pointer arithmetic and member access both build `Add(base, displacement)`
/// (`AddressOffset::add`), so `p->f` is `Add(p, f)`, `p[i]` is
/// `Add(p, i·w)`, and `p->a[i]` is `Add(Add(p, a), i·w)`: the spine walks back
/// through every one of them. A range stated over a base spelled some other
/// way is simply not found here; the caller then asks its full ladder, so a
/// miss costs time and never a decision. Linear in the offset's size.
pub(in crate::kernel) fn additive_base_spellings(pointer: &Address) -> Vec<Address> {
    let mut spellings = vec![pointer.clone()];
    let mut offset = &pointer.offset;
    while let OffsetView::Add(left, _) = offset.view() {
        crate::instrumentation::record_deterministic_work(1);
        spellings.push(pointer.with_offset(left.clone()));
        offset = left;
    }
    // Outside the shared parameter block, a pointer's block at offset zero is
    // the base an access through it extends: a loaded pointer's own read, a
    // symbolic pointer such as a matched arm's binding, an allocation.
    if pointer.base != AddressBase::ExternalArgument
        && !matches!(offset.view(), OffsetView::Constant(0))
    {
        spellings.push(pointer.with_offset(AddressOffset::constant(0)));
    }
    spellings
}

#[cfg(test)]
mod seeded_interval_adjacency_tests {
    use super::*;
    use crate::kernel::primitives::{CellRun, IndexIntervals};

    #[test]
    fn materialized_run_adjacency_rejects_signed_residue_as_unsigned_distance() {
        let _session = crate::kernel::VerificationSession::enter();
        let base = Address::new("wide-run-adjacency".into(), AddressOffset::constant(0));
        let source = crate::kernel::intern_memory(SymbolicMemory::new());
        let run = CellRun::new(
            base.clone(),
            1,
            ProgramType::UInt8,
            0x8000_0000,
            source,
            IndexIntervals::default(),
        );
        let mut memory = SymbolicMemory::new();
        std::sync::Arc::make_mut(&mut memory.cells).add_run(run);
        let wrong = base.with_offset(AddressOffset::constant(-0x8000_0000));
        let memory = memory.store(wrong, crate::kernel::uint8(7));
        let context = PureFactContext::new();
        assert!(
            context
                .adjacent_loadable_region_facts(
                    &memory,
                    &Default::default(),
                    &base,
                    &OldMachineTerm::constant(0x8000_0001)
                )
                .is_none()
        );
        let memory = memory.store(base.offset_by_bytes(0x8000_0000), crate::kernel::uint8(9));
        assert!(
            context
                .adjacent_loadable_region_facts(
                    &memory,
                    &Default::default(),
                    &base,
                    &OldMachineTerm::constant(0x8000_0001)
                )
                .is_some()
        );
    }

    #[cfg(test)]
    mod scaling_tests {
        include!(
            "../../scaling_tests/kernel/assumptions/memory_reasoning/seeded_interval_adjacency_tests.rs"
        );
        include!(
            "../../scaling_tests/kernel/assumptions/memory_reasoning/explicit_separation_lookup_tests.rs"
        );
    }
}

#[cfg(test)]
mod nonnegative_successor_tests {
    use super::*;

    /// The successor rule's `term < _` fact is read from the order facts
    /// filed under `term`'s canonical form (`OrderFactsByLower`); it once
    /// scanned every condition fact, so a miss grew with unrelated facts.
    #[test]
    fn successor_rule_ignores_unrelated_condition_facts() {
        let term = OldMachineTerm::var(Variable(96_000));
        let goal = StoredConditionTerm::signed_less_equal(
            OldMachineTerm::constant(0),
            OldMachineTerm::add(term.clone(), OldMachineTerm::constant(1)),
        );
        let work = [16_u64, 64, 256]
            .into_iter()
            .map(|unrelated| {
                let mut context = PureFactContext::new().assume_condition_field(
                    StoredConditionTerm::signed_less_equal(
                        OldMachineTerm::constant(0),
                        term.clone(),
                    ),
                    true,
                );
                for index in 0..unrelated {
                    context = context.assume_condition_field(
                        StoredConditionTerm::signed_less_than(
                            OldMachineTerm::var(Variable(96_100 + index)),
                            OldMachineTerm::var(Variable(96_600 + index)),
                        ),
                        true,
                    );
                }
                let (proved, work) = crate::instrumentation::measure_deterministic_work(|| {
                    context.nonnegative_successor_by_exact_facts(goal.producer_view())
                });
                assert!(!proved, "no fact bounds the term above");
                work
            })
            .collect::<Vec<_>>();
        assert!(
            work.windows(2).all(|pair| pair[0] == pair[1]),
            "unrelated facts changed the successor rule's work: {work:?}"
        );
    }
}

#[cfg(test)]
mod shallow_composition_separation_tests {
    use super::*;

    fn owner_of(pointers: &[Address]) -> Proposition {
        Proposition::ResourceComposition(ResourceContext::new().unchecked_with_facts(
            pointers.iter().map(|pointer| {
                ResourceFact::own_memory(MemoryRange::new_with_element_width(
                    pointer.clone(),
                    0u32.into(),
                    1u32.into(),
                    4,
                ))
            }),
        ))
    }

    fn at(block: &str) -> Address {
        Address::new(block.into(), AddressOffset::constant(0))
    }

    /// Two pointers owned as distinct members of one composition are
    /// disjoint. The shallow check reads the compositions listed under the
    /// two pointers' blocks (`CompositionMemberIndex`); it once asked every
    /// composition the path had stated.
    #[test]
    fn shallow_owned_separation_ignores_unrelated_compositions() {
        let mut samples = Vec::new();
        for size in [8u64, 32, 128] {
            let _session = crate::kernel::VerificationSession::enter();
            let (left, right) = (at("shallow-left"), at("shallow-right"));
            // The first composition is the index's unlisted root; keep the
            // pair out of it.
            let facts = (0..size)
                .fold(PureFactContext::new(), |facts, index| {
                    facts.assume_proposition(owner_of(&[at(&format!("shallow-other-{index}"))]))
                })
                .assume_proposition(owner_of(&[left.clone(), right.clone()]));
            let (separate, work) = crate::instrumentation::measure_deterministic_work(|| {
                facts.pointers_proven_disjoint_by_shallow_explicit_range(&left, &right)
            });
            assert!(separate);
            samples.push((size, work));
        }
        let (_, smallest) = samples[0];
        assert!(
            samples.iter().all(|(_, work)| *work <= smallest + 4),
            "shallow owned separation grew with unrelated compositions: {samples:?}"
        );
    }
    /// A pointer's own block, which may alias any other pointer's.
    fn symbolic(variable: u64) -> Address {
        Address::new(
            AddressBase::Symbolic(crate::kernel::Variable(variable)),
            AddressOffset::constant(0),
        )
    }

    fn cells(variable: u64) -> MemoryRange {
        MemoryRange::new_with_element_width(symbolic(variable), 0u32.into(), 1u32.into(), 4)
    }

    fn separate(left: u64, right: u64) -> Proposition {
        Proposition::ResourceSeparate {
            left: Box::new(Resource::Memory(cells(left))),
            right: Box::new(Resource::Memory(cells(right))),
        }
    }

    /// A range is separate from another when a composition's owned members
    /// in its block cover it apart from the other's owner. The cover reads
    /// the compositions listed under the two ranges' blocks
    /// (`CompositionMemberIndex`); it once asked every stated composition.
    #[test]
    fn composition_cover_ignores_unrelated_compositions() {
        let mut samples = Vec::new();
        for size in [8u64, 32, 128] {
            let _session = crate::kernel::VerificationSession::enter();
            // The first composition is the index's unlisted root.
            let facts = (0..size).fold(PureFactContext::new(), |facts, index| {
                facts.assume_proposition(owner_of(&[at(&format!("cover-other-{index}"))]))
            });
            let (left, right) = (cells(9_200), cells(9_201));
            let (separate, work) = crate::instrumentation::measure_deterministic_work(|| {
                facts.proves_resource_separate(
                    &Resource::Memory(left.clone()),
                    &Resource::Memory(right.clone()),
                )
            });
            assert!(!separate);
            samples.push((size, work));
        }
        assert!(
            samples.windows(2).all(|pair| pair[0].1 == pair[1].1),
            "the composition cover grew with unrelated compositions: {samples:?}"
        );
    }

    /// The cover also finds an owner of the other range that contains it
    /// only through a containment fact with a non-memory parent, as
    /// composite expansion states for every opened composite. It walks the
    /// containment facts upward from the other range's block
    /// (`memory_containers`); while any such fact was stated it once asked
    /// every stated composition.
    #[test]
    fn composition_cover_with_a_token_container_ignores_unrelated_compositions() {
        let holder = token("cover-holder");
        let contains = Proposition::ResourceContains {
            parent: Box::new(holder.clone()),
            child: Box::new(Resource::Memory(cells(9_211))),
        };
        let mut samples = Vec::new();
        for size in [8u64, 32, 128] {
            let _session = crate::kernel::VerificationSession::enter();
            let facts = (0..size).fold(
                PureFactContext::new().assume_proposition(contains.clone()),
                |facts, index| {
                    facts.assume_proposition(owner_of(&[at(&format!("cover-token-other-{index}"))]))
                },
            );
            let (left, right) = (
                Resource::Memory(cells(9_210)),
                Resource::Memory(cells(9_211)),
            );
            let (separate, work) = crate::instrumentation::measure_deterministic_work(|| {
                facts.proves_resource_separate(&left, &right)
            });
            assert!(!separate);
            let held = facts.assume_proposition(Proposition::ResourceComposition(
                ResourceContext::new().unchecked_with_facts([
                    ResourceFact::own_memory(cells(9_210)),
                    ResourceFact::own(holder.clone()),
                ]),
            ));
            assert!(held.proves_resource_separate(&left, &right));
            samples.push((size, work));
        }
        assert!(
            samples.windows(2).all(|pair| pair[0].1 == pair[1].1),
            "the composition cover grew with unrelated compositions: {samples:?}"
        );
    }

    /// Two ranges are separate as distinct owned members of one composition,
    /// found through their bases' related roots. The check reads the
    /// compositions listed under those roots' blocks; it once asked every
    /// stated composition.
    #[test]
    fn owned_range_separation_ignores_unrelated_compositions() {
        let mut samples = Vec::new();
        for size in [8u64, 32, 128] {
            let _session = crate::kernel::VerificationSession::enter();
            let facts = (0..size).fold(PureFactContext::new(), |facts, index| {
                facts.assume_proposition(owner_of(&[at(&format!("owned-other-{index}"))]))
            });
            let (left, right) = (cells(9_300), cells(9_301));
            let (separate, work) = crate::instrumentation::measure_deterministic_work(|| {
                facts.composition_separates_owned_ranges(&left, &right)
            });
            assert!(!separate);
            let held = facts.assume_proposition(owner_of(&[symbolic(9_300), symbolic(9_301)]));
            assert!(held.composition_separates_owned_ranges(&left, &right));
            samples.push((size, work));
        }
        assert!(
            samples.windows(2).all(|pair| pair[0].1 == pair[1].1),
            "owned range separation grew with unrelated compositions: {samples:?}"
        );
    }

    fn token(name: &str) -> Resource {
        Resource::Token {
            name: name.into(),
            arguments: Vec::new().into(),
        }
    }

    fn separate_resources(left: Resource, right: Resource) -> Proposition {
        Proposition::ResourceSeparate {
            left: Box::new(left),
            right: Box::new(right),
        }
    }

    /// A non-memory resource is separate from another when a stated
    /// separation's sides contain the two. The check reads the separations
    /// filed under the resource's containers, walked upward through the
    /// containment facts (`separations_with_side_containing`); it once
    /// scanned every stated separation.
    #[test]
    fn token_separation_ignores_unrelated_separations() {
        let mut samples = Vec::new();
        for size in [8u64, 32, 128] {
            let _session = crate::kernel::VerificationSession::enter();
            let facts = (0..size).fold(PureFactContext::new(), |facts, index| {
                facts.assume_proposition(separate_resources(
                    token(&format!("apart-left-{index}")),
                    token(&format!("apart-right-{index}")),
                ))
            });
            let (left, right) = (token("apart-query-left"), token("apart-query-right"));
            let (separate, work) = crate::instrumentation::measure_deterministic_work(|| {
                facts.proves_resource_separate(&left, &right)
            });
            assert!(!separate);
            // A container of the left token, separate from the right one.
            let held = facts
                .assume_proposition(Proposition::ResourceContains {
                    parent: Box::new(token("apart-container")),
                    child: Box::new(left.clone()),
                })
                .assume_proposition(separate_resources(token("apart-container"), right.clone()));
            assert!(held.proves_resource_separate(&left, &right));
            samples.push((size, work));
        }
        assert!(
            samples.windows(2).all(|pair| pair[0].1 == pair[1].1),
            "token separation grew with unrelated separations: {samples:?}"
        );
    }

    /// Two tokens are separate as distinct owned members of one composition.
    /// The check reads the compositions listed under the tokens' member keys
    /// (`OwnedMemberKey`); it once asked every stated composition.
    #[test]
    fn token_ownership_ignores_unrelated_compositions() {
        let owning =
            |tokens: &[Resource]| {
                Proposition::ResourceComposition(ResourceContext::new().unchecked_with_facts(
                    tokens.iter().map(|token| ResourceFact::own(token.clone())),
                ))
            };
        let mut samples = Vec::new();
        for size in [8u64, 32, 128] {
            let _session = crate::kernel::VerificationSession::enter();
            let facts = (0..size).fold(PureFactContext::new(), |facts, index| {
                facts.assume_proposition(owning(&[token(&format!("owned-token-{index}"))]))
            });
            let (left, right) = (token("owned-query-left"), token("owned-query-right"));
            let (separate, work) = crate::instrumentation::measure_deterministic_work(|| {
                facts.proves_resource_separate(&left, &right)
            });
            assert!(!separate);
            let held = facts.assume_proposition(owning(&[left.clone(), right.clone()]));
            assert!(held.proves_resource_separate(&left, &right));
            samples.push((size, work));
        }
        assert!(
            samples.windows(2).all(|pair| pair[0].1 == pair[1].1),
            "token ownership grew with unrelated compositions: {samples:?}"
        );
    }

    /// Two `boxed(p)` composites at distinct pointers are separate as
    /// distinct owned members of one composition. The check reads the
    /// compositions listed under the two pointers' roots, not every
    /// composition owning a `boxed` (`OwnedMemberKey::ShapeRoot`): all of
    /// those share the composite's name and arity.
    #[test]
    fn composite_ownership_ignores_compositions_of_other_roots() {
        let boxed = |variable: u64| Resource::Composite {
            name: "boxed".into(),
            arguments: vec![crate::kernel::AlgebraicValue::Program(
                crate::kernel::ProgramValue::Pointer(crate::kernel::Pointer::new(
                    symbolic(variable),
                    crate::kernel::ProgramType::Int32Pointer,
                )),
            )]
            .into(),
        };
        let owning = |members: &[Resource]| {
            Proposition::ResourceComposition(
                ResourceContext::new().unchecked_with_facts(
                    members
                        .iter()
                        .map(|member| ResourceFact::own(member.clone())),
                ),
            )
        };
        let mut samples = Vec::new();
        for size in [8u64, 32, 128] {
            let _session = crate::kernel::VerificationSession::enter();
            let facts = (0..size).fold(PureFactContext::new(), |facts, index| {
                facts.assume_proposition(owning(&[boxed(9_400 + index)]))
            });
            let (left, right) = (boxed(9_300), boxed(9_301));
            let (separate, work) = crate::instrumentation::measure_deterministic_work(|| {
                facts.proves_resource_separate(&left, &right)
            });
            assert!(!separate);
            let held = facts.assume_proposition(owning(&[left.clone(), right.clone()]));
            assert!(held.proves_resource_separate(&left, &right));
            samples.push((size, work));
        }
        assert!(
            samples.windows(2).all(|pair| pair[0].1 == pair[1].1),
            "composite ownership grew with compositions of other roots: {samples:?}"
        );
    }

    /// A range and a pointer are disjoint by a stated separation whose sides
    /// hold them. The shallow checks read the separations filed under the
    /// range's block and the pointer's class (`memory_separations_near`);
    /// they once scanned every stated separation. Only the access check's
    /// miss is measured: `range_proven_disjoint_from_pointer` goes on to
    /// the memory-resolution range separation, which still scans.
    #[test]
    fn pointer_separation_ignores_unrelated_separations() {
        let mut samples = Vec::new();
        for size in [8u64, 32, 128] {
            let _session = crate::kernel::VerificationSession::enter();
            let facts = (0..size).fold(PureFactContext::new(), |facts, index| {
                facts.assume_proposition(separate(9_100 + 2 * index, 9_101 + 2 * index))
            });
            let (range, pointer) = (cells(9_000), symbolic(9_001));
            let (missed, work) = crate::instrumentation::measure_deterministic_work(|| {
                facts.ranges_directly_disjoint_from_access(
                    std::slice::from_ref(&range),
                    &pointer,
                    4,
                )
            });
            assert!(!missed);
            let held = facts.assume_proposition(separate(9_000, 9_001));
            assert!(held.range_proven_disjoint_from_pointer(&range, &pointer));
            assert!(held.ranges_directly_disjoint_from_access(
                std::slice::from_ref(&range),
                &pointer,
                4,
            ));
            samples.push((size, work));
        }
        assert!(
            samples.windows(2).all(|pair| pair[0].1 == pair[1].1),
            "pointer separation grew with unrelated separations: {samples:?}"
        );
    }
}

#[cfg(test)]
mod wide_separation_index_tests {
    use super::*;

    #[test]
    fn wide_separation_context_preserves_authority() {
        let _session = crate::kernel::VerificationSession::enter();
        let pointer = |id: u64| Address::symbolic(Variable(9_993_000 + id));
        let wide = |base| {
            MemoryRange::new_wide(
                base,
                OldMachineTerm::uint64_constant(0),
                OldMachineTerm::uint64_constant(8),
                4,
            )
        };
        let left = wide(pointer(0));
        let right = wide(pointer(1));
        let fact = Proposition::ResourceSeparate {
            left: Box::new(Resource::Memory(left.clone())),
            right: Box::new(Resource::Memory(right.clone())),
        };
        let parent = PureFactContext::new().assume_proposition(fact);
        let separate = |context: &PureFactContext| {
            context.memory_ranges_proven_disjoint_by_explicit_separation_for_memory_resolution(
                &left, &right,
            )
        };
        assert!(separate(&parent));
        assert!(!separate(&PureFactContext::new()));
    }
}

#[cfg(test)]
mod written_store_base_scaling_tests {
    use super::*;
    include!("../../scaling_tests/kernel/assumptions/memory_reasoning/written_store_bases.rs");
}

impl PureFactContext {
    fn byte_operands_equal(
        &self,
        left: MachineOperandView<'_>,
        right: MachineOperandView<'_>,
    ) -> bool {
        let left = self.simplify_machine_operand_under_assumptions(left, MachineIntegerType::Int32);
        let right =
            self.simplify_machine_operand_under_assumptions(right, MachineIntegerType::Int32);
        self.decide_boolean_operand(
            index_comparison(
                CompareRelation::Equal,
                left.operand_view(),
                right.operand_view(),
            )
            .producer_view(),
        ) == Some(true)
            || crate::kernel::reasoning::int32_operand_values_equal_for_memory_resolution(
                left.operand_view(),
                right.operand_view(),
                self,
            )
    }
}

#[cfg(test)]
mod shared_range_index_tests {
    use super::*;
    use crate::kernel::{KernelTerm, KernelTermExport, KernelType, VerificationSession};

    fn retained_index() -> SharedMachineIntegerTerm {
        let x = KernelTerm::variable(
            KernelType::Program(MachineIntegerType::Int32.program_type()),
            Variable(1018301),
        );
        let one =
            MachineOperandView::Old(&OldMachineTerm::constant(1)).retain(MachineIntegerType::Int32);
        MachineOperandView::Shared(&KernelTerm::machine_binary_shared(
            MachineIntegerType::Int32,
            MachineBinaryOp::Add,
            [
                x,
                KernelTerm::retained_machine_operand(MachineIntegerType::Int32, one.operand_view()),
            ],
        ))
        .retain(MachineIntegerType::Int32)
    }

    #[test]
    fn shared_wide_coordinates_require_full_width_bounds() {
        let _session = VerificationSession::enter();
        let wide = OldMachineTerm::var(Variable(1018320));
        let narrow = OldMachineTerm::add(
            OldMachineTerm::uint32_from_64(wide.clone()),
            OldMachineTerm::constant(1),
        );
        let root =
            crate::kernel::KernelTermImport::default().machine(MachineIntegerType::Int32, &narrow);
        let empty = PureFactContext::new();
        let bounded = empty.clone().assume_condition_field(
            StoredConditionTerm::uint64_less_equal(
                wide.clone(),
                OldMachineTerm::uint64_constant(i32::MAX as u64 - 1),
            ),
            true,
        );
        let truncated = empty.clone().assume_condition_field(
            StoredConditionTerm::unsigned_less_equal(
                OldMachineTerm::uint32_from_64(wide.clone()),
                OldMachineTerm::constant(i32::MAX as u32 - 1),
            ),
            true,
        );
        let exports = KernelTermExport::machine_export_count();
        assert!(
            crate::kernel::primitives::checked_shared_native_range_endpoint(
                MachineOperandView::Shared(&root),
                &empty
            )
            .is_none()
        );
        assert!(
            crate::kernel::primitives::checked_shared_native_range_endpoint(
                MachineOperandView::Shared(&root),
                &truncated
            )
            .is_none()
        );
        let result = crate::kernel::primitives::checked_shared_native_range_endpoint(
            MachineOperandView::Shared(&root),
            &bounded,
        )
        .unwrap();
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert_eq!(
            result.structural_value(),
            &OldMachineTerm::uint64_add(wide, OldMachineTerm::uint64_constant(1))
        );
    }

    #[test]
    fn entry_loadability_read_range_keeps_the_selected_byte_count() {
        use crate::kernel::{KernelMemoryRead, KernelTermExport, VerificationSession};

        let _session = VerificationSession::enter();
        let point = ProgramPoint::starting_at(&SymbolicMemory::new()).for_exact_read();
        let cell = Address::symbolic(Variable(1_031_858));
        let count = KernelMemoryRead::at(point, &cell)
            .scalar_operand(MachineIntegerType::Int32, LoadKind::Int32);
        let base = Address::symbolic(Variable(1_031_859));
        let four = KernelTerm::int32_literal(4);
        let multiply = |children| {
            KernelTerm::machine_binary_shared(
                MachineIntegerType::Int32,
                MachineBinaryOp::Multiply,
                children,
            )
        };
        let unsigned_factor = KernelTerm::written_machine_literal(MachineIntegerType::UInt32, 4);
        let unrecognized = multiply([count.clone(), unsigned_factor]);
        let wide = KernelTerm::written_machine_literal(MachineIntegerType::UInt64, 13);
        let _signed_coordinate = wide.with_machine_observation_type(MachineIntegerType::Int32);
        let cases = [
            (multiply([count.clone(), four.clone()]), count.clone(), 4),
            (multiply([four, count.clone()]), count.clone(), 4),
            (unrecognized.clone(), unrecognized, 1),
            (
                KernelTerm::int32_literal(12),
                KernelTerm::int32_literal(3),
                4,
            ),
            (
                KernelTerm::int32_literal(13),
                KernelTerm::int32_literal(13),
                1,
            ),
        ];
        let exports = KernelTermExport::machine_export_count();
        for (producer, expected, width) in cases {
            let bytes = StoredMachineTerm::from_root(producer.clone()).unwrap();
            let range = entry_loadability_read_range(&base, &bytes);
            assert_eq!(range.kind(), RangeIndexKind::Int32);
            assert_eq!(range.element_width(), width);
            let (start, end) = range.retained_bounds();
            assert_eq!(start.as_const(), Some(0));
            assert_eq!(end.root(), Some(&expected));
            assert!(!producer.has_cached_native_argument());
            assert!(!producer.has_cached_machine_leaf());
        }
        assert!(!count.has_cached_machine_leaf());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn retained_cell_region_counts_require_the_fits_guard_in_both_product_orders() {
        use crate::kernel::{KernelMemoryRead, KernelTermExport, LoadKind, VerificationSession};
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let state = ExecutionState::new();
        let cell = Address::symbolic(Variable(1_031_844));
        let at = state.program_point().for_exact_read();
        let count = KernelMemoryRead::at(at.clone(), &cell).scalar_operand(format, LoadKind::Int32);
        let base = Address::symbolic(Variable(1_031_845));
        let zero = OldMachineTerm::constant(0);
        let limit = OldMachineTerm::constant(crate::kernel::memory_range_element_count_limit(4));
        let positive = PureFactContext::new().assume_condition_field(
            index_comparison(
                CompareRelation::LessThan,
                (&zero).into(),
                MachineOperandView::Shared(&count),
            ),
            true,
        );
        let fits = positive.clone().assume_condition_field(
            index_comparison(
                CompareRelation::LessEqual,
                MachineOperandView::Shared(&count),
                (&limit).into(),
            ),
            true,
        );
        let exports = KernelTermExport::machine_export_count();
        let factor = KernelTerm::int32_literal(4);
        for operands in [[count.clone(), factor.clone()], [factor, count.clone()]] {
            let product =
                KernelTerm::machine_binary_shared(format, MachineBinaryOp::Multiply, operands);
            let bytes = MachineOperandView::Shared(&product);
            let selected = element_count_operand(bytes, 4).unwrap();
            assert!(selected.operand_view().reads_written_cell(
                &at,
                cell.shared(),
                LoadKind::Int32
            ));
            assert!(!positive.proves_loadable_cell_from_region_elements(&base, bytes, &base, 4));
            assert!(fits.proves_loadable_cell_from_region_elements(&base, bytes, &base, 4));
            assert!(!product.has_cached_native_argument());
            assert!(!product.has_cached_machine_leaf());
        }
        assert!(element_count_operand(MachineOperandView::Shared(&count), 0).is_none());
        assert_eq!(exports, KernelTermExport::machine_export_count());
    }

    #[test]
    fn retained_strided_fields_need_both_index_bounds_without_export() {
        let _session = VerificationSession::enter();
        let index = retained_index();
        let base = Address::new("retained_strided_fields".into(), AddressOffset::constant(0));
        let pointer = base
            .offset_by_shared_elements(index.clone(), 16)
            .offset_by_bytes(4);
        let low = index_comparison(
            CompareRelation::LessEqual,
            MachineOperandView::Old(&OldMachineTerm::constant(0)),
            index.operand_view(),
        );
        let high = index_comparison(
            CompareRelation::LessThan,
            index.operand_view(),
            MachineOperandView::Old(&OldMachineTerm::constant(8)),
        );
        let empty = PureFactContext::new();
        let lower = empty.clone().assume_condition_field(low, true);
        let both = lower.clone().assume_condition_field(high, true);
        let exports = KernelTermExport::machine_export_count();
        for (facts, expected) in [(&empty, false), (&lower, false), (&both, true)] {
            assert_eq!(
                facts.proves_cell_within_strided_region(
                    &base,
                    (&OldMachineTerm::constant(128)).into(),
                    &pointer,
                    4,
                    &|a, b, strict| {
                        facts.selected_stored_comparison_value(&index_comparison(
                            if strict {
                                CompareRelation::LessThan
                            } else {
                                CompareRelation::LessEqual
                            },
                            a,
                            b,
                        )) == Some(true)
                    }
                ),
                expected
            );
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn retained_range_indices_require_the_selected_bounds_without_exports() {
        let _session = VerificationSession::enter();
        let index = retained_index();
        let base = Address::new("shared_range".into(), AddressOffset::constant(0));
        let pointer = base.offset_by_shared_elements(index.clone(), 4);
        let zero = OldMachineTerm::constant(0);
        let end = OldMachineTerm::constant(8);
        let range = MemoryRange::new(base.clone(), zero.clone(), end.clone());
        let lower = index_comparison(
            CompareRelation::LessEqual,
            MachineOperandView::Old(&zero),
            index.operand_view(),
        );
        let upper = index_comparison(
            CompareRelation::LessThan,
            index.operand_view(),
            MachineOperandView::Old(&end),
        );
        let parent = PureFactContext::new();
        let lower_only = parent.clone().assume_condition_field(lower.clone(), true);
        let bounded = lower_only
            .clone()
            .assume_condition_field(upper.clone(), true);
        let exports = KernelTermExport::machine_export_count();
        assert_eq!(
            pointer
                .exact_element_delta_from_base(&base, 4, None)
                .unwrap()
                .index,
            index
        );
        assert!(bounded.pointer_directly_in_memory_range(&pointer, &range));
        assert!(bounded.pointer_in_range_by_exact_facts(&pointer, &range));
        assert!(bounded.access_within_memory_range(&pointer, 4, &range));
        assert!(!lower_only.pointer_directly_in_memory_range(&pointer, &range));
        assert!(!parent.pointer_directly_in_memory_range(&pointer, &range));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn retained_range_query_accepts_original_native_symbolic_bounds() {
        let _session = VerificationSession::enter();
        let start = OldMachineTerm::var(Variable(1018320));
        let end = OldMachineTerm::var(Variable(1018321));
        let absolute = OldMachineTerm::add(start.clone(), OldMachineTerm::var(Variable(1018322)));
        let base = Address::new(
            AddressBase::ExternalArgument,
            AddressOffset::scale_int32(OldMachineTerm::var(Variable(1018323)), 4),
        );
        let pointer = base.offset_by_int32_elements(absolute.clone());
        let range = MemoryRange::new(base.clone(), start.clone(), end.clone());
        let lower = StoredConditionTerm::signed_less_equal(start.clone(), absolute.clone());
        let upper = StoredConditionTerm::signed_less_than(absolute, end.clone());
        let lower_only = PureFactContext::new().assume_condition_field(lower, true);
        let facts = lower_only.clone().assume_condition_field(upper, true);
        let delta = pointer
            .exact_element_delta_from_base(&base, 4, Some(&facts))
            .unwrap();
        let exports = KernelTermExport::machine_export_count();
        assert!(
            bitvector_index_in_range_shallow_views(
                delta.index.operand_view(),
                MachineOperandView::Old(&start),
                MachineOperandView::Old(&end),
                &facts
            ),
            "shallow bounds"
        );
        assert!(
            facts.pointer_directly_in_memory_range(&pointer, &range),
            "direct membership"
        );
        assert!(
            facts.pointer_in_range_by_exact_facts(&pointer, &range),
            "exact bounds"
        );
        assert!(
            facts.access_within_memory_range(&pointer, 4, &range),
            "range access"
        );
        assert!(!lower_only.pointer_in_range_by_exact_facts(&pointer, &range));
        assert!(!PureFactContext::new().pointer_in_range_by_exact_facts(&pointer, &range));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn retained_exact_delta_preserves_large_constants_and_wrap_refusals() {
        let _session = VerificationSession::enter();
        let index = retained_index();
        let delta = ExactElementDelta {
            index: index.clone(),
            constant: 1i64 << 32,
        };
        let exports = KernelTermExport::machine_export_count();
        assert!(delta.as_index_term().is_none());
        assert!(!delta.is_constant());
        let zero = OldMachineTerm::constant(0);
        let end = OldMachineTerm::constant(8);
        assert!(!element_delta_in_range_by_affine_arithmetic(
            &delta,
            &zero,
            &end,
            &PureFactContext::new()
        ));
        let shifted = index_binary(
            MachineBinaryOp::Add,
            index.operand_view(),
            MachineOperandView::Old(&OldMachineTerm::constant(1)),
        );
        assert_eq!(
            exact_affine_index_difference_views(shifted.operand_view(), index.operand_view(), None),
            None
        );
        let facts = PureFactContext::new().assume_condition_field(
            index_comparison(
                CompareRelation::LessEqual,
                MachineOperandView::Old(&zero),
                shifted.operand_view(),
            ),
            true,
        );
        assert_eq!(
            exact_affine_index_difference_views(
                shifted.operand_view(),
                index.operand_view(),
                Some(&facts)
            ),
            Some(1)
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[cfg(test)]
    mod scaling_tests {
        use super::*;
        include!(
            "../../scaling_tests/kernel/assumptions/memory_reasoning/shared_range_index_tests.rs"
        );
    }
}

#[cfg(test)]
mod separation_pointer_copy_tests {
    use super::*;

    fn bytes(pointer: Address, count: u32) -> Resource {
        Resource::Memory(MemoryRange::new_with_element_width(
            pointer,
            0u32.into(),
            count.into(),
            1,
        ))
    }

    #[test]
    fn exact_separation_follows_pointer_copies_without_storage_anchors() {
        let _session = crate::kernel::VerificationSession::enter();
        let p = Address::symbolic(Variable(9_923_001));
        let q = Address::symbolic(Variable(9_923_002));
        let copied = Address::symbolic(Variable(9_923_003));
        let stated = Proposition::ResourceSeparate {
            left: Box::new(bytes(p.clone(), 1)),
            right: Box::new(bytes(q.clone(), 4)),
        };
        let root = PureFactContext::new().assume_proposition(stated);
        let branch = root.clone().assume_condition_field(
            StoredConditionTerm::address_equal(&copied.clone(), &p),
            true,
        );
        assert!(branch.proves_resource_separate(&bytes(copied.clone(), 1), &bytes(q.clone(), 4)));
        assert!(branch.contains_known(&Proposition::ResourceSeparate {
            left: Box::new(bytes(copied.clone(), 1)),
            right: Box::new(bytes(q.clone(), 4)),
        }));
        assert!(!root.proves_resource_separate(&bytes(copied.clone(), 1), &bytes(q.clone(), 4)));
        assert!(!branch.proves_resource_separate(&bytes(copied.clone(), 2), &bytes(q.clone(), 4)));
        assert!(!branch.proves_resource_separate(&bytes(copied, 1), &bytes(q, 5)));
    }
    #[test]
    fn exact_separation_keeps_width_orientation_when_address_classes_merge() {
        let _session = crate::kernel::VerificationSession::enter();
        let early = Address::symbolic(Variable(9_924_001));
        let p = Address::symbolic(Variable(9_924_002));
        let q = Address::symbolic(Variable(9_924_003));
        let context = PureFactContext::new()
            .assume_condition_field(
                StoredConditionTerm::address_equal(
                    &early.clone(),
                    &Address::symbolic(Variable(9_924_004)),
                ),
                true,
            )
            .assume_proposition(Proposition::ResourceSeparate {
                left: Box::new(bytes(p.clone(), 1)),
                right: Box::new(bytes(q.clone(), 4)),
            });
        let branch = context
            .assume_condition_field(StoredConditionTerm::address_equal(&q, &early.clone()), true);
        assert!(branch.proves_resource_separate(&bytes(p.clone(), 1), &bytes(early.clone(), 4)));
        assert!(branch.proves_resource_separate(&bytes(early, 4), &bytes(p, 1)));
    }
    #[test]
    fn exact_separation_compares_bytes_and_never_overrides_an_overlap() {
        let _session = crate::kernel::VerificationSession::enter();
        let p = Address::symbolic(Variable(9_925_001));
        let q = Address::symbolic(Variable(9_925_002));
        let copied = Address::symbolic(Variable(9_925_003));
        let context = PureFactContext::new()
            .assume_proposition(Proposition::ResourceSeparate {
                left: Box::new(Resource::Memory(MemoryRange::new_with_element_width(
                    p.clone(),
                    0u32.into(),
                    1u32.into(),
                    4,
                ))),
                right: Box::new(Resource::Memory(MemoryRange::new_with_element_width(
                    q.clone(),
                    0u32.into(),
                    1u32.into(),
                    8,
                ))),
            })
            .assume_condition_field(
                StoredConditionTerm::address_equal(&copied.clone(), &p.clone()),
                true,
            );
        assert!(context.proves_resource_separate(&bytes(copied.clone(), 4), &bytes(q.clone(), 8)));
        assert!(!context.proves_resource_separate(&bytes(copied, 5), &bytes(q.clone(), 8)));
        let conflicting = context.assume_condition_field(
            StoredConditionTerm::address_equal(&p.clone(), &q.clone()),
            true,
        );
        assert!(!conflicting.proves_resource_separate(&bytes(p, 4), &bytes(q, 8)));
    }
}

#[cfg(test)]
#[test]
fn retained_wide_struct_count_controls_access_without_exporting_bounds() {
    use crate::kernel::VerificationSession;
    let _session = VerificationSession::enter();
    let format = MachineIntegerType::UInt64;
    let variable = Variable(103_821);
    let count = KernelTerm::variable(KernelType::Program(format.program_type()), variable);
    let base = Address::symbolic(Variable(103_822));
    let range = MemoryRange::from_bound_operands(
        base.clone(),
        StoredMachineTerm::from_root(KernelTerm::machine_word(format, 0)).unwrap(),
        StoredMachineTerm::from_root(KernelTerm::machine_binary_shared(
            format,
            MachineBinaryOp::Multiply,
            [count.clone(), KernelTerm::machine_word(format, 8)],
        ))
        .unwrap(),
        1,
        RangeIndexKind::UInt64,
    );
    let in_field = base.offset_by_bytes(4);
    let one = KernelTerm::machine_word(format, 1);
    let limit = KernelTerm::machine_word(format, 100);
    let nonempty = PureFactContext::new().assume_condition_field(
        wide_index_comparison(
            CompareRelation::LessEqual,
            MachineOperandView::Shared(&one),
            MachineOperandView::Shared(&count),
        ),
        true,
    );
    let bounded = nonempty.clone().assume_condition_field(
        wide_index_comparison(
            CompareRelation::LessEqual,
            MachineOperandView::Shared(&count),
            MachineOperandView::Shared(&limit),
        ),
        true,
    );
    let (start, end) = range.retained_bounds();
    assert!(!start.has_written_output() && !end.has_written_output());
    assert!(!nonempty.field_access_in_wide_struct_array(&in_field, 4, &range));
    assert!(bounded.field_access_in_wide_struct_array(&in_field, 4, &range));
    assert!(!start.has_written_output() && !end.has_written_output());
}
