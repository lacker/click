//! Pointer index reconstruction. Only selected native leaves enter the existing
//! memory authority checks; shared arithmetic is walked once per distinct node.
use super::*;
use crate::kernel::{
    KernelTerm, KernelTermNode, KernelType, MachineBinaryOp, MachineOperandView,
    SharedMachineIntegerTerm,
};
use std::collections::HashMap;

pub(super) fn transport_framed_index(
    value: &SharedMachineIntegerTerm,
    after: &ProgramPoint,
    assumptions: Option<(&PureFactContext, bool)>,
) -> Option<SharedMachineIntegerTerm> {
    map_index_with_guard(
        value,
        |leaf| transport_framed_atomic_bitvector(leaf, after, assumptions),
        crate::kernel::proof::equality_rewrite::rebuild_transported_machine_node,
        |_| true,
        |root| transport_framed_index_read(root, after, assumptions),
        |guard| transport_framed_common_condition(guard, after, assumptions),
        &mut HashMap::new(),
    )
}

/// A selected index read can be imported at either signed reading of its
/// width without opening its written word.
fn held_index_read(root: &KernelTerm) -> Option<std::borrow::Cow<'_, WrittenMachineRead>> {
    let read = root.owned_integer_read()?;
    let KernelType::Program(ty) = root.ty() else {
        return None;
    };
    let format = MachineIntegerType::from_program_type(*ty)?;
    (matches!(format.format().bits(), 32 | 64) && read.is_registered_at_format(format))
        .then_some(read)
}

fn import_held_index_read(
    value: &SharedMachineIntegerTerm,
    format: MachineIntegerType,
) -> Option<KernelTerm> {
    let read = held_index_read(value.shared_operand()?)?;
    let (point, address, kind) = read.written_read_parts();
    if kind.byte_width() != format.format().bits() / 8 {
        return None;
    }
    KernelTerm::scalar_read_descriptor(format, point, address, kind)
}

fn transport_framed_index_read(
    root: &KernelTerm,
    after: &ProgramPoint,
    assumptions: Option<(&PureFactContext, bool)>,
) -> Result<Option<KernelTerm>, ()> {
    let KernelType::Program(ty) = root.ty() else {
        return Ok(None);
    };
    let Some(format) = MachineIntegerType::from_program_type(*ty) else {
        return Ok(None);
    };
    if let Some(read) = held_index_read(root) {
        let transported = transport_framed_read(&read, after, assumptions).ok_or(())?;
        if transported.borrowed_identity() == read.borrowed_identity() {
            return Ok(Some(root.clone()));
        }
        let (point, address, kind) = transported.written_read_parts();
        return Ok(Some(
            KernelTerm::scalar_read_descriptor(format, point, address, kind)
                .unwrap_or_else(|| KernelTerm::from_owned_machine_read(format, transported)),
        ));
    }
    if format.format().bits() > 64
        || !matches!(
            root.node(),
            KernelTermNode::MemoryLoad {
                written_point: true,
                ..
            }
        )
    {
        return Ok(None);
    }
    let Some((point, address, kind)) = root.borrowed_read_descriptor() else {
        return Ok(None);
    };
    if point.read_version_id().is_none() {
        return Ok(None);
    }
    let (target, unchanged) =
        framed_atomic_read_target(point, address, kind, after, assumptions, |target| {
            // The proof witness needs a load identity. Only obtain it when
            // the cheaper frame checks cannot establish the transport.
            let read = root.held_machine_read().unwrap_or_else(|| {
                WrittenMachineRead::named(point.clone(), Box::new(address.clone()), kind)
            });
            checked_selected_load_equality(read, target.written_read(kind))
        })
        .ok_or(())?;
    if !unchanged {
        return Ok(Some(root.clone()));
    }
    let (point, address) = target.parts();
    let address = address.written().map_err(|_| ())?;
    Ok(Some(
        KernelTerm::scalar_read_descriptor(format, point, address, kind).unwrap_or_else(|| {
            KernelTerm::retained_native_machine_operand(format, &target.written_scalar(kind))
        }),
    ))
}

pub(in crate::kernel) fn normalize_exact_index(
    value: &SharedMachineIntegerTerm,
    assumptions: &PureFactContext,
) -> Option<SharedMachineIntegerTerm> {
    // A written leaf contains no memory load. In particular, a declared
    // variable stays that variable even if it also names a registered load.
    if value.operand_view().written_leaf().is_some() {
        return Some(value.clone());
    }
    map_index_with_selected_roots(
        value,
        |leaf| Some(normalize_exact_memory_loads_in_bitvector(leaf, assumptions)),
        crate::kernel::proof::equality_rewrite::rebuild_normalized_machine_node,
        |root| !matches!(root.node(), KernelTermNode::Fold(_)),
        |root| Ok(normalize_stored_index_read(root)),
    )
}

fn normalize_stored_index_read(root: &KernelTerm) -> Option<KernelTerm> {
    if crate::kernel::assumptions::reasoning_interrupted()
        || !matches!(
            root.node(),
            KernelTermNode::MemoryLoad {
                written_point: true,
                ..
            }
        )
    {
        return None;
    }
    let KernelType::Program(ty) = root.ty() else {
        return None;
    };
    let format = MachineIntegerType::from_program_type(*ty)?;
    let (point, address, kind) = root.borrowed_read_descriptor()?;
    if (!kind.is_word32() && LoadKind::of_type(ProgramType::Int64) != Some(kind))
        || kind.byte_width() != format.format().bits() / 8
    {
        return None;
    }
    let stored = point.seen_memory().known_retained_value(address)?;
    let normalized = kind.read_retained_integer_cell(&stored)?;
    let normalized = match normalized.node() {
        KernelTermNode::Variable(variable) => {
            KernelTerm::variable(KernelType::Program(format.program_type()), *variable)
        }
        _ => normalized.with_machine_observation_type(format),
    };
    // The exact-load walker visits the read and then the terminal value.
    crate::instrumentation::record_deterministic_work(2);
    Some(normalized)
}

/// Native syntax equality without materializing a shared arithmetic tree.
pub(in crate::kernel) fn index_syntax_equal(
    left: &SharedMachineIntegerTerm,
    right: &SharedMachineIntegerTerm,
) -> bool {
    let observe = |value: &SharedMachineIntegerTerm| {
        import_held_index_read(value, value.ty()).unwrap_or_else(|| {
            KernelTerm::retained_machine_operand(value.ty(), value.operand_view())
        })
    };
    let left = observe(left);
    let right = observe(right);
    crate::kernel::shared_machine_syntax_equal(&left, &right)
}

pub(in crate::kernel) fn map_index(
    value: &SharedMachineIntegerTerm,
    map_leaf: impl Fn(&OldMachineTerm) -> Option<OldMachineTerm>,
    rebuild: impl Fn(&KernelTerm, &[KernelTerm]) -> Option<KernelTerm>,
) -> Option<SharedMachineIntegerTerm> {
    map_index_with_written_reads(value, map_leaf, rebuild, |_| None)
}

/// Keep the normal guard and operator rewrite while giving the caller the
/// selected read root before the native leaf callback would open its word.
pub(in crate::kernel) fn map_index_with_written_reads(
    value: &SharedMachineIntegerTerm,
    map_leaf: impl Fn(&OldMachineTerm) -> Option<OldMachineTerm>,
    rebuild: impl Fn(&KernelTerm, &[KernelTerm]) -> Option<KernelTerm>,
    map_read: impl Fn(&KernelTerm) -> Option<KernelTerm>,
) -> Option<SharedMachineIntegerTerm> {
    map_index_with_guard(
        value,
        &map_leaf,
        rebuild,
        |root| !matches!(root.node(), KernelTermNode::Fold(_)),
        |root| Ok(map_read(root)),
        |condition| map_written_guard(condition, &map_leaf),
        &mut HashMap::new(),
    )
}

pub(in crate::kernel) fn map_index_with_borrowed_leaves(
    value: &SharedMachineIntegerTerm,
    map_legacy: impl Fn(&OldMachineTerm) -> Option<OldMachineTerm>,
    map_leaf: impl Fn(&KernelTerm) -> Result<KernelTerm, ()>,
    rebuild: impl Fn(&KernelTerm, &[KernelTerm]) -> Option<KernelTerm>,
    descend: impl Fn(&KernelTerm) -> bool,
) -> Option<SharedMachineIntegerTerm> {
    map_index_with_guard(
        value,
        map_legacy,
        rebuild,
        &descend,
        |node| (!descend(node)).then(|| map_leaf(node)).transpose(),
        |_| None,
        &mut HashMap::new(),
    )
}

pub(in crate::kernel) fn map_index_with_selected_roots(
    value: &SharedMachineIntegerTerm,
    map_leaf: impl Fn(&OldMachineTerm) -> Option<OldMachineTerm>,
    rebuild: impl Fn(&KernelTerm, &[KernelTerm]) -> Option<KernelTerm>,
    descend: impl Fn(&KernelTerm) -> bool,
    map_root: impl Fn(&KernelTerm) -> Result<Option<KernelTerm>, ()>,
) -> Option<SharedMachineIntegerTerm> {
    map_index_with_selected_roots_and_cache(
        value,
        map_leaf,
        rebuild,
        descend,
        map_root,
        &mut HashMap::new(),
    )
}

/// Reuse work across roots in one substitution scope. Callers own the memo;
/// neither states nor substitutions may change while it is reused. A
/// variable leaf reaches `map_root` first, so a substitution can retain its
/// replacement root; `None` keeps the written-leaf path.
pub(in crate::kernel) fn map_index_with_selected_roots_and_cache(
    value: &SharedMachineIntegerTerm,
    map_leaf: impl Fn(&OldMachineTerm) -> Option<OldMachineTerm>,
    rebuild: impl Fn(&KernelTerm, &[KernelTerm]) -> Option<KernelTerm>,
    descend: impl Fn(&KernelTerm) -> bool,
    map_root: impl Fn(&KernelTerm) -> Result<Option<KernelTerm>, ()>,
    results: &mut HashMap<u64, KernelTerm>,
) -> Option<SharedMachineIntegerTerm> {
    map_index_with_guard(
        value,
        &map_leaf,
        rebuild,
        descend,
        |node| match node.node() {
            KernelTermNode::Fold(_)
            | KernelTermNode::Match(_)
            | KernelTermNode::MemoryLoad { .. }
            | KernelTermNode::Variable(_) => map_root(node),
            _ => Ok(None),
        },
        |condition| map_written_guard(condition, &map_leaf),
        results,
    )
}

fn map_written_guard(
    condition: &KernelTerm,
    map_leaf: &impl Fn(&OldMachineTerm) -> Option<OldMachineTerm>,
) -> Option<KernelTerm> {
    let guard = OldMachineTerm::BoolCast {
        to: MachineIntegerType::UInt8,
        value: crate::kernel::StoredConditionTerm::from_root(condition.clone())?,
    };
    let mapped = map_leaf(&guard)?;
    Some(if mapped == guard {
        condition.clone()
    } else {
        crate::kernel::KernelTermImport::default().truth_of_bool_word(&mapped)
    })
}

fn map_index_with_guard(
    value: &SharedMachineIntegerTerm,
    map_leaf: impl Fn(&OldMachineTerm) -> Option<OldMachineTerm>,
    rebuild: impl Fn(&KernelTerm, &[KernelTerm]) -> Option<KernelTerm>,
    descend: impl Fn(&KernelTerm) -> bool,
    map_root: impl Fn(&KernelTerm) -> Result<Option<KernelTerm>, ()>,
    map_guard: impl Fn(&KernelTerm) -> Option<KernelTerm>,
    results: &mut HashMap<u64, KernelTerm>,
) -> Option<SharedMachineIntegerTerm> {
    let Some(root) = value.shared_operand() else {
        return Some(SharedMachineIntegerTerm::index(
            value.ty(),
            map_leaf(value.retained_written_operand()?)?,
        ));
    };
    // Authority is local to this invocation: no answer survives a changed
    // state, fact context, registry, or direct-versus-general frame policy.
    let mut pending = vec![(root, false)];
    while let Some((node, finish)) = pending.pop() {
        if crate::instrumentation::deadline_exceeded_with_work(1) {
            return None;
        }
        if results.contains_key(&node.id()) {
            continue;
        }
        if !finish && let Some(mapped) = map_root(node).ok()? {
            results.insert(node.id(), mapped);
            continue;
        }
        // Native matches are opaque to memory transport; explicit scoped
        // substitutions above may still rewrite them.
        if matches!(node.node(), KernelTermNode::Match(_)) {
            results.insert(node.id(), node.clone());
            continue;
        }
        let children: Vec<_> = match node.node() {
            KernelTermNode::MachineWordCall { arguments, .. } => arguments.iter().collect(),
            KernelTermNode::Fold(fold) => fold.arguments.iter().collect(),
            KernelTermNode::MachineIf { arguments } => arguments[1..].iter().collect(),
            KernelTermNode::MachineBinary { arguments, .. } => arguments.iter().collect(),
            KernelTermNode::MachineUnary { operand, .. }
            | KernelTermNode::MachineCast { operand, .. } => vec![operand],
            _ => vec![],
        };
        if !children.is_empty() && !descend(node) {
            results.insert(node.id(), node.clone());
            continue;
        }
        if !finish && !children.is_empty() {
            pending.push((node, true));
            pending.extend(children.into_iter().rev().map(|child| (child, false)));
            continue;
        }
        let rewritten = if matches!(node.node(), KernelTermNode::MachineWordCall { arguments, .. } if arguments.is_empty())
        {
            node.clone()
        } else if children.is_empty() {
            let view = MachineOperandView::Shared(node);
            let leaf = view
                .literal()
                .map(std::borrow::Cow::Owned)
                .or_else(|| view.read_source())?;
            let next = map_leaf(&leaf)?;
            let KernelType::Program(ty) = node.ty() else {
                return None;
            };
            node.rewritten_machine_leaf(MachineIntegerType::from_program_type(*ty)?, &leaf, &next)
        } else {
            let children: Vec<_> = children
                .iter()
                .map(|child| results[&child.id()].clone())
                .collect();
            if let KernelTermNode::MachineIf { arguments } = node.node() {
                let condition = map_guard(&arguments[0])?;
                let KernelType::Program(ty) = node.ty() else {
                    return None;
                };
                let updated = KernelTerm::machine_if_shared(
                    MachineIntegerType::from_program_type(*ty)?,
                    [condition, arguments[1].clone(), arguments[2].clone()],
                );
                rebuild(&updated, &children)?
            } else {
                rebuild(node, &children)?
            }
        };
        results.insert(node.id(), rewritten);
    }
    SharedMachineIntegerTerm::from_shared(value.ty(), results.get(&root.id())?.clone())
}
// Preserve scale_int32/scale_int64's literal and signed-extension rules.
// The destination already accepts a retained operand; it is not a native
// output boundary.
pub(in crate::kernel) fn transported_scaled_index(
    value: SharedMachineIntegerTerm,
    byte_width: i64,
    wide: Option<bool>,
) -> AddressOffset {
    // Wide offsets use the Int64 observation carrier for both readings.
    let offset_format = if wide.is_some() {
        MachineIntegerType::Int64
    } else {
        MachineIntegerType::Int32
    };
    if let Some(read) = import_held_index_read(&value, offset_format)
        && let Some(index) = SharedMachineIntegerTerm::from_shared(offset_format, read)
    {
        return scaled_index(index, byte_width, wide);
    }
    let view = value.operand_view();
    if let Some(offset) = AddressOffset::fold_retained_literal_index(view, byte_width, wide) {
        return offset;
    }
    if let Some(native) = view
        .literal()
        .map(std::borrow::Cow::Owned)
        .or_else(|| match view {
            MachineOperandView::Shared(root)
                if match root.node() {
                    KernelTermNode::Call { .. }
                    | KernelTermNode::MachineWordCall { .. }
                    | KernelTermNode::MemoryLoad { .. } => true,
                    KernelTermNode::MachineObservationInput { observation, .. } => {
                        observation.written_call_parts().is_some()
                            || observation.captured_machine_application().is_some()
                    }
                    node => node.written_word_slots().is_some(),
                } =>
            {
                None
            }
            _ => view.read_source(),
        })
    {
        return match wide {
            None => AddressOffset::scale_int32(native.into_owned(), byte_width),
            Some(unsigned) => AddressOffset::scale_int64(native.into_owned(), byte_width, unsigned),
        };
    }
    if wide == Some(false) {
        let widened = |v: MachineOperandView<'_>| match v.cast() {
            Some((MachineCastSpelling::Int64From32, _, _, child)) => {
                Some(child.retain(MachineIntegerType::Int32))
            }
            _ => None,
        };
        if u32::try_from(byte_width).is_ok()
            && let Some(child) = widened(view)
        {
            return transported_scaled_index(child, byte_width, None);
        }
        if let Some((MachineIntegerType::Int64, MachineBinaryOp::Multiply, [left, right])) =
            view.binary()
        {
            for (index, stride) in [(left, right), (right, left)] {
                if let (Some(index), Some(stride)) = (
                    widened(index),
                    stride.literal().and_then(|v| match v {
                        literal_word
                            if let Some((crate::kernel::MachineIntegerType::Int64, v)) =
                                literal_word.written_literal_bits() =>
                        {
                            Some(crate::kernel::constant_i64(v))
                        }
                        _ => None,
                    }),
                ) && let Ok(stride) = u32::try_from(stride)
                    && let Some(width) = i64::from(stride).checked_mul(byte_width)
                    && u32::try_from(width).is_ok()
                {
                    return transported_scaled_index(index, width, None);
                }
            }
        }
    }
    if wide.is_none()
        && let Some(v) = view.word32_constant()
    {
        return AddressOffset::constant(i64::from(v as i32) * byte_width);
    }
    let constant = match wide {
        Some(true) => view.uint64_constant().and_then(|v| i64::try_from(v).ok()),
        Some(false) => view.int64_constant(),
        None => None,
    }
    .and_then(|v| v.checked_mul(byte_width));
    if let Some(constant) = constant {
        return AddressOffset::constant(constant);
    }
    scaled_index(view.retain(offset_format), byte_width, wide)
}

fn scaled_index(
    value: SharedMachineIntegerTerm,
    byte_width: i64,
    wide: Option<bool>,
) -> AddressOffset {
    match wide {
        None => AddressOffset::int32_scaled(value, byte_width),
        Some(unsigned) => AddressOffset::int64_scaled(value, byte_width, unsigned),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::{KernelTermExport, VerificationSession};

    #[test]
    fn held_index_comparison_and_scaling_match_written_reads_without_opening_words() {
        let _session = VerificationSession::enter();
        let point = ProgramPoint::starting_at(&SymbolicMemory::new()).for_exact_read();
        for (slot, format, wide) in [
            (0, MachineIntegerType::Int32, None),
            (1, MachineIntegerType::UInt32, None),
            (2, MachineIntegerType::Int64, Some(false)),
            (3, MachineIntegerType::UInt64, Some(true)),
        ] {
            let kind = LoadKind::of_type(format.program_type()).unwrap();
            let address = Address::symbolic(Variable(996_900 + slot));
            let sibling = Address::symbolic(Variable(996_910 + slot));
            let read = KernelMemoryRead::at(point.clone(), &address).written_read(kind);
            let root = KernelTerm::from_owned_machine_read(format, read.clone());
            let held = SharedMachineIntegerTerm::from_shared(format, root.clone()).unwrap();
            let index_of = |address| {
                let descriptor =
                    KernelTerm::scalar_read_descriptor(format, &point, address, kind).unwrap();
                SharedMachineIntegerTerm::from_shared(format, descriptor).unwrap()
            };
            let exports = KernelTermExport::machine_export_count();
            assert!(index_syntax_equal(&held, &index_of(&address)));
            assert!(!index_syntax_equal(&held, &index_of(&sibling)));
            let offset = transported_scaled_index(held, 12, wide);
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            // An owned 64-bit read is its typed descriptor; narrower reads
            // keep their written slot.
            let descriptor = KernelTerm::owns_reads_as_descriptor(format);
            match root.integer_read_form() {
                Some(crate::kernel::IntegerReadForm::Slot(_, word)) => {
                    assert!(!descriptor);
                    assert!(word.get().is_none());
                }
                Some(crate::kernel::IntegerReadForm::Descriptor { .. }) => {
                    assert!(descriptor);
                }
                None => panic!("an owned read"),
            }
            assert!(!root.has_cached_machine_leaf());
            let (index, width) = match offset.view() {
                OffsetView::Int32Scaled { index, byte_width } => {
                    assert_eq!(wide, None);
                    (index, byte_width)
                }
                OffsetView::Int64Scaled {
                    index,
                    byte_width,
                    unsigned,
                } => {
                    assert_eq!(wide, Some(unsigned));
                    (index, byte_width)
                }
                _ => panic!("read index must keep its scale"),
            };
            let mapped = index.shared_operand().unwrap();
            assert!(!mapped.has_cached_machine_leaf());
            let (selected_point, selected_address, selected_kind) =
                mapped.borrowed_read_descriptor().unwrap();
            assert!(selected_point.written_read_key() == point.written_read_key());
            assert_eq!(selected_address, &address);
            assert_eq!(selected_kind, kind);
            assert_eq!(width, 12);
            let native = read.into_word();
            let expected = match wide {
                None => AddressOffset::scale_int32(native, 12),
                Some(unsigned) => AddressOffset::scale_int64(native, 12, unsigned),
            };
            assert_eq!(offset, expected);
        }
    }

    #[test]
    fn exact_index_normalization_reads_cold_terminal_cells() {
        use MachineIntegerType::{Int32, UInt32};

        let _session = VerificationSession::enter();
        let pointer = Address::new(
            AddressBase::Concrete("cold-index-cell".into()),
            AddressOffset::constant(0),
        );
        let facts = PureFactContext::new();
        for format in [Int32, UInt32] {
            let word = KernelTerm::machine_word(format, u32::MAX.into());
            let variable = KernelTerm::variable(
                KernelType::Program(format.program_type()),
                Variable(3_106_411),
            );
            for stored in [word, variable] {
                let memory = SymbolicMemory::new()
                    .with_block("cold-index-cell", 4)
                    .store_retained(pointer.clone(), stored.clone().into());
                let point = ProgramPoint::starting_at(&memory).for_exact_read();
                for (read, kind) in [(Int32, LoadKind::Int32), (UInt32, LoadKind::UInt32)] {
                    if read != format && matches!(stored.node(), KernelTermNode::Variable(_)) {
                        continue;
                    }
                    let root =
                        KernelTerm::scalar_read_descriptor(read, &point, &pointer, kind).unwrap();
                    let input = SharedMachineIntegerTerm::from_shared(read, root.clone()).unwrap();
                    let exports = KernelTermExport::machine_export_count();
                    let actual = normalize_exact_index(&input, &facts).unwrap();
                    assert_eq!(KernelTermExport::machine_export_count(), exports);
                    assert!(!root.has_cached_machine_leaf());

                    let native = KernelMemoryRead::at(point.clone(), &pointer).written_scalar(kind);
                    let expected = normalize_exact_memory_loads_in_bitvector(&native, &facts);
                    assert!(
                        actual
                            .operand_view()
                            .same_predicate_operand(MachineOperandView::Old(&expected))
                    );
                }
            }
        }
    }

    #[test]
    fn exact_wide_index_read_preserves_the_stored_signedness() {
        use MachineIntegerType::{Int64, UInt64};

        let _session = VerificationSession::enter();
        let pointer = Address::new("cold-wide-index-cell".into(), AddressOffset::constant(0));
        let facts = PureFactContext::new();
        let bits = (1u128 << 63) | 7;
        for format in [Int64, UInt64] {
            let value = KernelTerm::machine_word(format, bits);
            let memory = SymbolicMemory::new()
                .with_block("cold-wide-index-cell", 8)
                .store_retained(pointer.clone(), value.into());
            let point = ProgramPoint::starting_at(&memory).for_exact_read();
            let kind = LoadKind::of_type(format.program_type()).unwrap();
            let root = KernelTerm::scalar_read_descriptor(format, &point, &pointer, kind).unwrap();
            let input = SharedMachineIntegerTerm::from_shared(format, root.clone()).unwrap();
            let exports = KernelTermExport::machine_export_count();
            let actual = normalize_exact_index(&input, &facts).unwrap();
            assert_eq!(
                actual.operand_view().written_literal_bits(),
                Some((format, bits))
            );
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert!(!root.has_cached_machine_leaf());
        }
    }

    #[test]
    fn framed_index_reads_keep_cold_selected_producers() {
        let _session = VerificationSession::enter();
        let pointer = Address::new(
            AddressBase::Concrete("cold-framed-index".into()),
            AddressOffset::constant(0),
        );
        let word = |bits| crate::kernel::test_terms::int32_literal_value(bits);
        let before = SymbolicMemory::new()
            .with_block("cold-framed-index", 16)
            .store(pointer.clone(), word(7));
        let disjoint = before.clone().store(pointer.offset_by_bytes(8), word(9));
        let changed = before.clone().store(pointer.clone(), word(9));
        let point = ProgramPoint::starting_at(&before).for_exact_read();
        let kind = LoadKind::Int32;
        let format = MachineIntegerType::Int32;
        for root in [
            KernelTerm::from_owned_machine_read(
                format,
                KernelMemoryRead::at(point.clone(), &pointer).written_read(kind),
            ),
            KernelTerm::scalar_read_descriptor(format, &point, &pointer, kind).unwrap(),
        ] {
            let input = SharedMachineIntegerTerm::from_shared(format, root.clone()).unwrap();
            let exports = KernelTermExport::machine_export_count();
            let targets = [&disjoint, &changed].map(ProgramPoint::starting_at);
            let outcomes = targets
                .each_ref()
                .map(|after| transport_framed_index(&input, after, None).unwrap());
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert!(!root.has_cached_machine_leaf());
            if let Some(crate::kernel::IntegerReadForm::Slot(_, word)) = root.integer_read_form() {
                assert!(word.get().is_none());
            }
            assert_eq!(outcomes[1], input);
            for (output, after) in outcomes.into_iter().zip(targets) {
                let mapped = output.shared_operand().unwrap();
                assert!(!mapped.has_cached_machine_leaf());
                let (actual_point, actual_address, actual_kind) =
                    output.operand_view().written_read_parts().unwrap();
                let native = KernelMemoryRead::at(point.clone(), &pointer).written_scalar(kind);
                let expected = transport_framed_atomic_bitvector(&native, &after, None).unwrap();
                let (expected_point, expected_address, expected_kind) =
                    MachineOperandView::Old(&expected)
                        .written_read_parts()
                        .unwrap();
                assert!(actual_point.written_read_key() == expected_point.written_read_key());
                assert_eq!(actual_address, expected_address);
                assert_eq!(actual_kind, expected_kind);
            }
        }
    }
    #[test]
    fn scaled_unsized_pure_call_keeps_its_written_read_cold() {
        let _session = VerificationSession::enter();
        let point = ProgramPoint::starting_at(&SymbolicMemory::new()).for_exact_read();
        let cell = Address::symbolic(Variable(996_815));
        let variable = Variable(996_816);
        let word = OldMachineTerm::PureFunctionApplication {
            name: "index_from_read".into(),
            arguments: vec![
                OldMachineTerm::var(variable),
                OldMachineTerm::read_named(point.clone(), cell.clone(), LoadKind::Int32),
            ],
        };
        for format in [
            MachineIntegerType::Int32,
            MachineIntegerType::Int64,
            MachineIntegerType::UInt64,
        ] {
            let producer = SharedMachineIntegerTerm::intern(format, word.clone());
            let root = KernelTerm::machine_observation_leaf(format, producer);
            let value = SharedMachineIntegerTerm::from_shared(format, root.clone()).unwrap();
            let exports = KernelTermExport::machine_export_count();
            let wide = (format != MachineIntegerType::Int32)
                .then_some(format == MachineIntegerType::UInt64);
            let offset = transported_scaled_index(value, 4, wide);
            let (OffsetView::Int32Scaled { index, byte_width }
            | OffsetView::Int64Scaled {
                index, byte_width, ..
            }) = offset.view()
            else {
                panic!("retained scaled call");
            };
            assert_eq!(byte_width, 4);
            assert!(index.operand_view().read_kind().is_none());
            let (name, slots) = index.operand_view().word_call().unwrap();
            assert_eq!(name, "index_from_read");
            assert_eq!(slots.get(0).unwrap().variable(), Some(&variable));
            let (selected, address, kind) = slots.get(1).unwrap().written_read_point().unwrap();
            assert_eq!(selected, &point);
            assert!(selected.is_exact_read());
            assert_eq!(address, cell);
            assert_eq!(kind, LoadKind::Int32);
            assert!(!root.node().written_call_has_native_output());
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }

    #[test]
    fn common_call_indices_keep_roots_and_original_read_states() {
        use crate::kernel::{KernelTermImport, PureFunctionArgument, SharedPureApplication};
        let _session = VerificationSession::enter();
        let before = crate::kernel::intern_memory(
            SymbolicMemory::new().with_block("call-retained_state", 8),
        );
        let address = SymbolicMemory::global_pointer("call-retained_state");
        let after = before.memory().clone().store(
            address.clone(),
            ProgramValue::Int32(crate::kernel::RetainedInt32::from_written_word(7u32.into())),
        );
        let application = SharedPureApplication::intern_fixture(
            "state_call".into(),
            vec![PureFunctionArgument::Value(crate::kernel::int32(
                OldMachineTerm::read_named(ProgramPoint::at(&before), address, LoadKind::Int32),
            ))],
        );
        for format in [
            MachineIntegerType::Int32,
            MachineIntegerType::Int64,
            MachineIntegerType::UInt64,
        ] {
            let root = KernelTermImport::default().machine_call(format, &application);
            let value = SharedMachineIntegerTerm::from_shared(format, root.clone()).unwrap();
            let exports = KernelTermExport::machine_export_count();
            let framed = transport_framed_index(
                &value,
                &crate::kernel::ProgramPoint::of_memory(&after),
                None,
            )
            .unwrap();
            assert_eq!(framed.shared_operand(), Some(&root));
            let normalized = normalize_exact_index(&value, &PureFactContext::new()).unwrap();
            assert_eq!(normalized.shared_operand(), Some(&root));
            let wide = (format != MachineIntegerType::Int32)
                .then_some(format == MachineIntegerType::UInt64);
            let offset = transported_scaled_index(framed, 4, wide);
            let (crate::kernel::OffsetView::Int32Scaled { index: value, .. }
            | crate::kernel::OffsetView::Int64Scaled { index: value, .. }) = offset.view()
            else {
                panic!("retained scaled call");
            };
            assert_eq!(
                value.shared_operand(),
                Some(&root.with_machine_observation_type(if wide.is_some() {
                    MachineIntegerType::Int64
                } else {
                    MachineIntegerType::Int32
                }))
            );
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }

    fn retained(ty: MachineIntegerType, term: &OldMachineTerm) -> SharedMachineIntegerTerm {
        let root = KernelTerm::retained_machine_operand(ty, MachineOperandView::Old(term));
        SharedMachineIntegerTerm::from_shared(ty, root).unwrap()
    }

    fn normalization_parity(
        ty: MachineIntegerType,
        term: &OldMachineTerm,
        facts: &PureFactContext,
    ) {
        let value = retained(ty, term);
        let expected = normalize_exact_memory_loads_in_bitvector(value.structural_value(), facts);
        let exports = KernelTermExport::machine_export_count();
        let actual = normalize_exact_index(&value, facts).unwrap();
        assert_eq!(exports, KernelTermExport::machine_export_count());
        assert_eq!(
            actual.structural_value(),
            retained(ty, &expected).structural_value(),
            "{term:?}"
        );
        // An offset's index is a 32- or 64-bit machine integer: building an
        // offset refuses any other carrier, so narrower indices have no
        // offset to normalize.
        if !matches!(
            ty,
            MachineIntegerType::Int32
                | MachineIntegerType::UInt32
                | MachineIntegerType::Int64
                | MachineIntegerType::UInt64
        ) {
            return;
        }
        for width in [1, 4, -1] {
            let offset = if matches!(ty, MachineIntegerType::Int32 | MachineIntegerType::UInt32) {
                AddressOffset::int32_scaled(value.clone(), width)
            } else {
                AddressOffset::int64_scaled(value.clone(), width, ty == MachineIntegerType::UInt64)
            };
            let native = match offset.view() {
                OffsetView::Int32Scaled { .. } => match expected.as_const() {
                    Some(bits) => AddressOffset::constant(i64::from(bits as i32) * width),
                    None => AddressOffset::int32_scaled(retained(ty, &expected), width),
                },
                _ => AddressOffset::scale_int64(
                    expected.clone(),
                    width,
                    ty == MachineIntegerType::UInt64,
                ),
            };
            let exports = KernelTermExport::machine_export_count();
            let actual = normalize_exact_memory_loads_in_pointer_offset(&offset.clone(), facts);
            assert_eq!(exports, KernelTermExport::machine_export_count());
            match (actual.view(), native.view()) {
                (
                    OffsetView::Int32Scaled {
                        index: a,
                        byte_width: aw,
                    },
                    OffsetView::Int32Scaled {
                        index: b,
                        byte_width: bw,
                    },
                ) => {
                    assert_eq!((aw, a.ty()), (bw, b.ty()));
                    assert_eq!(
                        a.structural_value(),
                        retained(b.ty(), b.structural_value()).structural_value()
                    );
                }
                (
                    OffsetView::Int64Scaled {
                        index: a,
                        byte_width: aw,
                        unsigned: au,
                    },
                    OffsetView::Int64Scaled {
                        index: b,
                        byte_width: bw,
                        unsigned: bu,
                    },
                ) => {
                    assert_eq!((aw, au, a.ty()), (bw, bu, b.ty()));
                    assert_eq!(
                        a.structural_value(),
                        retained(b.ty(), b.structural_value()).structural_value()
                    );
                }
                _ => assert_eq!(actual, native),
            }
        }
    }

    fn parity(
        ty: MachineIntegerType,
        term: &OldMachineTerm,
        after: &SymbolicMemory,
        facts: Option<(&PureFactContext, bool)>,
    ) {
        let empty = PureFactContext::new();
        normalization_parity(ty, term, facts.map(|(facts, _)| facts).unwrap_or(&empty));
        let value = retained(ty, term);
        let before = KernelTermExport::machine_export_count();
        let result = transport_framed_index(
            &value,
            &crate::kernel::ProgramPoint::of_memory(after),
            facts,
        );
        assert_eq!(before, KernelTermExport::machine_export_count());
        // Deref on the old offset path read the structural operand, including
        // registered names already imported as read descriptors.
        let expected = transport_framed_atomic_bitvector(
            value.structural_value(),
            &crate::kernel::ProgramPoint::of_memory(after),
            facts,
        );
        assert_eq!(result.is_some(), expected.is_some(), "{term:?}");
        if let (Some(result), Some(expected)) = (result, expected) {
            assert_eq!(
                result.structural_value(),
                retained(ty, &expected).structural_value(),
                "{term:?}"
            );
            for width in [-4, 0, 1, 4] {
                let wide = match ty {
                    MachineIntegerType::Int32 => None,
                    MachineIntegerType::Int64 => Some(false),
                    MachineIntegerType::UInt64 => Some(true),
                    _ => continue,
                };
                let exports = KernelTermExport::machine_export_count();
                let offset = transported_scaled_index(result.clone(), width, wide);
                assert_eq!(exports, KernelTermExport::machine_export_count());
                let expected_offset = match wide {
                    None => AddressOffset::scale_int32(expected.clone(), width),
                    Some(unsigned) => AddressOffset::scale_int64(expected.clone(), width, unsigned),
                };
                match (offset.view(), expected_offset.view()) {
                    (
                        OffsetView::Int32Scaled {
                            index: a,
                            byte_width: aw,
                        },
                        OffsetView::Int32Scaled {
                            index: b,
                            byte_width: bw,
                        },
                    ) => {
                        assert_eq!(aw, bw);
                        assert_eq!(a.ty(), b.ty());
                        assert_eq!(a.structural_value(), b.structural_value(), "{term:?}");
                    }
                    (
                        OffsetView::Int64Scaled {
                            index: a,
                            byte_width: aw,
                            unsigned: au,
                        },
                        OffsetView::Int64Scaled {
                            index: b,
                            byte_width: bw,
                            unsigned: bu,
                        },
                    ) => {
                        assert_eq!((aw, au, a.ty()), (bw, bu, b.ty()));
                        assert_eq!(a.structural_value(), b.structural_value(), "{term:?}");
                    }
                    _ => assert_eq!(offset, expected_offset, "{term:?}, stride {width}"),
                }
            }
        }
    }

    #[test]
    fn framed_index_transport_preserves_native_constructor_rules() {
        let _session = VerificationSession::enter();
        let after = SymbolicMemory::new();
        let x = OldMachineTerm::var(Variable(1018901));
        for ty in [
            MachineIntegerType::Int8,
            MachineIntegerType::UInt16,
            MachineIntegerType::Int32,
            MachineIntegerType::UInt32,
            MachineIntegerType::Int64,
            MachineIntegerType::UInt64,
        ] {
            let constants: Vec<_> = [0, 1, 3]
                .map(|v| {
                    ty.constant_term(
                        crate::kernel::MachineIntegerConstant::from_bits(ty.format(), v).unwrap(),
                    )
                    .unwrap()
                })
                .into_iter()
                .collect();
            for op in [
                MachineBinaryOp::Add,
                MachineBinaryOp::Subtract,
                MachineBinaryOp::Multiply,
                MachineBinaryOp::BitwiseAnd,
                MachineBinaryOp::BitwiseOr,
                MachineBinaryOp::ShiftLeft,
            ] {
                for a in std::iter::once(&x).chain(constants.iter()) {
                    for b in std::iter::once(&x).chain(constants.iter()) {
                        let term = OldMachineTerm::written_binary(ty, op, a.clone(), b.clone());
                        parity(ty, &term, &after, None);
                    }
                }
            }
        }
        for (spelling, source, destination) in [
            (
                MachineCastSpelling::Int64From32,
                MachineIntegerType::Int32,
                MachineIntegerType::Int64,
            ),
            (
                MachineCastSpelling::UInt64From32,
                MachineIntegerType::UInt32,
                MachineIntegerType::UInt64,
            ),
            (
                MachineCastSpelling::Generic,
                MachineIntegerType::Int32,
                MachineIntegerType::UInt64,
            ),
        ] {
            for operand in [
                x.clone(),
                OldMachineTerm::constant(3),
                OldMachineTerm::add(x.clone(), x.clone()),
            ] {
                let term = OldMachineTerm::Cast {
                    spelling,
                    from: source,
                    to: destination,
                    value: Box::new(operand),
                };
                parity(destination, &term, &after, None);
                parity(
                    destination,
                    &OldMachineTerm::written_binary(
                        destination,
                        MachineBinaryOp::Multiply,
                        term,
                        OldMachineTerm::int64_constant(4),
                    ),
                    &after,
                    None,
                );
            }
        }
    }

    #[test]
    fn framed_index_transport_retains_read_authority_at_each_state() {
        let _session = VerificationSession::enter();
        let pointer = Address::new("transport-index".into(), AddressOffset::constant(0));
        let before = SymbolicMemory::new()
            .with_block("transport-index", 16)
            .store(
                pointer.clone(),
                crate::kernel::test_terms::int32_literal_value(7),
            );
        let load = OldMachineTerm::read_named(
            ProgramPoint::at(&(crate::kernel::intern_memory(before.clone()))),
            Box::new(pointer.clone()),
            LoadKind::Int32,
        );
        let term = OldMachineTerm::add(load.clone(), load.clone());
        let facts = PureFactContext::new();
        for after in [
            before.clone(),
            before.clone().store(
                pointer.offset_by_bytes(8),
                crate::kernel::test_terms::int32_literal_value(9),
            ),
            before.clone().store(
                pointer.clone(),
                crate::kernel::test_terms::int32_literal_value(9),
            ),
            before.clone().with_loop_memory_havoc_preserving_borrows(
                Variable(1018911),
                &BTreeSet::new(),
                None,
                None,
            ),
            SymbolicMemory::new(),
        ] {
            for policy in [None, Some((&facts, true)), Some((&facts, false))] {
                parity(MachineIntegerType::Int32, &term, &after, policy);
            }
        }
        let unchanged = transport_framed_index(
            &retained(MachineIntegerType::Int32, &term),
            &crate::kernel::ProgramPoint::of_memory(&SymbolicMemory::new()),
            None,
        )
        .unwrap();
        assert_eq!(unchanged.structural_value(), &term);
    }

    #[test]
    fn framed_index_transport_moves_registered_read_variables() {
        let _session = VerificationSession::enter();
        let pointer = Address::new("registered-index".into(), AddressOffset::constant(0));
        let before = SymbolicMemory::new().with_block("registered-index", 16);
        let load = OldMachineTerm::read_named(
            ProgramPoint::at(&(crate::kernel::intern_memory(before.clone()))),
            Box::new(pointer.clone()),
            LoadKind::Int32,
        );
        let (variable, _) = crate::kernel::eval::load_variable_for_term(&load).unwrap();
        let term =
            OldMachineTerm::add(OldMachineTerm::var(variable), OldMachineTerm::var(variable));
        let after = before.clone().store(
            pointer.offset_by_bytes(8),
            crate::kernel::test_terms::int32_literal_value(9),
        );
        let facts = PureFactContext::new();
        parity(
            MachineIntegerType::Int32,
            &term,
            &after,
            Some((&facts, true)),
        );
    }

    #[test]
    fn framed_index_transport_keeps_opaque_refusals() {
        let _session = VerificationSession::enter();
        let term = OldMachineTerm::If {
            condition: crate::kernel::StoredConditionTerm::constant(true),
            then_term: Box::new(OldMachineTerm::constant(1)),
            else_term: Box::new(OldMachineTerm::constant(2)),
        };
        let term = OldMachineTerm::add(term, OldMachineTerm::var(Variable(1018902)));
        parity(
            MachineIntegerType::Int32,
            &term,
            &SymbolicMemory::new(),
            None,
        );
        assert!(
            transport_framed_index(
                &retained(MachineIntegerType::Int32, &term),
                &crate::kernel::ProgramPoint::of_memory(&SymbolicMemory::new()),
                None
            )
            .is_none()
        );
    }

    #[test]
    fn framed_index_transport_keeps_opaque_constant_readings() {
        let _session = VerificationSession::enter();
        let after = SymbolicMemory::new();
        let null = OldMachineTerm::IntegerAddress(
            Box::new(Address::null()),
            crate::kernel::AddressObjectClass::NONE,
        );
        let x = OldMachineTerm::var(Variable(1018912));
        for ty in [MachineIntegerType::Int64, MachineIntegerType::UInt64] {
            let one = if ty == MachineIntegerType::Int64 {
                OldMachineTerm::int64_constant(1)
            } else {
                OldMachineTerm::uint64_constant(1)
            };
            let zero = if ty == MachineIntegerType::Int64 {
                OldMachineTerm::int64_constant(0)
            } else {
                OldMachineTerm::uint64_constant(0)
            };
            parity(
                ty,
                &OldMachineTerm::written_unary(
                    ty,
                    crate::kernel::MachineUnaryOp::BitwiseNot,
                    null.clone(),
                ),
                &after,
                None,
            );
            let compound =
                OldMachineTerm::written_binary(ty, MachineBinaryOp::Add, x.clone(), x.clone());
            for op in [
                MachineBinaryOp::Add,
                MachineBinaryOp::Subtract,
                MachineBinaryOp::Multiply,
                MachineBinaryOp::BitwiseAnd,
                MachineBinaryOp::BitwiseOr,
            ] {
                for other in [zero.clone(), one.clone(), compound.clone()] {
                    parity(
                        ty,
                        &OldMachineTerm::written_binary(ty, op, null.clone(), other.clone()),
                        &after,
                        None,
                    );
                    parity(
                        ty,
                        &OldMachineTerm::written_binary(ty, op, other, null.clone()),
                        &after,
                        None,
                    );
                }
            }
        }
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 1.8s in the parallel gate"]
    fn exact_index_normalization_preserves_nested_smart_constructors() {
        let _session = VerificationSession::enter();
        let facts = PureFactContext::new();
        for ty in [
            MachineIntegerType::Int32,
            MachineIntegerType::UInt32,
            MachineIntegerType::Int64,
            MachineIntegerType::UInt64,
        ] {
            let c = |v| {
                ty.constant_term(
                    crate::kernel::MachineIntegerConstant::from_bits(ty.format(), v).unwrap(),
                )
                .unwrap()
            };
            let x = OldMachineTerm::var(Variable(1018960));
            let y = OldMachineTerm::var(Variable(1018961));
            let compound =
                OldMachineTerm::written_binary(ty, MachineBinaryOp::Add, x.clone(), y.clone());
            let opaque = OldMachineTerm::If {
                condition: crate::kernel::StoredConditionTerm::variable(Variable(1018962)),
                then_term: x.clone().into(),
                else_term: y.clone().into(),
            };
            let xor = OldMachineTerm::written_binary(
                ty,
                MachineBinaryOp::BitwiseXor,
                compound.clone(),
                opaque.clone(),
            );
            let difference = OldMachineTerm::written_binary(
                ty,
                MachineBinaryOp::Subtract,
                compound.clone(),
                x.clone(),
            );
            let negative =
                OldMachineTerm::written_binary(ty, MachineBinaryOp::Subtract, c(0), x.clone());
            let cast = OldMachineTerm::Cast {
                spelling: MachineCastSpelling::Generic,
                from: MachineIntegerType::Int32,
                to: ty,
                value: OldMachineTerm::var(Variable(1018963)).into(),
            };
            let other_cast = OldMachineTerm::Cast {
                spelling: MachineCastSpelling::Generic,
                from: MachineIntegerType::UInt64,
                to: ty,
                value: OldMachineTerm::var(Variable(1018959)).into(),
            };
            let operands = [
                other_cast,
                x,
                compound,
                opaque,
                xor,
                difference,
                negative,
                cast,
                c(0),
                c(1),
                c(3),
                c(0xffff_ffff),
            ];
            for op in [
                MachineBinaryOp::Add,
                MachineBinaryOp::Subtract,
                MachineBinaryOp::Multiply,
                MachineBinaryOp::Divide,
                MachineBinaryOp::Remainder,
                MachineBinaryOp::ShiftLeft,
                MachineBinaryOp::ShiftRight,
                MachineBinaryOp::BitwiseAnd,
                MachineBinaryOp::BitwiseOr,
                MachineBinaryOp::BitwiseXor,
            ] {
                for a in &operands {
                    for b in &operands {
                        normalization_parity(
                            ty,
                            &OldMachineTerm::written_binary(ty, op, a.clone(), b.clone()),
                            &facts,
                        );
                    }
                }
            }
            for operand in operands {
                let unary = OldMachineTerm::written_unary(
                    ty,
                    crate::kernel::MachineUnaryOp::BitwiseNot,
                    operand,
                );
                normalization_parity(ty, &unary, &facts);
                normalization_parity(
                    ty,
                    &OldMachineTerm::written_unary(
                        ty,
                        crate::kernel::MachineUnaryOp::BitwiseNot,
                        unary,
                    ),
                    &facts,
                );
            }
        }
    }

    #[test]
    fn exact_index_normalization_keeps_state_kind_and_context_authority() {
        let _session = VerificationSession::enter();
        let pointer = SymbolicMemory::global_pointer("exact-index");
        let initial = SymbolicMemory::new().with_block("exact-index", 16);
        let stored = initial.clone().store(
            pointer.clone(),
            crate::kernel::test_terms::int32_literal_value(7),
        );
        let empty = PureFactContext::new();
        for memory in [
            initial.clone(),
            stored.clone(),
            stored.clone().store(
                pointer.offset_by_bytes(8),
                crate::kernel::test_terms::int32_literal_value(9),
            ),
            stored.clone().store(
                pointer.clone(),
                crate::kernel::test_terms::int32_literal_value(9),
            ),
            stored.with_loop_memory_havoc_preserving_borrows(
                Variable(1018950),
                &BTreeSet::new(),
                None,
                None,
            ),
        ] {
            for kind in [LoadKind::Int32, LoadKind::UInt32, LoadKind::UInt8] {
                let load = OldMachineTerm::read_named(
                    ProgramPoint::at(&(crate::kernel::intern_memory(memory.clone()))),
                    Box::new(pointer.clone()),
                    kind,
                );
                for term in [
                    load.clone(),
                    OldMachineTerm::add(load.clone(), load.clone()),
                    OldMachineTerm::If {
                        condition: crate::kernel::StoredConditionTerm::variable(Variable(1018951)),
                        then_term: load.clone().into(),
                        else_term: OldMachineTerm::constant(3).into(),
                    },
                    OldMachineTerm::PureFunctionApplication {
                        name: "exact-index-function".into(),
                        arguments: vec![load.clone()],
                    },
                ] {
                    normalization_parity(MachineIntegerType::Int32, &term, &empty);
                }
            }
        }
        let index = OldMachineTerm::var(Variable(1018953));
        let query = pointer.with_offset(AddressOffset::scaled_int32_node(index.clone(), 4));
        let load = OldMachineTerm::read_named(
            ProgramPoint::at(
                &(crate::kernel::intern_memory(
                    initial.store(pointer, crate::kernel::test_terms::int32_literal_value(5)),
                )),
            ),
            Box::new(query),
            LoadKind::Int32,
        );
        let value = retained(
            MachineIntegerType::Int32,
            &OldMachineTerm::add(load.clone(), load),
        );
        let parent = normalize_exact_index(&value, &empty).unwrap();
        let child = empty.clone().assume_condition_field(
            StoredConditionTerm::int32_equal(index, OldMachineTerm::constant(0)),
            true,
        );
        normalization_parity(MachineIntegerType::Int32, value.structural_value(), &child);
        assert_eq!(
            normalize_exact_index(&value, &child)
                .unwrap()
                .operand_view()
                .word32_constant(),
            Some(10)
        );
        assert_eq!(
            normalize_exact_index(&value, &empty)
                .unwrap()
                .structural_value(),
            parent.structural_value()
        );
    }

    #[test]
    fn unchanged_opaque_guards_preserve_exact_pointer_index_identity() {
        let _session = VerificationSession::enter();
        let ty = MachineIntegerType::Int32;
        let value = retained(
            ty,
            &OldMachineTerm::If {
                condition: StoredConditionTerm::address_equal(
                    &Address::symbolic(Variable(1007510)),
                    &Address::symbolic(Variable(1007511)),
                ),
                then_term: Box::new(OldMachineTerm::constant(1)),
                else_term: Box::new(OldMachineTerm::constant(0)),
            },
        );
        let empty = PureFactContext::new();
        let exports = KernelTermExport::machine_export_count();
        for _ in 0..8 {
            assert_eq!(normalize_exact_index(&value, &empty), Some(value.clone()));
            assert_eq!(
                transport_framed_index(
                    &value,
                    &crate::kernel::ProgramPoint::of_memory(&SymbolicMemory::new()),
                    None
                ),
                Some(value.clone())
            );
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    mod scaling_tests {
        use super::*;
        include!("../../scaling_tests/kernel/memory_history/shared_index_transport.rs");
    }
}
