// Staged common fold dependency reader; activated with fold producers.
mod float_conversions;
#[allow(dead_code)]
mod pointer_checks;
mod pointer_domains;
pub(in crate::kernel) use pointer_domains::{PointerDomain, PointerDomainSource};
#[allow(dead_code)]
mod retained_folds;
#[allow(dead_code)]
mod retained_matches;
use super::execution_facts::ContextFactKey;
use super::prelude::*;
use super::primitives::{BitvectorComparisonOp, WrittenConditionKey};
#[cfg(test)]
use crate::kernel::binary_node;
use crate::kernel::binary_term;
use crate::kernel::difference_graph::DifferenceGraph;
use crate::kernel::execution_value::storage_keys::{ScalarAtom, ScalarStorageKey};
use crate::kernel::primitives::PointerMetadata;
use crate::kernel::{
    BooleanOperandView, CompareRelation, OverflowOperation, StoredConditionTerm,
    WrittenPointerEquality,
};
use crate::kernel::{MachineCastSpelling, cast_term};
use crate::kernel::{constant_i64, constant_u32, constant_u64};
use std::borrow::Cow;
use std::hash::{Hash, Hasher};

/// These queries return numbers, so the identity can discard written source
/// locations and declarations belonging to the input producer.
#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub(in crate::kernel) enum NumericWordKey {
    Shared(crate::kernel::equality_graph::MachineAtom),
    Atom(ScalarAtom),
    Compound(ScalarStorageKey),
}

impl NumericWordKey {
    pub(in crate::kernel) fn written(term: &OldMachineTerm) -> Self {
        ScalarAtom::native(term)
            .map(Self::Atom)
            .unwrap_or_else(|| Self::Compound(Self::compound(term)))
    }

    fn compound(term: &OldMachineTerm) -> ScalarStorageKey {
        let mut hash = crate::id_hash::FingerprintHasher::default();
        term.hash(&mut hash);
        let bucket = hash.finish();
        // Comparing an opaque argument may consult an Integer observation.
        // Release the memo borrow before reading its exact typed witness.
        let candidates = NUMERIC_WORD_KEYS.with(|memo| memo.borrow().get(&bucket).cloned());
        if let Some(key) = candidates
            .into_iter()
            .flatten()
            .find(|key| key.matches_native(term))
        {
            return key;
        }
        let key = ScalarStorageKey::native(term);
        NUMERIC_WORD_KEYS.with(|memo| {
            let mut memo = memo.borrow_mut();
            if memo.len() >= DECIDE_MEMO_LIMIT {
                memo.clear();
            }
            memo.entry(bucket).or_default().push(key.clone());
        });
        key
    }
}

impl Ord for NumericWordKey {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        use NumericWordKey::*;
        use std::cmp::Ordering;

        match (self, other) {
            (Shared(left), Shared(right)) => left.cmp(right),
            (Shared(_), _) => Ordering::Less,
            (_, Shared(_)) => Ordering::Greater,
            (Atom(left), Atom(right)) => left.cmp(right),
            (Compound(left), Compound(right)) => left.cmp(right),
            // A read and a count are atoms but follow several compound
            // variants in the written order used for indexed candidates.
            (Atom(atom), Compound(word)) => word.cmp_atom(atom).reverse(),
            (Compound(word), Atom(atom)) => word.cmp_atom(atom),
        }
    }
}

impl PartialOrd for NumericWordKey {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

#[derive(Debug, Eq, PartialEq, Hash)]
enum SignedIntervalOperandKey {
    Written(NumericWordKey),
    Shared(crate::kernel::KernelTerm),
}

#[cfg(test)]
thread_local! {
    /// Facts whose whole execution-variable ceiling was taken.
    static WHOLE_CEILING_FACTS: Cell<usize> = const { Cell::new(0) };
    static CONDITION_IMPLICATION_ANTECEDENT_CHECKS: Cell<usize> = const { Cell::new(0) };
    static MEMORY_SEPARATION_CANDIDATE_CHECKS: Cell<usize> = const { Cell::new(0) };
    static MEMORY_SEPARATION_RECURSIVE_CANDIDATE_CHECKS: Cell<usize> = const { Cell::new(0) };
    static BITVECTOR_EQUALITY_INDEX_FACT_VISITS: Cell<usize> = const { Cell::new(0) };
    static EXACT_CONSTANT_FACT_VISITS: Cell<usize> = const { Cell::new(0) };
    static CONDITION_FACT_VISITS: Cell<usize> = const { Cell::new(0) };
}

/// Counts one condition fact examined by a condition-fact query
/// (`has_condition_fact`, `exact_ordering_modulo_canonical_atoms`, the
/// symbolic pointer-equality hop), for the scaling regressions.
#[inline]
pub(in crate::kernel) fn count_condition_fact_visit() {
    #[cfg(test)]
    CONDITION_FACT_VISITS.with(|visits| visits.set(visits.get() + 1));
}
use std::cell::{Cell, RefCell};

pub(in crate::kernel) mod checked_order_bounds;
pub(in crate::kernel) mod checked_scalar_facts;
mod condition_reasoning;
pub(super) mod contradiction_endpoints;
pub(in crate::kernel) mod contradictions;
pub(in crate::kernel) mod exact_propagation;
pub(in crate::kernel) mod observation_comparisons;
pub(in crate::kernel) mod retained_order_bounds;
pub(in crate::kernel) mod shared_condition_variables;
pub(in crate::kernel) mod variable_chains;
use super::equality_graph::EqualityGraph;
#[cfg(test)]
use super::machine_integer::comparison::native_comparison_of_integer_observation;
#[cfg(test)]
use super::machine_integer::comparison::native_comparison_through_integer_operations;
#[cfg(test)]
use super::machine_integer::definedness::{
    definedness_of_integer_bound, integer_bounds_of_definedness,
};
pub(in crate::kernel) use condition_reasoning::cancel_common_offset_addends;

pub(in crate::kernel) use condition_reasoning::narrowed_cast_identity;
pub(in crate::kernel) use condition_reasoning::order_view_at_format;

mod separation_classes;
pub(in crate::kernel) use separation_classes::SeparatedAddressIndex;

mod memory_reasoning;
#[cfg(test)]
pub(in crate::kernel) use memory_reasoning::additive_base_spellings;
pub(crate) use memory_reasoning::arm_frame_composite_definitions;
pub(crate) use memory_reasoning::entry_loadability_read_range;
pub(in crate::kernel) use memory_reasoning::parameter_alias_bucket;
pub(in crate::kernel) use memory_reasoning::parameter_partition_root;
pub(in crate::kernel) use memory_reasoning::parameter_partition_variable;
pub(in crate::kernel) use memory_reasoning::read_candidate_byte_width;
pub(in crate::kernel) use memory_reasoning::signed_byte_sum_is_nonwrapping_views;
pub(in crate::kernel) use memory_reasoning::{
    AccessExtent, access_extent_of_type, access_extent_of_value,
};
pub(in crate::kernel) use memory_reasoning::{
    frame_composite_definitions, owned_instances_naming_access_base,
};
pub(crate) mod proposition_reasoning;

pub(crate) use proposition_reasoning::finite_forall_goal_instances;

/// An equation records its producer's Boolean operand for partner lookup.
#[derive(Clone, Debug)]
pub(super) struct BoolEquationOperand(KernelTerm);

impl BoolEquationOperand {
    fn pair(source: &StoredConditionTerm) -> Option<[Self; 2]> {
        let KernelTermNode::BoolEqual { arguments } = source.root()?.node() else {
            return None;
        };
        Some(arguments.clone().map(Self))
    }

    fn view(&self) -> crate::kernel::BooleanOperandView<'_> {
        crate::kernel::BooleanOperandView::Shared(&self.0)
    }
}

impl Ord for BoolEquationOperand {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.view().cmp_written(other.view())
    }
}
impl PartialOrd for BoolEquationOperand {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl PartialEq for BoolEquationOperand {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other).is_eq()
    }
}
impl Eq for BoolEquationOperand {}

/// How a structural walk compares two load atoms. The walk itself is exact —
/// it only ever descends through matching constructors — so the whole
/// relation is only as strong as the load-atom rule plugged in here. Registered
/// names are offered before their raw origin states, allowing an explicit
/// named-load equality to supply authority without discarding those identities.
pub(in crate::kernel) type LoadAtomsMatch<'a> =
    &'a dyn Fn(&OldMachineTerm, &OldMachineTerm) -> bool;

pub(in crate::kernel) fn pointers_equal_with_load_atoms(
    left: &Address,
    right: &Address,
    loads_match: LoadAtomsMatch<'_>,
) -> bool {
    address_bases_equal_with_load_atoms(&left.base, &right.base, loads_match)
        && offsets_equal_with_load_atoms(&left.offset, &right.offset, loads_match)
}

fn address_bases_equal_with_load_atoms(
    left: &AddressBase,
    right: &AddressBase,
    loads_match: LoadAtomsMatch<'_>,
) -> bool {
    left == right
        || match (left, right) {
            // The rule compares integer reads; a pointer load reaches it
            // through the one legacy bridge (`legacy_pointer_word_read`).
            (AddressBase::Load(a), AddressBase::Load(b)) => loads_match(
                &crate::kernel::legacy_pointer_word_read(a),
                &crate::kernel::legacy_pointer_word_read(b),
            ),
            (AddressBase::Symbolic(_), AddressBase::Symbolic(_)) => {
                let base =
                    |block: &AddressBase| Address::new(block.clone(), AddressOffset::constant(0));
                let (Some(first), Some(second)) = (
                    super::equality_graph::logical_pointer_read_term(&base(left)),
                    super::equality_graph::logical_pointer_read_term(&base(right)),
                ) else {
                    return false;
                };
                terms_equal_with_load_atoms(&first, &second, loads_match)
            }
            _ => false,
        }
}

fn offsets_equal_with_load_atoms(
    left: &AddressOffset,
    right: &AddressOffset,
    loads_match: LoadAtomsMatch<'_>,
) -> bool {
    match (left.view(), right.view()) {
        (OffsetView::Add(ll, lr), OffsetView::Add(rl, rr)) => {
            offsets_equal_with_load_atoms(ll, rl, loads_match)
                && offsets_equal_with_load_atoms(lr, rr, loads_match)
        }
        (
            OffsetView::Int32Scaled {
                index: left_value,
                byte_width: left_width,
            },
            OffsetView::Int32Scaled {
                index: right_value,
                byte_width: right_width,
            },
        ) => {
            left_width == right_width
                && operands_equal_with_load_atoms(
                    MachineIntegerType::Int32,
                    left_value.operand_view(),
                    right_value.operand_view(),
                    loads_match,
                )
        }
        _ => left == right,
    }
}

fn terms_equal_with_load_atoms(
    left: &OldMachineTerm,
    right: &OldMachineTerm,
    loads_match: LoadAtomsMatch<'_>,
) -> bool {
    // Original object classes guide decoding, not numeric address equality.
    // Compare the addresses through the same pointer/load-atom rule.
    if let (Some(left), Some(right)) = (left.address_pointer(), right.address_pointer()) {
        return pointers_equal_with_load_atoms(left, right, loads_match);
    }
    match (left, right) {
        (OldMachineTerm::MemoryLoad(_, _, _), OldMachineTerm::MemoryLoad(_, _, _)) => {
            loads_match(left, right)
        }
        (OldMachineTerm::RetainedVariable(variable), load @ OldMachineTerm::MemoryLoad(..)) => {
            let variable = variable.variable();
            crate::kernel::registered_load_origin_term_for_variable(variable)
                .is_some_and(|origin| loads_match(&origin, load))
        }
        (load @ OldMachineTerm::MemoryLoad(..), OldMachineTerm::RetainedVariable(variable)) => {
            let variable = variable.variable();
            crate::kernel::registered_load_origin_term_for_variable(variable)
                .is_some_and(|origin| loads_match(load, &origin))
        }
        // A registered load variable is a load atom too: the same cell named
        // at two states has two variables when the edge between them is
        // crossed only in context. Compare through the first-seen origin
        // states, which are DAG-connected; the canonical placeholder form
        // is unsuited to frame checks.
        (OldMachineTerm::RetainedVariable(a), OldMachineTerm::RetainedVariable(b))
            if a.variable() != b.variable()
                && crate::kernel::is_load_variable(a.variable())
                && crate::kernel::is_load_variable(b.variable()) =>
        {
            let a = a.variable();
            let b = b.variable();
            if loads_match(left, right) {
                return true;
            }
            match (
                crate::kernel::registered_load_origin_term_for_variable(a),
                crate::kernel::registered_load_origin_term_for_variable(b),
            ) {
                (Some(left), Some(right)) => loads_match(&left, &right),
                _ => false,
            }
        }
        (
            OldMachineTerm::If {
                condition: left_condition,
                then_term: left_then,
                else_term: left_else,
            },
            OldMachineTerm::If {
                condition: right_condition,
                then_term: right_then,
                else_term: right_else,
            },
        ) => {
            boolean_operands_equal_with_load_atoms(
                left_condition.producer_view(),
                right_condition.producer_view(),
                loads_match,
            ) && terms_equal_with_load_atoms(left_then, right_then, loads_match)
                && terms_equal_with_load_atoms(left_else, right_else, loads_match)
        }
        _ => {
            if let (Some((left_operator, ll, lr)), Some((right_operator, rl, rr))) =
                (left.as_binary(), right.as_binary())
            {
                left_operator == right_operator
                    && terms_equal_with_load_atoms(ll, rl, loads_match)
                    && terms_equal_with_load_atoms(lr, rr, loads_match)
            } else if let (Some((left_operator, left_value)), Some((right_operator, right_value))) =
                (left.as_unary(), right.as_unary())
            {
                left_operator == right_operator
                    && terms_equal_with_load_atoms(left_value, right_value, loads_match)
            } else {
                left == right
            }
        }
    }
}

/// Adapt only a selected leaf for the existing load-atom authority. Never
/// export a surrounding shared expression or open a read's state.
fn operand_load_leaf(operand: crate::kernel::MachineOperandView<'_>) -> Option<OldMachineTerm> {
    use crate::kernel::MachineOperandView as V;
    if let Some(variable) = operand.variable() {
        return Some(OldMachineTerm::var(*variable));
    }
    match operand {
        V::Shared(term) => term.machine_read_leaf().cloned().or_else(|| {
            let read @ OldMachineTerm::MemoryLoad(..) = term.retained_machine_input()? else {
                return None;
            };
            Some(read.clone())
        }),
        V::Old(term @ OldMachineTerm::MemoryLoad(..)) => Some(term.clone()),
        _ => None,
    }
}

/// Compare retained arithmetic without exporting it. Shared/shared syntax
/// correspondence is cached independently of the load registry; every selected
/// read/variable leaf pair is checked against the caller's current load authority.
fn operands_equal_with_load_atoms(
    format: MachineIntegerType,
    left: crate::kernel::MachineOperandView<'_>,
    right: crate::kernel::MachineOperandView<'_>,
    loads_match: LoadAtomsMatch<'_>,
) -> bool {
    use crate::kernel::MachineOperandView as V;
    if let (V::Old(left), V::Old(right)) = (left, right) {
        return terms_equal_with_load_atoms(left, right, loads_match);
    }
    // Comparing two selected atoms needs no DAG correspondence summary.
    // Resolve registered load authority in this query, just as native atoms do.
    if let (Some(a), Some(b)) = (operand_load_leaf(left), operand_load_leaf(right)) {
        return terms_equal_with_load_atoms(&a, &b, loads_match);
    }
    if let (V::Shared(left), V::Shared(right)) = (left, right) {
        return crate::kernel::shared_condition_operand_leaf_pairs(format, left, right)
            .is_some_and(|pairs| {
                pairs.values().all(|(a, b)| {
                    if a.ty() == &crate::kernel::KernelType::Bool {
                        return boolean_operands_equal_with_load_atoms(
                            crate::kernel::BooleanOperandView::Shared(a),
                            crate::kernel::BooleanOperandView::Shared(b),
                            loads_match,
                        );
                    }
                    terms_equal_with_load_atoms(
                        &operand_load_leaf(V::Shared(a)).expect("selected leaf"),
                        &operand_load_leaf(V::Shared(b)).expect("selected leaf"),
                        loads_match,
                    )
                })
            });
    }
    let mut pending = vec![(format, left, right)];
    while let Some((format, left, right)) = pending.pop() {
        crate::instrumentation::record_deterministic_work(1);
        if let (V::Old(a), V::Old(b)) = (left, right) {
            if !terms_equal_with_load_atoms(a, b, loads_match) {
                return false;
            }
            continue;
        }
        if let (Some(a), Some(b)) = (operand_load_leaf(left), operand_load_leaf(right)) {
            if !terms_equal_with_load_atoms(&a, &b, loads_match) {
                return false;
            }
            continue;
        }
        if let (Some(a), Some(b)) = (left.literal(), right.literal()) {
            if !format
                .constant_from_term(&a)
                .zip(format.constant_from_term(&b))
                .is_some_and(|(a, b)| a.bits() == b.bits())
            {
                return false;
            }
            continue;
        }
        if let (Some((a, [al, ar])), Some((b, [bl, br]))) =
            (left.conditional_view(), right.conditional_view())
        {
            if !boolean_operands_equal_with_load_atoms(a, b, loads_match) {
                return false;
            }
            pending.extend([(format, al, bl), (format, ar, br)]);
            continue;
        }
        if let (Some((af, ao, [al, ar])), Some((bf, bo, [bl, br]))) =
            (left.binary(), right.binary())
        {
            if af != bf || ao != bo {
                return false;
            }
            pending.extend([(af, al, bl), (af, ar, br)]);
        } else if let (Some((af, ao, a)), Some((bf, bo, b))) = (left.unary(), right.unary()) {
            if af != bf || ao != bo {
                return false;
            }
            pending.push((af, a, b));
        } else if let (Some((ae, af, at, a)), Some((be, bf, bt, b))) = (left.cast(), right.cast()) {
            if ae != be || af != bf || at != bt {
                return false;
            }
            pending.push((af, a, b));
        } else {
            return false;
        }
    }
    true
}

fn comparison_views_equal_with_load_atoms(
    left: crate::kernel::machine_integer::comparison::StructuralComparisonView<'_>,
    right: crate::kernel::machine_integer::comparison::StructuralComparisonView<'_>,
    loads_match: LoadAtomsMatch<'_>,
) -> bool {
    use crate::kernel::machine_integer::comparison::{FactOperand, fact_operand_identity};
    if left.relation != right.relation || left.negated != right.negated {
        return false;
    }
    let (lf, [ll, lr]) = fact_operand_identity(
        left.format,
        left.relation,
        left.operands.each_ref().map(|v| v.operand_view()),
    );
    let (rf, [rl, rr]) = fact_operand_identity(
        right.format,
        right.relation,
        right.operands.each_ref().map(|v| v.operand_view()),
    );
    if lf != rf {
        return false;
    }
    let same = |a, b| match (a, b) {
        (FactOperand::Term(a), FactOperand::Term(b)) => {
            operands_equal_with_load_atoms(lf, a, b, loads_match)
        }
        (FactOperand::Value(a), FactOperand::Value(b)) => a == b,
        (FactOperand::Value(value), FactOperand::Term(term))
        | (FactOperand::Term(term), FactOperand::Value(value)) => {
            term.literal()
                .and_then(|term| lf.constant_from_term(&term))
                .and_then(|constant| constant.to_i128())
                == Some(value)
        }
    };
    same(ll, rl) && same(lr, rr)
}

/// Common comparison operands retain their DAGs. Composite and opaque guards
/// keep the native reader's exact equality/refusal policy.
pub(in crate::kernel) fn boolean_operands_equal_with_load_atoms(
    left: crate::kernel::BooleanOperandView<'_>,
    right: crate::kernel::BooleanOperandView<'_>,
    loads_match: LoadAtomsMatch<'_>,
) -> bool {
    use crate::kernel::machine_integer::comparison::structural_boolean_comparison_view;
    // Native conditions accept exact equality before asking load authority.
    // Reuse the immutable machine syntax memo so repeated growing guards do
    // not rewalk their shared arithmetic prefixes for this preliminary check.
    let exact = left.syntax_equal_by(right, |a, b| match (a, b) {
        (
            crate::kernel::MachineOperandView::Shared(a),
            crate::kernel::MachineOperandView::Shared(b),
        ) => crate::kernel::shared_machine_syntax_equal(a, b),
        _ => crate::kernel::machine_operand_syntax_cmp(a, b).is_eq(),
    });
    if exact {
        return true;
    }
    // Composite guards permit exact equality only. Do not recursively apply
    // permissive load authority to their children.
    if left.constant().is_some()
        || right.constant().is_some()
        || left.is_bool_value_form()
        || right.is_bool_value_form()
    {
        return false;
    }
    if let (Some(left), Some(right)) = (
        structural_boolean_comparison_view(left),
        structural_boolean_comparison_view(right),
    ) {
        return comparison_views_equal_with_load_atoms(left, right, loads_match);
    }
    if left.is_integer_comparison() || right.is_integer_comparison() {
        // An exact Integer comparison without two matching machine readings
        // has no load-atom transport rule beyond the syntax check above.
        return false;
    }
    match (left.overflow(), right.overflow()) {
        (Some((af, ao, a)), Some((bf, bo, b))) => {
            return af == bf
                && ao == bo
                && a.into_iter()
                    .zip(b)
                    .all(|(a, b)| operands_equal_with_load_atoms(af, a, b, loads_match));
        }
        (None, None) => {}
        _ => return false,
    }
    match (left.pointer_offsets(), right.pointer_offsets()) {
        (Some(a), Some(b)) => {
            return a.iter().zip(&b).all(|(a, b)| {
                pointer_checks::shared_offsets_equal_with_load_atoms(a, b, loads_match)
            });
        }
        (None, None) => {}
        _ => return false,
    }
    match (left.pointer_addresses(), right.pointer_addresses()) {
        (Some(a), Some(b)) => {
            return a.iter().zip(&b).all(|(a, b)| {
                pointer_checks::shared_addresses_equal_with_load_atoms(a, b, loads_match)
            });
        }
        (None, None) => {}
        _ => return false,
    }
    match (
        left.written_algebraic_equality(),
        right.written_algebraic_equality(),
    ) {
        (Some(a), Some(b)) => {
            return a
                .into_iter()
                .zip(b)
                .all(|(a, b)| algebraic_terms_equal_with_load_atoms(a, b, loads_match));
        }
        (None, None) => {}
        _ => return false,
    }
    // Pointer values and floating predicates require the exact equality checked above.
    false
}

/// Exact structural condition equality with load atoms compared by
/// `loads_match`. Only matching constructors recurse and everything else
/// falls back to `==`, so two structurally different conditions never match
/// however permissive `loads_match` is.
pub(in crate::kernel) fn conditions_equal_with_load_atoms(
    left: &StoredConditionTerm,
    right: &StoredConditionTerm,
    loads_match: LoadAtomsMatch<'_>,
) -> bool {
    if left == right {
        return true;
    }
    let (left, right) = (left.operand_view(), right.operand_view());
    if let (Some([a, b]), Some([c, d])) = (
        left.written_offset_operands(),
        right.written_offset_operands(),
    ) {
        return offsets_equal_with_load_atoms(a, c, loads_match)
            && offsets_equal_with_load_atoms(b, d, loads_match);
    }
    if let (Some([a, b]), Some([c, d])) = (
        left.written_address_operands(),
        right.written_address_operands(),
    ) {
        return pointers_equal_with_load_atoms(a, c, loads_match)
            && pointers_equal_with_load_atoms(b, d, loads_match);
    }
    false
}

/// Exact structural algebraic equality with each load of an abstract value
/// compared by `loads_match` on its scalar carrier: the value an address
/// holds is the same in two states when its bytes are.
fn algebraic_terms_equal_with_load_atoms(
    left: &AlgebraicTerm,
    right: &AlgebraicTerm,
    loads_match: LoadAtomsMatch<'_>,
) -> bool {
    if left == right {
        return true;
    }
    if left.algebraic_type != right.algebraic_type {
        return false;
    }
    let values = |left: &AlgebraicValue, right: &AlgebraicValue| match (left, right) {
        (
            AlgebraicValue::Program(ProgramValue::Parameter(left)),
            AlgebraicValue::Program(ProgramValue::Parameter(right)),
        ) => algebraic_terms_equal_with_load_atoms(left, right, loads_match),
        (AlgebraicValue::Algebraic(left), AlgebraicValue::Algebraic(right)) => {
            algebraic_terms_equal_with_load_atoms(left, right, loads_match)
        }
        _ => left == right,
    };
    match (&left.node, &right.node) {
        (
            AlgebraicTermNode::MemoryLoad {
                point: left_memory,
                pointer: left_pointer,
            },
            AlgebraicTermNode::MemoryLoad {
                point: right_memory,
                pointer: right_pointer,
            },
        ) => loads_match(
            &AlgebraicTermNode::memory_load_carrier(
                left_memory,
                left_pointer,
                &left.algebraic_type,
            ),
            &AlgebraicTermNode::memory_load_carrier(
                right_memory,
                right_pointer,
                &right.algebraic_type,
            ),
        ),
        (
            AlgebraicTermNode::Constructor {
                variant: left_variant,
                fields: left_fields,
            },
            AlgebraicTermNode::Constructor {
                variant: right_variant,
                fields: right_fields,
            },
        ) => {
            left_variant == right_variant
                && left_fields.len() == right_fields.len()
                && left_fields
                    .iter()
                    .zip(right_fields)
                    .all(|(left, right)| values(left, right))
        }
        _ => false,
    }
}

/// Compares two load atoms by their pointers alone, ignoring which memory
/// state each carries.
///
/// NOT sound as an equality on its own: two loads of one pointer in
/// different states hold different values whenever a write between the
/// states reached that pointer. It exists only as a cheap prefilter that
/// discards hopeless candidates before a proving comparison runs, and every
/// caller must decide the surviving pairs with a real check.
fn load_atoms_equal_ignoring_memories(left: &OldMachineTerm, right: &OldMachineTerm) -> bool {
    match (left, right) {
        (
            OldMachineTerm::MemoryLoad(_, left_pointer, left_kind),
            OldMachineTerm::MemoryLoad(_, right_pointer, right_kind),
        ) => {
            left_kind == right_kind && pointers_equal_ignoring_memories(left_pointer, right_pointer)
        }
        _ => left == right,
    }
}

/// Structural pointer equality that treats two loads of one location as
/// equal regardless of which memory state each form carries. Cheap:
/// no proving, no canonicalization.
pub(crate) fn pointers_equal_ignoring_memories(left: &Address, right: &Address) -> bool {
    pointers_equal_with_load_atoms(left, right, &load_atoms_equal_ignoring_memories)
}

/// The address of a memory range's first element, when the range provably
/// has one.
///
/// This anchor is what makes a separation say something about two pointers:
/// each range holds the element at its own anchor, so two separated ranges
/// cannot have the same anchor. A range that may be empty holds nothing and
/// states nothing about its anchor, so both endpoints must be constants that
/// settle that here, with no reasoning and no wrap-around question.
///
/// The anchor is computed the way any element address is, which also
/// normalizes a range that a composition re-expressed against another
/// object's base back to the address the pointer itself carries.
/// The kind and canonical sides a condition fact is filed under in
/// `condition_facts_by_sides`, or `None` for a kind
/// `PureFactContext::condition_matches` relates only to itself.
pub(in crate::kernel) fn condition_match_key(
    condition: &StoredConditionTerm,
) -> Option<crate::kernel::primitives::ConditionMatchKey> {
    condition_match_key_for_view(condition.into())
}

fn condition_match_key_for_view(
    condition: BooleanOperandView<'_>,
) -> Option<crate::kernel::primitives::ConditionMatchKey> {
    use crate::kernel::primitives::ConditionMatchKey;
    if let Some((format, relation, operands)) = condition.comparison() {
        return machine_comparison_match_key(format, relation, operands);
    }
    let [left, right] = condition.written_offset_operands()?;
    let left = crate::kernel::eval::canonical_offset_term(left);
    let right = crate::kernel::eval::canonical_offset_term(right);
    Some(if left <= right {
        ConditionMatchKey::OffsetEqual(left, right)
    } else {
        ConditionMatchKey::OffsetEqual(right, left)
    })
}

/// Shallow word equality with one opaque match operand and one written
/// literal. The result gives the match root in either written orientation.
pub(in crate::kernel) fn literal_machine_match_operand<'a>(
    format: MachineIntegerType,
    relation: CompareRelation,
    operands: [MachineOperandView<'a>; 2],
) -> Option<&'a crate::kernel::KernelMatch> {
    if relation != CompareRelation::Equal {
        return None;
    }
    machine_match_with_literal(format, operands)
}

fn machine_match_with_literal<'a>(
    format: MachineIntegerType,
    [left, right]: [MachineOperandView<'a>; 2],
) -> Option<&'a crate::kernel::KernelMatch> {
    for (matched, literal) in [(left, right), (right, left)] {
        if let MachineOperandView::Shared(root) = matched
            && let KernelTermNode::Match(matched) = root.node()
            && match format.format().bits() {
                32 => literal.written_word32().is_some(),
                64 => literal
                    .written_literal_bits()
                    .is_some_and(|(carrier, _)| carrier.format().bits() == 64),
                _ => false,
            }
        {
            return Some(matched);
        }
    }
    None
}

fn is_opaque_machine_match_comparison(
    format: MachineIntegerType,
    relation: CompareRelation,
    operands: [MachineOperandView<'_>; 2],
) -> bool {
    (relation == CompareRelation::Equal || format == MachineIntegerType::Int32)
        && machine_match_with_literal(format, operands).is_some()
}

pub(in crate::kernel) fn is_unsigned_match_lower_bound(
    format: MachineIntegerType,
    relation: CompareRelation,
    operands: [MachineOperandView<'_>; 2],
    value: bool,
) -> bool {
    use crate::kernel::machine_integer::{Relation, comparison::directed_machine_comparison};

    if !matches!(
        format,
        MachineIntegerType::UInt32 | MachineIntegerType::UInt64
    ) {
        return false;
    }
    let (relation, [minimum, term]) = directed_machine_comparison(relation, operands, value);
    matches!(relation, Relation::Less | Relation::LessEqual)
        && matches!(term, MachineOperandView::Shared(root) if matches!(root.node(), KernelTermNode::Match(_)))
        && if format == MachineIntegerType::UInt32 {
            minimum.written_word32().is_some()
        } else {
            matches!(
                minimum.written_literal_bits(),
                Some((MachineIntegerType::UInt64, _))
            )
        }
}

fn is_unsigned_match_bound_without_signed_range(
    format: MachineIntegerType,
    relation: CompareRelation,
    operands: [MachineOperandView<'_>; 2],
    value: bool,
) -> bool {
    use crate::kernel::machine_integer::{Relation, comparison::directed_machine_comparison};

    if is_unsigned_match_lower_bound(format, relation, operands, value) {
        return true;
    }
    if format != MachineIntegerType::UInt32 {
        return false;
    }
    let (relation, [term, maximum]) = directed_machine_comparison(relation, operands, value);
    let sign_bit = 1u32 << 31;
    // A strict bound at the sign bit still implies the signed range. A bound
    // that admits the sign bit cannot supply that projection.
    matches!(term, MachineOperandView::Shared(root) if matches!(root.node(), KernelTermNode::Match(_)))
        && maximum
            .written_word32()
            .is_some_and(|maximum| match relation {
                Relation::Less => maximum > sign_bit,
                Relation::LessEqual => maximum >= sign_bit,
                _ => false,
            })
}

fn machine_comparison_match_key(
    format: MachineIntegerType,
    relation: CompareRelation,
    operands: [MachineOperandView<'_>; 2],
) -> Option<crate::kernel::primitives::ConditionMatchKey> {
    if format.format().bits() > 32 {
        return None;
    }
    if format.format().bits() == 32 {
        return Some(word_comparison_match_key_views(format, relation, operands));
    }
    let written = operands.map(MachineOperandView::written_predicate_operand);
    let [left, right] = written.each_ref().map(|operand| operand.as_ref());
    // Narrow comparisons and the signed order of their widened operands
    // use the same bucket (K8). Apply the written widening constructor so
    // a folded result has no word comparison key.
    let widened = crate::kernel::machine_integer::comparison::widen_written_narrow_comparison(
        format,
        relation,
        [left, right],
    );
    let (format, relation, operands) = widened.producer_view().comparison()?;
    let [left, right] = operands.map(MachineOperandView::written_predicate_operand);
    Some(word_comparison_match_key(format, relation, &left, &right))
}

fn overflow_condition_match_key(
    format: MachineIntegerType,
    operation: OverflowOperation,
    operands: [MachineOperandView<'_>; 2],
) -> Option<crate::kernel::primitives::ConditionMatchKey> {
    use crate::kernel::primitives::ConditionMatchKey;
    if format != MachineIntegerType::Int32 || operation != OverflowOperation::Add {
        return None;
    }
    let mut sides = operands.map(|operand| {
        condition_side_word_key(&crate::kernel::eval::canonical_term(
            &operand.written_predicate_operand(),
        ))
    });
    sides.sort();
    Some(ConditionMatchKey::OverflowAdd(sides))
}

fn word_comparison_match_key(
    format: MachineIntegerType,
    relation: CompareRelation,
    left: &OldMachineTerm,
    right: &OldMachineTerm,
) -> crate::kernel::primitives::ConditionMatchKey {
    word_comparison_match_key_views(format, relation, [left, right].map(MachineOperandView::Old))
}

fn word_comparison_match_key_views(
    format: MachineIntegerType,
    relation: CompareRelation,
    operands: [MachineOperandView<'_>; 2],
) -> crate::kernel::primitives::ConditionMatchKey {
    use crate::kernel::primitives::ConditionMatchKey;
    let equality = relation == CompareRelation::Equal;
    let [left, right] = operands.map(|operand| {
        // Canonicalization leaves a machine match intact. Its retained storage
        // key already names the same scrutinee, bindings, and written bodies.
        if let MachineOperandView::Shared(root) = operand
            && matches!(root.node(), KernelTermNode::Match(_))
        {
            return NumericWordKey::Compound(root.scalar_storage_key());
        }
        let word = operand.written_predicate_operand();
        if equality {
            let canonical = crate::kernel::eval::canonical_term(word.sign_cast32_bits());
            condition_side_word_key(&canonical.constant_word32())
        } else {
            condition_side_word_key(&crate::kernel::eval::canonical_term(&word))
        }
    });
    let (strict, sides) = match relation {
        CompareRelation::LessThan => (true, [left, right]),
        CompareRelation::LessEqual => (false, [left, right]),
        CompareRelation::GreaterThan => (true, [right, left]),
        CompareRelation::GreaterEqual => (false, [right, left]),
        CompareRelation::Equal => {
            let mut sides = [left, right];
            sides.sort();
            return ConditionMatchKey::Equal(sides);
        }
    };
    if format == MachineIntegerType::UInt32 {
        ConditionMatchKey::UnsignedOrder(strict, sides)
    } else {
        ConditionMatchKey::Order(strict, sides)
    }
}

fn condition_side_word_key(word: &OldMachineTerm) -> NumericWordKey {
    // The comparison form leaves read-free arithmetic intact. Reuse its
    // exact imported syntax under one carrier so equality and order use
    // the same operand identity across signed and unsigned comparisons.
    let format = MachineIntegerType::Int32;
    if SharedMachineIntegerTerm::read_free_arithmetic_depth(word).is_some()
        && let Some(retained) = SharedMachineIntegerTerm::import_arithmetic(format, word)
        && let Some(root) = retained.shared_operand()
        && root.matches_native_arithmetic(word)
    {
        return NumericWordKey::Shared(
            crate::kernel::equality_graph::MachineAtom::from_numeric_operand(
                format,
                retained.operand_view(),
            ),
        );
    }
    NumericWordKey::written(word)
}

/// The key a `ResourceContains` fact is filed under: a memory range's base
/// block, or any other resource itself. `resource_contains_builtin` relates a
/// memory parent only to ranges over related addresses, and any other parent
/// only to itself.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(in crate::kernel) enum ResourceContainsKey {
    Block(AddressBase),
    Resource(Resource),
}

impl ResourceContainsKey {
    fn of(resource: &Resource) -> Self {
        match resource {
            Resource::Memory(range) => Self::Block(range.base().base.clone()),
            other => Self::Resource(other.clone()),
        }
    }
}

pub(in crate::kernel) fn memory_range_anchor(range: &MemoryRange) -> Option<AddressOffset> {
    let (Some(start), Some(end)) = (range.constant_start(), range.constant_end()) else {
        return None;
    };
    (range.element_width() > 0 && (start as i32) < (end as i32))
        .then(|| range.start_pointer().offset.clone())
}

pub(super) fn resources_equal_ignoring_memories(left: &Resource, right: &Resource) -> bool {
    let values_match = |left: &ProgramValue, right: &ProgramValue| match (left, right) {
        (ProgramValue::Int32(left), ProgramValue::Int32(right))
        | (ProgramValue::UInt8(left), ProgramValue::UInt8(right)) => {
            terms_equal_with_load_atoms(left, right, &load_atoms_equal_ignoring_memories)
        }
        (ProgramValue::Int8(left), ProgramValue::Int8(right)) => {
            terms_equal_with_load_atoms(left, right, &load_atoms_equal_ignoring_memories)
        }
        (ProgramValue::Int16(left), ProgramValue::Int16(right))
        | (ProgramValue::UInt16(left), ProgramValue::UInt16(right)) => {
            terms_equal_with_load_atoms(left, right, &load_atoms_equal_ignoring_memories)
        }
        (ProgramValue::Pointer(left), ProgramValue::Pointer(right)) => {
            pointers_equal_ignoring_memories(left.address(), right.address())
        }
        _ => false,
    };
    match (left, right) {
        (Resource::Memory(left), Resource::Memory(right)) => {
            // The bounds are compared as terms, so ranges of one kind are
            // read alike; a wide range and an `Int32` one are not equal.
            let (left_start, left_end) = left.bound_terms();
            let (right_start, right_end) = right.bound_terms();
            left.element_width() == right.element_width()
                && left.wide_bounds().is_some() == right.wide_bounds().is_some()
                && terms_equal_with_load_atoms(
                    left_start,
                    right_start,
                    &load_atoms_equal_ignoring_memories,
                )
                && terms_equal_with_load_atoms(
                    left_end,
                    right_end,
                    &load_atoms_equal_ignoring_memories,
                )
                && pointers_equal_ignoring_memories(left.base(), right.base())
        }
        (
            Resource::Composite {
                name: left_name,
                arguments: left_arguments,
            },
            Resource::Composite {
                name: right_name,
                arguments: right_arguments,
            },
        )
        | (
            Resource::Token {
                name: left_name,
                arguments: left_arguments,
            },
            Resource::Token {
                name: right_name,
                arguments: right_arguments,
            },
        ) => {
            left_name == right_name
                && left_arguments.len() == right_arguments.len()
                && left_arguments
                    .iter()
                    .zip(right_arguments.iter())
                    .all(|(left, right)| match (left, right) {
                        (
                            crate::kernel::ResourceFieldValue::Program(left),
                            crate::kernel::ResourceFieldValue::Program(right),
                        ) => values_match(left, right),
                        _ => left == right,
                    })
        }
        _ => false,
    }
}

/// The equality-graph vertex key for a term is its canonical form, so a raw
/// load term and the load variable for it share one vertex: the graph
/// joins equal terms by construction rather than by per-query bridging.
/// The memory state and cell a load term reads, for a raw load or a
/// registered load variable.
pub(in crate::kernel) fn load_state_and_pointer<'a>(
    term: impl Into<MachineOperandView<'a>>,
) -> Option<(SymbolicMemory, Address, LoadKind)> {
    let read = crate::kernel::eval::scalar_read_observation(term.into())?;
    // Checking follows the recorded observation, even when structural version
    // selection retained an earlier representative state in the term.
    Some((
        read.origin
            .unwrap_or(read.point)
            .seen_memory()
            .memory()
            .clone(),
        read.pointer,
        read.kind,
    ))
}

pub(in crate::kernel) fn equality_graph_term_key(term: &OldMachineTerm) -> OldMachineTerm {
    crate::kernel::eval::canonical_term(term)
}

thread_local! {
    static SOLVE_FACT_CONDITIONS_IN_PROGRESS: RefCell<BTreeSet<(StoredConditionTerm, bool)>> =
        const { RefCell::new(BTreeSet::new()) };
    static CONDITION_DECISIONS_IN_PROGRESS: RefCell<BTreeSet<(Option<MachineIntegerType>, ConditionDecisionKey)>> =
        const { RefCell::new(BTreeSet::new()) };
    static CONSULTED_PREMISES_STACK: RefCell<Vec<ConsultedPremisesFrame>> =
        const { RefCell::new(Vec::new()) };
    static RECORDING_CONSULTED_PREMISES: Cell<bool> = const { Cell::new(false) };
    static CAPTURING_IMPLICIT_CONSULTED_PREMISES: Cell<usize> = const { Cell::new(0) };
}

#[derive(Default)]
struct ConsultedPremisesFrame {
    premises: BTreeSet<Proposition>,
    queries: BTreeSet<Proposition>,
}

struct ConsultedPremisesCollectionGuard {
    active: bool,
}

impl ConsultedPremisesCollectionGuard {
    fn start() -> Self {
        CONSULTED_PREMISES_STACK.with(|stack| {
            stack.borrow_mut().push(ConsultedPremisesFrame::default());
        });
        Self { active: true }
    }

    fn finish(mut self) -> BTreeSet<Proposition> {
        let frame = CONSULTED_PREMISES_STACK.with(|stack| {
            stack
                .borrow_mut()
                .pop()
                .expect("consulted-premise collection stack")
        });
        self.active = false;
        frame.premises
    }
}

impl Drop for ConsultedPremisesCollectionGuard {
    fn drop(&mut self) {
        if self.active {
            CONSULTED_PREMISES_STACK.with(|stack| {
                stack.borrow_mut().pop();
            });
        }
    }
}

struct ConsultedPremisesRecordingGuard;

impl ConsultedPremisesRecordingGuard {
    fn start() -> Self {
        RECORDING_CONSULTED_PREMISES.with(|recording| recording.set(true));
        Self
    }
}

impl Drop for ConsultedPremisesRecordingGuard {
    fn drop(&mut self) {
        RECORDING_CONSULTED_PREMISES.with(|recording| recording.set(false));
    }
}

/// Collects the exact premises consumed by successful reasoning
/// during `body`. This is certificate-planning metadata only: it does not
/// enter execution paths, theorems, obligations, or fresh-name budgets.
pub(crate) fn collect_consulted_premises<T>(body: impl FnOnce() -> T) -> (T, Vec<Proposition>) {
    let guard = ConsultedPremisesCollectionGuard::start();
    let result = body();
    let premises = guard.finish();
    (result, premises.into_iter().collect())
}

pub(crate) fn record_consulted_premises(assumptions: &PureFactContext, proposition: &Proposition) {
    if RECORDING_CONSULTED_PREMISES.with(Cell::get) {
        return;
    }
    let should_derive = CONSULTED_PREMISES_STACK.with(|stack| {
        let mut stack = stack.borrow_mut();
        let Some(active) = stack.last_mut() else {
            return false;
        };
        active.queries.insert(proposition.clone())
    });
    if !should_derive {
        return;
    }
    let _recording = ConsultedPremisesRecordingGuard::start();
    // Exact facts already identify their own certificate premise. The
    // general derivation builder used to fill in the rest, but it left the
    // kernel with the rest of the proposition search, and asking it for a
    // premise set would have conservatively attached its complete ambient
    // context anyway. Shared observations select their existing source from
    // the comparison or direct-bound index. A query with no selected exact
    // source contributes no premise here; certificate planning spells the step.
    let source = match proposition {
        Proposition::ConditionIs(condition, truth) => assumptions
            .condition_facts
            .stored_premise(condition, *truth)
            .or_else(|| {
                if assumptions.prop_facts.contains(proposition) {
                    return None;
                }
                let view = condition.producer_view();
                assumptions
                    .observation_comparisons
                    .source(view, *truth)
                    .cloned()
                    .or_else(|| {
                        assumptions
                            .checked_order_bounds
                            .exact_observation_source(view, *truth)
                    })
            }),
        _ => None,
    };
    let premises = if let Some(source) = source {
        vec![source]
    } else if assumptions.proves_exact(proposition) {
        vec![proposition.clone()]
    } else {
        Vec::new()
    };
    CONSULTED_PREMISES_STACK.with(|stack| {
        let mut stack = stack.borrow_mut();
        let Some(active) = stack.last_mut() else {
            return;
        };
        active.premises.extend(premises);
    });
}

pub(crate) fn capture_implicit_consulted_premises<T>(body: impl FnOnce() -> T) -> T {
    struct Guard;
    impl Drop for Guard {
        fn drop(&mut self) {
            CAPTURING_IMPLICIT_CONSULTED_PREMISES.with(|depth| depth.set(depth.get() - 1));
        }
    }

    CAPTURING_IMPLICIT_CONSULTED_PREMISES.with(|depth| depth.set(depth.get() + 1));
    let _guard = Guard;
    body()
}

pub(crate) fn record_implicit_consulted_premises(
    assumptions: &PureFactContext,
    proposition: &Proposition,
) {
    if CAPTURING_IMPLICIT_CONSULTED_PREMISES.with(|depth| depth.get() != 0) {
        record_consulted_premises(assumptions, proposition);
    }
}

/// Whether implicit consulted premises are being captured on this thread:
/// a rule that would skip a question whose answer records consulted premises must
/// ask it while this holds.
pub(crate) fn implicit_consulted_premises_capturing() -> bool {
    CAPTURING_IMPLICIT_CONSULTED_PREMISES.with(|depth| depth.get() != 0)
}

/// True while any condition decision is in progress on this thread. Deep
/// reasoning helpers use this to avoid re-entering `decide` from inside a
/// decision, which would cycle through order-fact matching and memory-load
/// resolution.
pub(super) fn inside_condition_decision() -> bool {
    CONDITION_DECISIONS_IN_PROGRESS.with(|in_progress| !in_progress.borrow().is_empty())
}

type StatedIndexMap = crate::persistent::PersistentMap<
    crate::kernel::proof::PropositionIdentityKey,
    crate::persistent::PersistentSet<Proposition>,
>;

fn adjust_stated_index(
    index: &StatedIndexMap,
    key: crate::kernel::proof::PropositionIdentityKey,
    proposition: &Proposition,
) -> StatedIndexMap {
    let bucket = index.get(&key).cloned().unwrap_or_default();
    index.with_inserted(key, bucket.with_value(proposition.clone()))
}

/// A context's index of stated propositions by alpha/load identity key.
///
/// A context starts `Deferred`: each fact change appends one node to a
/// persistent chain without computing a key. A query builds every unbuilt
/// node from the nearest built ancestor down and records each node's index
/// on it, so a sibling sharing the chain later builds only its own suffix:
/// every fact change is keyed at most once however many contexts derive from
/// it, and never when no context asks. Contexts rebuilt from scratch
/// (`retain`/`clear`) are `Built` and maintained eagerly, as before.
#[derive(Clone)]
pub(crate) enum StatedPropositionIndex {
    Built(StatedIndexMap),
    Deferred(std::sync::Arc<DeferredStatedIndexNode>),
}

impl Default for StatedPropositionIndex {
    fn default() -> Self {
        Self::deferred_empty()
    }
}

impl std::fmt::Debug for StatedPropositionIndex {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Built(index) => formatter.debug_tuple("Built").field(&index.len()).finish(),
            Self::Deferred(_) => formatter.write_str("Deferred"),
        }
    }
}

impl StatedPropositionIndex {
    fn deferred_empty() -> Self {
        Self::Deferred(std::sync::Arc::new(DeferredStatedIndexNode {
            parent: std::sync::Mutex::new(None),
            adjustment: None,
            built: std::sync::OnceLock::from(StatedIndexMap::default()),
        }))
    }

    #[cfg(test)]
    fn shares_storage_with(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Built(left), Self::Built(right)) => left.shares_root_with(right),
            (Self::Deferred(left), Self::Deferred(right)) => std::sync::Arc::ptr_eq(left, right),
            _ => false,
        }
    }
}

pub(crate) struct DeferredStatedIndexNode {
    /// The index this node's adjustment applies to, released once this node
    /// is built. The root has none and is built empty.
    parent: std::sync::Mutex<Option<std::sync::Arc<DeferredStatedIndexNode>>>,
    adjustment: Option<Proposition>,
    built: std::sync::OnceLock<StatedIndexMap>,
}

impl DeferredStatedIndexNode {
    fn parent(&self) -> Option<std::sync::Arc<DeferredStatedIndexNode>> {
        self.parent
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .clone()
    }

    /// Builds this node's index, and every unbuilt ancestor's, iteratively.
    /// `None` when a key walk stops at an exhausted budget: nothing partial is
    /// recorded.
    fn force(self: &std::sync::Arc<Self>) -> Option<&StatedIndexMap> {
        if let Some(index) = self.built.get() {
            return Some(index);
        }
        let mut unbuilt = vec![self.clone()];
        let mut index = loop {
            let parent = unbuilt
                .last()
                .and_then(|node| node.parent())
                .expect("an unbuilt node keeps its parent");
            match parent.built.get() {
                Some(index) => break index.clone(),
                None => unbuilt.push(parent),
            }
        };
        for node in unbuilt.iter().rev() {
            if let Some(proposition) = &node.adjustment {
                match crate::kernel::proof::proposition_identity_key(proposition) {
                    Some(key) => {
                        index = adjust_stated_index(&index, key, proposition);
                    }
                    None if crate::instrumentation::deadline_exceeded_with_work(0) => {
                        return None;
                    }
                    None => {}
                }
            }
            let _ = node.built.set(index.clone());
            // Built nodes answer from their own index; the history above them
            // is no longer needed by anything that holds this node.
            node.parent
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner)
                .take();
        }
        self.built.get()
    }
}

impl Drop for DeferredStatedIndexNode {
    /// Unlinks the chain iteratively, so dropping a context built from a
    /// long fact list cannot overflow the stack.
    fn drop(&mut self) {
        let mut parent = self
            .parent
            .get_mut()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .take();
        while let Some(node) = parent {
            match std::sync::Arc::try_unwrap(node) {
                Ok(mut node) => {
                    parent = node
                        .parent
                        .get_mut()
                        .unwrap_or_else(std::sync::PoisonError::into_inner)
                        .take();
                }
                Err(_) => break,
            }
        }
    }
}

thread_local! {
    // Fact-free queries share structural registration within a verification.
    // Never insert assumptions here; reset with all arena-dependent caches.
    static INTRINSIC_CONTEXT: RefCell<Option<std::rc::Rc<PureFactContext>>> =
        const { RefCell::new(None) };
    static INCOMPLETE_REASONING_EPOCH: Cell<u64> = const { Cell::new(0) };
    static DECIDE_MEMO: RefCell<std::collections::HashMap<(u64, ConditionDecisionKey), Option<bool>>> =
        RefCell::new(std::collections::HashMap::new());
    static ASSUMPTIONS_MEMO_IDS: RefCell<std::collections::HashMap<PureFactContext, u64>> =
        RefCell::new(std::collections::HashMap::new());
    static NEXT_ASSUMPTIONS_MEMO_ID: Cell<u64> = const { Cell::new(0) };
    static LOGICAL_READ_MEMO_IDS: RefCell<std::collections::HashMap<(u64, u64), u64>> =
        RefCell::new(std::collections::HashMap::new());
    static TRANSPORT_EQUAL_MEMO: RefCell<
        std::collections::HashMap<(u64, NumericWordKey, NumericWordKey), bool>,
    > = RefCell::new(std::collections::HashMap::new());
    static NUMERIC_WORD_KEYS: RefCell<
        crate::id_hash::U64Map<Vec<ScalarStorageKey>>,
    > = Default::default();
    static CONSTANT_NORMALIZATION_MEMO: RefCell<
        std::collections::HashMap<(u64, NumericWordKey), Option<i64>>,
    > = RefCell::new(std::collections::HashMap::new());
    static SIGNED_INTERVAL_MEMO: RefCell<
        std::collections::HashMap<(u64, SignedIntervalOperandKey), Option<(i64, i64)>>,
    > = RefCell::new(std::collections::HashMap::new());
    /// Keyed by `atomic_derivation_memo_key`: the premises, whether the
    /// query is for `close()`, and the DAG modes the derivation reads.
    static ATOMIC_DERIVATION_MEMO: RefCell<
        std::collections::HashMap<
            (u64, bool, bool, bool),
            std::collections::HashMap<Proposition, Option<AtomicPropositionDerivationEvidence>>,
        >,
    > = RefCell::new(std::collections::HashMap::new());
}

/// Empties this module's memo tables at a verification boundary (ids keep
/// counting, so a later entry cannot alias an old id).
pub(crate) fn clear_assumption_memos() {
    crate::kernel::equality_graph::EqualityGraph::clear_constant_query_memos();
    OPERAND_FINGERPRINTS.with(|memo| memo.borrow_mut().clear());
    INTRINSIC_CONTEXT.with(|context| *context.borrow_mut() = None);
    DECIDE_MEMO.with(|memo| memo.borrow_mut().clear());
    ASSUMPTIONS_MEMO_IDS.with(|ids| ids.borrow_mut().clear());
    LOGICAL_READ_MEMO_IDS.with(|ids| ids.borrow_mut().clear());
    TRANSPORT_EQUAL_MEMO.with(|memo| memo.borrow_mut().clear());
    NUMERIC_WORD_KEYS.with(|memo| memo.borrow_mut().clear());
    CONSTANT_NORMALIZATION_MEMO.with(|memo| memo.borrow_mut().clear());
    SIGNED_INTERVAL_MEMO.with(|memo| memo.borrow_mut().clear());
    ATOMIC_DERIVATION_MEMO.with(|memo| memo.borrow_mut().clear());
}

// The memo tables are bounded so a long verification cannot grow them without
// limit. Ids are drawn from a never-reset counter, so clearing the intern
// table cannot alias an old id to different contents.
const ASSUMPTIONS_MEMO_ID_LIMIT: usize = 20_000;
const DECIDE_MEMO_LIMIT: usize = 500_000;
const SIGNED_INTERVAL_MEMO_LIMIT: usize = 100_000;

/// Content-derived memo identity: equal fact sets share an id, and any
/// in-place mutation changes the contents and therefore the id, so a decision
/// memoized under an id can never be checked against different facts.
fn assumptions_memo_id(assumptions: &PureFactContext) -> u64 {
    ASSUMPTIONS_MEMO_IDS.with(|ids| {
        let mut ids = ids.borrow_mut();
        if let Some(id) = ids.get(assumptions) {
            return *id;
        }
        if ids.len() >= ASSUMPTIONS_MEMO_ID_LIMIT {
            ids.clear();
        }
        let id = NEXT_ASSUMPTIONS_MEMO_ID.with(|next| {
            let id = next.get();
            next.set(id + 1);
            id
        });
        // This table owns identity keys, never contexts used for planning.
        // Do not keep dependency indexes from every transient restricted
        // context alive until the next verification boundary. They are
        // excluded from PureFactContext equality and hashing.
        let mut key = assumptions.clone();
        key.equality_graph = assumptions.equality_graph.identity_only();
        key.atomic_connection_facts = crate::persistent::PersistentMap::default();
        key.fact_admission = Default::default();
        key.atomic_ground_facts = crate::kernel::fact_collections::ScanSet::default();
        key.atomic_quantified_facts = crate::kernel::fact_collections::ScanSet::default();
        key.explicit_memory_boundaries = Default::default();
        key.universals_by_conclusion = crate::persistent::PersistentMap::default();
        key.universal_equality_sources = Default::default();
        key.shared_condition_variables = Default::default();
        key.condition_facts_by_variable = crate::persistent::PersistentMap::default();
        key.state_condition_variable_base = crate::persistent::PersistentMap::default();
        key.state_condition_variable_changes = crate::persistent::PersistentMap::default();
        key.state_condition_variables = std::sync::Arc::new(std::sync::OnceLock::new());
        key.memory_load_condition_facts = crate::persistent::PersistentMap::default();
        // Lazy query caches may be populated *after* this clone is interned.
        // The identity table must not own their shared OnceLocks either.
        key.memory_loadable_shape_facts = crate::persistent::PersistentMap::default();
        ids.insert(key, id);
        id
    })
}

#[cfg(test)]
mod planning_index_memo_lifetime_tests {
    use super::*;

    #[test]
    fn memo_identity_does_not_retain_transient_indexes() {
        clear_assumption_memos();
        for size in [8u64, 16, 32, 64] {
            let mut context = PureFactContext::new();
            for index in 0..size {
                context = context.assume_proposition(Proposition::condition_is(
                    crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                        MachineIntegerType::Int32,
                        CompareRelation::Equal,
                        [
                            &OldMachineTerm::var(Variable(size * 1000 + index)),
                            &OldMachineTerm::constant(7),
                        ],
                    ),
                    true,
                ));
            }
            let cache = std::sync::Arc::downgrade(&context.state_condition_variables);
            let id = assumptions_memo_id(&context);
            // The identity key exists before the live context populates a
            // shared cache; dropping only already-built data is insufficient.
            assert_eq!(assumptions_memo_id(&context), id);
            let copy = context.clone();
            assert_eq!(assumptions_memo_id(&copy), id);
            drop(copy);
            drop(context);
            assert!(
                cache.upgrade().is_none(),
                "size {size}: memo identity retained planning state"
            );
        }
        clear_assumption_memos();
    }
}

/// The content-derived memo id of a fact set, never salted by a search
/// attempt: the identity [`crate::kernel::reasoning::with_closure_failure_memo`]
/// keys its negative answers by, so one closure's candidates share them.
pub(crate) fn unsalted_assumptions_memo_id(assumptions: &PureFactContext) -> u64 {
    memo_id_with_logical_reads(assumptions_memo_id(assumptions), assumptions)
}

/// Term registration or a checked read equality can turn an earlier miss into
/// a hit without adding a proposition. Namespace reasoning memos by their
/// generation; never scan or flush the ambient fact set.
fn memo_id_with_logical_reads(base: u64, assumptions: &PureFactContext) -> u64 {
    let generation = assumptions.equality_graph.logical_read_generation();
    if generation == 0 {
        return base;
    }
    LOGICAL_READ_MEMO_IDS.with(|ids| {
        let mut ids = ids.borrow_mut();
        if let Some(id) = ids.get(&(base, generation)) {
            return *id;
        }
        if ids.len() >= ASSUMPTIONS_MEMO_ID_LIMIT {
            ids.clear();
        }
        let id = NEXT_ASSUMPTIONS_MEMO_ID.with(|next| {
            let id = next.get();
            next.set(id + 1);
            id
        });
        ids.insert((base, generation), id);
        id
    })
}

/// Memo identity for the DAG-walk memo tables in api.rs: the ambient scope's
/// id when one is live (no hashing), the content-derived id otherwise.
pub(super) fn dag_memo_assumptions_id(assumptions: &PureFactContext) -> u64 {
    ambient_assumptions_memo_id(assumptions)
        .unwrap_or_else(|| apply_attempt_salt(unsalted_assumptions_memo_id(assumptions)))
}

thread_local! {
    static ASSUMPTIONS_ID_SCOPES: RefCell<Vec<(usize, u64)>> = const { RefCell::new(Vec::new()) };
}

/// Resolves the memo id for a fact set that is borrowed for the duration of
/// the returned guard, skipping the content hash when an enclosing scope
/// already resolved the same object.
///
/// The address comparison is sound because every recorded scope belongs to a
/// live borrow further up the stack: while such a borrow is alive its object
/// cannot be dropped, so an equal address is the same object with the same
/// contents.
pub(crate) struct PureFactContextIdScope {
    id: u64,
    pushed: bool,
}

impl PureFactContextIdScope {
    pub(crate) fn enter(assumptions: &PureFactContext) -> Self {
        if let Some(id) = ambient_assumptions_memo_id(assumptions) {
            return Self { id, pushed: false };
        }
        let address = assumptions as *const PureFactContext as usize;
        let id = assumptions_memo_id(assumptions);
        ASSUMPTIONS_ID_SCOPES.with(|scopes| scopes.borrow_mut().push((address, id)));
        Self {
            id: apply_attempt_salt(memo_id_with_logical_reads(id, assumptions)),
            pushed: true,
        }
    }
}

/// The memo id for this fact set if an enclosing [`PureFactContextIdScope`]
/// already resolved this same object, with no content hashing. Interior
/// reasoning helpers use this so only designated entry points ever pay the
/// hash; outside any scope they simply run unmemoized, as before memoization
/// existed.
pub(super) fn ambient_assumptions_memo_id(assumptions: &PureFactContext) -> Option<u64> {
    let address = assumptions as *const PureFactContext as usize;
    ASSUMPTIONS_ID_SCOPES.with(|scopes| {
        scopes
            .borrow()
            .iter()
            .rev()
            .find(|(scope_address, _)| *scope_address == address)
            .map(|(_, id)| apply_attempt_salt(memo_id_with_logical_reads(*id, assumptions)))
    })
}

impl Drop for PureFactContextIdScope {
    fn drop(&mut self) {
        if self.pushed {
            ASSUMPTIONS_ID_SCOPES.with(|scopes| {
                scopes.borrow_mut().pop();
            });
        }
    }
}

thread_local! {
    static ATTEMPT_SALT_STACK: RefCell<Vec<u64>> = const { RefCell::new(Vec::new()) };
    static NEXT_ATTEMPT_SALT: Cell<u64> = const { Cell::new(1) };
    static READS_AS_WRITTEN_DEPTH: Cell<u32> = const { Cell::new(0) };
}

/// Runs `body` with each read of a stored cell decided as written: a
/// decision does not replace the read by the value its version point stored
/// (`eval::comparison_form`). Lowering decides by this, since a read names
/// its version point, never the value a store left there
/// (`docs/internals/raise-lower-principle.md`). Memo ids are salted while it
/// is active, so these answers and the read-resolving ones never share an
/// entry.
pub(in crate::kernel) fn with_reads_as_written<T>(body: impl FnOnce() -> T) -> T {
    struct Depth;
    impl Drop for Depth {
        fn drop(&mut self) {
            READS_AS_WRITTEN_DEPTH.with(|depth| depth.set(depth.get() - 1));
        }
    }
    READS_AS_WRITTEN_DEPTH.with(|depth| depth.set(depth.get() + 1));
    let _depth = Depth;
    body()
}

/// Whether decisions currently keep reads as written ([`with_reads_as_written`]).
pub(super) fn reads_as_written() -> bool {
    READS_AS_WRITTEN_DEPTH.with(|depth| depth.get() > 0)
}

/// Runs one candidate search attempt whose memo footprint must not outlive a
/// discarded result. Every reasoning memo keys by an assumptions memo id;
/// inside an attempt those ids are salted with a fresh per-attempt value, so
/// entries the attempt writes land in a namespace no later lookup consults.
/// A discarded attempt therefore cannot perturb a later search's
/// order-sensitive selection by transporting answers computed under its own
/// budget. The trade is that attempts run memo-cold (they see none of the
/// ambient warmth and leave none behind, kept or discarded); `keep` exists
/// so callers state intent, and a kept attempt's semantic products are its
/// returned certificates, never its cache side effects.
pub(crate) fn with_search_attempt_rollback<T>(body: impl FnOnce() -> (T, bool)) -> T {
    let salt = NEXT_ATTEMPT_SALT.with(|next| {
        let salt = next.get();
        next.set(salt + 1);
        salt
    });
    ATTEMPT_SALT_STACK.with(|stack| stack.borrow_mut().push(salt));
    let (value, _keep) = body();
    ATTEMPT_SALT_STACK.with(|stack| {
        stack
            .borrow_mut()
            .pop()
            .expect("attempt salt frames are push/pop balanced");
    });
    value
}

/// The active attempt's memo-id salt, mixed into every assumptions memo id
/// so attempt-scoped entries stay invisible outside the attempt. Zero when
/// no attempt is active, preserving all ids exactly as before.
fn attempt_memo_salt() -> u64 {
    ATTEMPT_SALT_STACK.with(|stack| stack.borrow().last().copied().unwrap_or(0))
}

fn apply_attempt_salt(id: u64) -> u64 {
    // A fixed odd tag keeps reads-as-written answers in their own namespace.
    let salt = attempt_memo_salt() ^ if reads_as_written() { 0x5EAD_0F0D } else { 0 };
    if salt == 0 {
        id
    } else {
        // Multiply-xor folds the salt into the id without colliding with
        // unsalted ids drawn from the small dense counter space.
        id ^ salt.wrapping_mul(0x9E37_79B9_7F4A_7C15)
    }
}

/// Records an exact-query cycle cut or an observed verification limit.
/// Enclosing memo layers compare epochs to avoid retaining negative answers
/// produced by incomplete reasoning. Positive evidence remains valid.
pub(super) fn note_incomplete_reasoning() {
    INCOMPLETE_REASONING_EPOCH.with(|count| count.set(count.get() + 1));
}

/// Monotonic, thread-local epoch shared by all incomplete reasoning paths.
/// This is not a work budget and never limits a query.
pub(super) fn incomplete_reasoning_epoch() -> u64 {
    INCOMPLETE_REASONING_EPOCH.with(Cell::get)
}

/// Kernel checkpoint: retain the limit signal for enclosing negative memos.
/// The instrumentation checkpoint also checks deterministic tactic work and
/// retains diagnostics for the outer verification error boundary. Call it
/// exactly once so this wrapper does not change checkpoint work accounting.
pub(crate) fn reasoning_interrupted() -> bool {
    let interrupted = crate::instrumentation::deadline_exceeded();
    if interrupted {
        note_incomplete_reasoning();
    }
    interrupted
}

/// Whether the verification deadline has passed, noted as a truncation so
/// the memo layers do not cache an answer the deadline cut short. A solve
/// derivation has no step budget of its own: its decisions are memoized
/// per condition and cycle-cut, its recursion follows the proposition, and
/// its premise selection is bounded by the candidate facts, so its work is
/// bounded by the goal and the facts the goal names.
pub(crate) fn solve_reasoning_interrupted() -> bool {
    reasoning_interrupted()
}

/// Marks a condition whose fact-based solve proof is in progress. Proving a
/// condition from the proposition facts can decide other conditions, which
/// consult the facts again; a condition met again while its own proof is
/// in progress is a cycle through the facts and proves nothing on that
/// path. Distinct conditions nest freely, bounded by the conditions the
/// facts connect to the query.
struct SelectedFactReasoningGuard {
    key: (StoredConditionTerm, bool),
}

impl SelectedFactReasoningGuard {
    fn enter(condition: BooleanOperandView<'_>, value: bool) -> Option<Self> {
        let key = (condition.stored_field(), value);
        let entered = SOLVE_FACT_CONDITIONS_IN_PROGRESS
            .with(|conditions| conditions.borrow_mut().insert(key.clone()));
        if !entered {
            // Refusing the repeated query makes any enclosing negative
            // answer path-dependent, so it must not populate a memo.
            note_incomplete_reasoning();
            return None;
        }
        Some(Self { key })
    }
}

impl Drop for SelectedFactReasoningGuard {
    fn drop(&mut self) {
        SOLVE_FACT_CONDITIONS_IN_PROGRESS.with(|conditions| {
            conditions.borrow_mut().remove(&self.key);
        });
    }
}

/// A condition already being proved from the facts refuses re-entry, records
/// incomplete reasoning without unregistering the outer proof, and distinct
/// conditions nest.
#[cfg(test)]
#[test]
fn solve_fact_reasoning_guard_refuses_reentry_and_keeps_the_outer_proof() {
    let first = StoredConditionTerm::int32_equal(
        OldMachineTerm::var(Variable(7_400_000)),
        OldMachineTerm::constant(1),
    );
    let second = StoredConditionTerm::int32_equal(
        OldMachineTerm::var(Variable(7_400_001)),
        OldMachineTerm::constant(2),
    );
    let epoch_before = incomplete_reasoning_epoch();
    let outer = SelectedFactReasoningGuard::enter(first.producer_view(), true)
        .expect("the first proof registers");
    assert!(
        SelectedFactReasoningGuard::enter(first.producer_view(), true).is_none(),
        "re-entering the condition is a cycle"
    );
    assert_eq!(
        incomplete_reasoning_epoch(),
        epoch_before + 1,
        "the cycle makes an enclosing negative answer unsafe to memoize"
    );
    let nested = SelectedFactReasoningGuard::enter(second.producer_view(), true);
    assert!(nested.is_some(), "a distinct condition nests");
    assert!(
        SelectedFactReasoningGuard::enter(first.producer_view(), false).is_some(),
        "the other polarity is a distinct proof"
    );
    drop(nested);
    assert!(
        SelectedFactReasoningGuard::enter(first.producer_view(), true).is_none(),
        "the refused re-entry left the outer proof registered"
    );
    assert_eq!(
        incomplete_reasoning_epoch(),
        epoch_before + 2,
        "each refused query advances the incompleteness epoch"
    );
    drop(outer);
    assert!(SelectedFactReasoningGuard::enter(first.producer_view(), true).is_some());
}

#[derive(Clone, Eq, PartialEq, Ord, PartialOrd, Hash)]
enum ConditionDecisionKey {
    Pointer(StoredConditionTerm),
    Comparison(
        MachineIntegerType,
        CompareRelation,
        std::sync::Arc<[ComparisonDecisionOperand; 2]>,
    ),
    Overflow(MachineIntegerType, OverflowOperation, [NumericWordKey; 2]),
    SharedBoolean(u64),
}

#[derive(Eq, PartialEq, Ord, PartialOrd, Hash)]
enum ComparisonDecisionOperand {
    Term(NumericWordKey),
    Value(i128),
}

impl ConditionDecisionKey {
    #[cfg(test)]
    fn from_written_comparison(
        format: MachineIntegerType,
        relation: CompareRelation,
        operands: [&OldMachineTerm; 2],
    ) -> Self {
        Self::from_comparison(format, relation, operands.map(MachineOperandView::Old))
    }

    fn from_comparison(
        format: MachineIntegerType,
        relation: CompareRelation,
        operands: [MachineOperandView<'_>; 2],
    ) -> Self {
        use crate::kernel::machine_integer::comparison::{FactOperand, fact_operand_identity_with};
        let (format, operands) = fact_operand_identity_with(
            format,
            relation,
            operands,
            MachineOperandView::written_word32,
        );
        let operands = operands.map(|operand| match operand {
            FactOperand::Term(MachineOperandView::Old(word)) => {
                ComparisonDecisionOperand::Term(NumericWordKey::written(word))
            }
            FactOperand::Value(value) => ComparisonDecisionOperand::Value(value),
            FactOperand::Term(operand @ MachineOperandView::Shared(_)) => {
                let key = operand.written_scalar_key();
                ComparisonDecisionOperand::Term(match key.atom() {
                    Some(atom) => NumericWordKey::Atom(atom.clone()),
                    None => NumericWordKey::Compound(key),
                })
            }
        });
        Self::Comparison(format, relation, std::sync::Arc::new(operands))
    }
}

struct ConditionDecisionGuard {
    key: (Option<MachineIntegerType>, ConditionDecisionKey),
}

impl ConditionDecisionGuard {
    // Order matching can compare memory loads, which can ask alias questions
    // whose pointer arithmetic re-enters the original order query. Repeating
    // an in-progress query cannot add evidence, so stop that branch
    // conservatively instead of recursing through the Rust stack.
    fn enter_key(
        condition: &ConditionDecisionKey,
        format: Option<MachineIntegerType>,
    ) -> Option<Self> {
        // Fact identity equates a narrow comparison with its promoted
        // spelling. Decision dispatch must still visit that wider carrier:
        // its indexed order authority lives there. Retain the written format
        // in the cycle key, while repeated queries at either format remain
        // blocked, including a wider query that returns to the narrow one.
        let key = (format, condition.clone());
        CONDITION_DECISIONS_IN_PROGRESS.with(|in_progress| {
            let mut in_progress = in_progress.borrow_mut();
            if !in_progress.insert(key.clone()) {
                note_incomplete_reasoning();
                return None;
            }
            Some(Self { key })
        })
    }
}

impl Drop for ConditionDecisionGuard {
    fn drop(&mut self) {
        CONDITION_DECISIONS_IN_PROGRESS.with(|in_progress| {
            in_progress.borrow_mut().remove(&self.key);
        });
    }
}

#[test]
fn wide_load_equality_index_retains_the_original_comparison() {
    let _session = crate::kernel::VerificationSession::enter();
    let memory = crate::kernel::intern_memory(SymbolicMemory::new());
    let point = ProgramPoint::at(&memory).for_exact_read();
    let address = Address::symbolic(Variable(982_907));
    let read =
        crate::kernel::eval::scalar_read_for_exact_cell_at(&point, &address, LoadKind::Bits64, 8);
    let value = OldMachineTerm::uint64_constant(7);
    let equality = StoredConditionTerm::written_machine_comparison_with_raw_reads(
        MachineIntegerType::Int64,
        CompareRelation::Equal,
        [&read, &value].map(MachineOperandView::Old),
    );
    let source = Proposition::condition_is(equality.clone(), true);
    let mut context = PureFactContext::new();
    context.adjust_bitvector64_equality(&equality, true, &source);
    let recorded = context.recorded_uint64_equals(&read);
    let [(other, premise)] = recorded.as_slice() else {
        panic!("expected one indexed full-width equality");
    };
    assert_eq!(other.written_predicate_operand().as_ref(), &value);
    assert!(matches!(premise, Proposition::ConditionIs(p, true) if p.root() == equality.root()));
}

#[test]
fn wide_citations_return_the_admitted_address_annotation_in_each_branch() {
    use crate::kernel::effective_type::{CAccessClass, CScalarClass};
    use crate::kernel::{AddressObjectClass, KernelTerm, KernelType};
    use checked_scalar_facts::ScalarOperandKey;
    let _session = crate::kernel::VerificationSession::enter();
    let format = MachineIntegerType::Int64;
    let queried = KernelTerm::variable(
        KernelType::Program(format.program_type()),
        Variable(982_908),
    );
    let address = Address::symbolic(Variable(982_909));
    let neighbors = [CScalarClass::Char, CScalarClass::Int].map(|class| {
        KernelTerm::shared_pointer_address_observation(
            format,
            address.shared().clone(),
            AddressObjectClass::new(Some(CAccessClass::Scalar(class))),
        )
    });
    let key = |root| {
        ScalarOperandKey::for_format(MachineIntegerType::UInt64, MachineOperandView::Shared(root))
    };
    assert_eq!(key(&neighbors[0]), key(&neighbors[1]));
    assert_ne!(neighbors[0], neighbors[1]);
    let facts = [
        [queried.clone(), neighbors[0].clone()],
        [neighbors[1].clone(), queried.clone()],
    ]
    .map(|operands| {
        StoredConditionTerm::from_root(KernelTerm::boolean_comparison_raw(
            format,
            CompareRelation::Equal,
            operands,
        ))
        .unwrap()
    });
    let check = |context: &PureFactContext, expected: &[usize]| {
        let written_query = OldMachineTerm::var(Variable(982_908));
        for query in [
            MachineOperandView::Shared(&queried),
            MachineOperandView::Old(&written_query),
        ] {
            let actual = context.recorded_uint64_equals(query);
            assert_eq!(actual.len(), expected.len());
            for &i in expected {
                let (_, premise) = actual.iter().find(|(neighbor, _)| {
                    matches!(neighbor, MachineOperandView::Shared(root) if *root == &neighbors[i])
                }).expect("the selected written neighbor");
                let Proposition::ConditionIs(condition, true) = premise else {
                    panic!("admitted equality premise")
                };
                assert_eq!(condition.root(), facts[i].root());
            }
        }
    };
    for [first, second] in [[0, 1], [1, 0]] {
        let parent = PureFactContext::new();
        let first_only = parent
            .clone()
            .assume_condition_field(facts[first].clone(), true);
        let second_only = parent
            .clone()
            .assume_condition_field(facts[second].clone(), true);
        let both = first_only
            .clone()
            .assume_condition_field(facts[second].clone(), true);
        check(&parent, &[]);
        check(&first_only, &[first]);
        check(&second_only, &[second]);
        check(&both, &[first, second]);
    }
}

#[test]
fn admitting_and_rebuilding_a_read_order_preserve_its_stored_predicate() {
    let _session = crate::kernel::VerificationSession::enter();
    let memory = crate::kernel::intern_memory(SymbolicMemory::new());
    let point = ProgramPoint::at(&memory).for_exact_read();
    let address = Address::symbolic(Variable(982_905));
    let read =
        crate::kernel::eval::scalar_read_for_exact_cell_at(&point, &address, LoadKind::Int32, 4);
    let bound = OldMachineTerm::var(Variable(982_906));
    let fact = StoredConditionTerm::written_machine_comparison_with_raw_reads(
        MachineIntegerType::Int32,
        CompareRelation::LessEqual,
        [&read, &bound].map(MachineOperandView::Old),
    );
    let mut context = PureFactContext::new().assume_condition_field(fact.clone(), true);

    assert!(
        context
            .condition_facts
            .stored_premise(&fact, true)
            .is_some()
    );

    let fingerprint = context.content_fingerprint;
    context.rebuild_condition_match_indexes();
    context.recompute_content_fingerprint();
    assert_eq!(context.content_fingerprint, fingerprint);
    assert!(context.has_matching_stored_condition_fact_for_memory_resolution(&fact, true));
    let Some(Proposition::ConditionIs(premise, true)) =
        context.condition_facts.stored_premise(&fact, true)
    else {
        panic!("expected the admitted comparison");
    };
    assert_eq!(premise.root(), fact.root());
}

#[test]
fn checked_equality_queries_keep_the_selected_read_in_sibling_premises() {
    let format = MachineIntegerType::Int32;
    for order in [[0, 1], [1, 0]] {
        let _session = crate::kernel::VerificationSession::enter();
        let point = crate::kernel::ExecutionState::new()
            .begin_function_entry_memory()
            .program_point();
        let address = Address::symbolic(Variable(982_931));
        let points = [
            point.clone().for_exact_read(),
            point.for_indexed_cell_read(),
        ];
        let reads =
            points.map(|point| OldMachineTerm::read_named(point, address.clone(), LoadKind::Int32));
        let word = OldMachineTerm::var(Variable(982_932));
        let facts = reads.each_ref().map(|read| {
            StoredConditionTerm::written_machine_comparison_with_raw_reads(
                format,
                CompareRelation::Equal,
                [read, &word].map(MachineOperandView::Old),
            )
        });
        let parent = PureFactContext::new();
        let branches = order.map(|i| {
            parent
                .clone()
                .assume_condition_field(facts[i].clone(), true)
        });
        let typed =
            crate::kernel::KernelTermImport::for_exact_field_inputs().machine(format, &word);
        for (i, branch) in order.into_iter().zip(branches).rev() {
            for key in [
                MachineOperandView::Old(&word),
                MachineOperandView::Shared(&typed),
            ] {
                assert!(
                    parent
                        .checked_scalar_facts
                        .singleton_equality(key)
                        .is_none()
                );
                let source = branch
                    .checked_scalar_facts
                    .singleton_equality(key)
                    .expect("one admitted equality");
                assert_eq!(source.root(), facts[i].root());
                let (_, _, sides) = source.operand_view().comparison().unwrap();
                assert_eq!(
                    sides[0].written_read_point().unwrap().0.is_exact_read(),
                    i == 0
                );
            }
        }
    }
}

#[test]
fn stored_read_equality_keeps_its_anchored_premise() {
    let _session = crate::kernel::VerificationSession::enter();
    let memory = crate::kernel::intern_memory(SymbolicMemory::new());
    let point = ProgramPoint::at(&memory).for_exact_read();
    let address = Address::symbolic(Variable(982_907));
    let read =
        crate::kernel::eval::scalar_read_for_exact_cell_at(&point, &address, LoadKind::Int32, 4);
    let word = OldMachineTerm::var(Variable(982_908));
    let fact = StoredConditionTerm::written_machine_comparison_with_raw_reads(
        MachineIntegerType::Int32,
        CompareRelation::Equal,
        [&read, &word].map(MachineOperandView::Old),
    );
    let mut context = PureFactContext::new().assume_condition_field(fact.clone(), true);
    assert_eq!(
        context
            .checked_scalar_facts
            .singleton_equality(&word)
            .and_then(StoredConditionTerm::root),
        fact.root()
    );
    context.rebuild_condition_match_indexes();
    assert_eq!(
        context
            .checked_scalar_facts
            .singleton_equality(&word)
            .and_then(StoredConditionTerm::root),
        fact.root()
    );
}

#[test]
fn rebuilding_order_bounds_indexes_a_cold_narrow_comparison() {
    use crate::kernel::machine_integer::comparison::widen_written_narrow_comparison;

    let _session = crate::kernel::VerificationSession::enter();
    let format = MachineIntegerType::UInt16;
    let relation = CompareRelation::LessThan;
    let left = OldMachineTerm::var(Variable(982_901));
    let right = OldMachineTerm::narrow_constant(format, 495);
    let fact = StoredConditionTerm::written_machine_comparison_with_raw_reads(
        format,
        relation,
        [&left, &right].map(MachineOperandView::Old),
    );
    let mut context = PureFactContext::new();
    context.condition_facts = context.condition_facts.with_inserted(fact.clone(), true);
    context.rebuild_signed_order_bounds();
    let widened = widen_written_narrow_comparison(format, relation, [&left, &right]);
    let (format, relation, [lower, upper]) = widened.producer_view().comparison().unwrap();
    let source = context
        .signed_order_bounds
        .exact_source(lower, upper, true)
        .unwrap();
    assert_eq!(
        source.machine_comparison_kind(),
        Some((format, relation, true))
    );
    let Proposition::ConditionIs(source, true) = source else {
        unreachable!("the bound index retains a true comparison");
    };
    assert!(source.matches_written_field(&widened));
}

#[test]
fn condition_decision_cycle_guard_allows_promotion_but_blocks_reentry() {
    use std::hash::BuildHasher;

    let narrow = StoredConditionTerm::machine_compare(
        MachineIntegerType::UInt8,
        CompareRelation::LessEqual,
        OldMachineTerm::narrow_constant(MachineIntegerType::UInt8, 48),
        OldMachineTerm::var(Variable(982899)),
    );
    let key = |field: &StoredConditionTerm| {
        let (format, relation, pair) = field.written_comparison_operands().unwrap();
        (
            format,
            ConditionDecisionKey::from_written_comparison(format, relation, pair),
        )
    };
    let (narrow_format, retained_key) = key(&narrow);
    let wide =
        crate::kernel::machine_integer::comparison::narrow_fact_widening(narrow.producer_view())
            .expect("narrow comparison");
    assert_eq!(narrow, wide, "both spellings denote the same fact");
    let narrow_key = ConditionDecisionKey::from_written_comparison(
        MachineIntegerType::UInt8,
        CompareRelation::LessEqual,
        [
            &OldMachineTerm::narrow_constant(MachineIntegerType::UInt8, 48),
            &OldMachineTerm::var(Variable(982899)),
        ],
    );
    let (wide_format, wide_key) = key(&wide);
    assert!(
        narrow_key == wide_key,
        "both spellings share the decision memo"
    );
    assert!(
        retained_key == narrow_key,
        "the stored spelling shares the memo"
    );
    let hashes = std::hash::RandomState::new();
    assert_eq!(hashes.hash_one(&retained_key), hashes.hash_one(&narrow_key));
    assert_eq!(hashes.hash_one(&narrow_key), hashes.hash_one(&wide_key));
    let enter_narrow = || ConditionDecisionGuard::enter_key(&narrow_key, Some(narrow_format));
    let enter_wide = || ConditionDecisionGuard::enter_key(&wide_key, Some(wide_format));
    let outer = enter_narrow().unwrap();
    let promoted = enter_wide().unwrap();
    assert!(enter_wide().is_none());
    assert!(enter_narrow().is_none());
    drop(promoted);
    assert!(enter_wide().is_some());
    drop(outer);
    assert!(enter_narrow().is_some());
}

/// Pointer-offset equality up to exact materialization: two forms of one
/// offset whose embedded loads resolve, cell by known cell, to the same
/// innermost term. Deterministic and assumption-free; never equates loads
/// across an unresolved havoc.
pub(in crate::kernel) fn pointer_offsets_equal_after_exact_materialization(
    left: &AddressOffset,
    right: &AddressOffset,
) -> bool {
    if left == right {
        return true;
    }
    match (left.view(), right.view()) {
        (
            OffsetView::Int32Scaled {
                index: left_value,
                byte_width: left_width,
            },
            OffsetView::Int32Scaled {
                index: right_value,
                byte_width: right_width,
            },
        ) => {
            if left_width != right_width {
                return false;
            }
            let left = exact_materialized_index_fixed_point(&left_value);
            let right = exact_materialized_index_fixed_point(&right_value);
            let left_view = left.operand_view();
            let right_view = right.operand_view();
            let equal = match (left_view, right_view) {
                (MachineOperandView::Old(a), MachineOperandView::Old(b)) => a == b,
                _ => crate::kernel::shared_machine_syntax_equal(
                    &crate::kernel::KernelTerm::retained_machine_operand(
                        MachineIntegerType::Int32,
                        left_view,
                    ),
                    &crate::kernel::KernelTerm::retained_machine_operand(
                        MachineIntegerType::Int32,
                        right_view,
                    ),
                ),
            };
            equal || loads_equal_by_bounded_state_match(left_view, right_view)
        }
        (OffsetView::Add(left_a, left_b), OffsetView::Add(right_a, right_b)) => {
            (pointer_offsets_equal_after_exact_materialization(left_a, right_a)
                && pointer_offsets_equal_after_exact_materialization(left_b, right_b))
                || (pointer_offsets_equal_after_exact_materialization(left_a, right_b)
                    && pointer_offsets_equal_after_exact_materialization(left_b, right_a))
        }
        _ => false,
    }
}

/// Two irreducible loads of the same cell whose memory forms differ only
/// by materialization drift: chase each load to its fixed point, then let the
/// bounded state matcher decide the memory pair at that one cell. Havoc
/// markers must match on both sides, so this never equates loads across an
/// unresolved havoc. Assumption-free.
fn loads_equal_by_bounded_state_match(
    left: MachineOperandView<'_>,
    right: MachineOperandView<'_>,
) -> bool {
    let (Some(left), Some(right)) = (left.read_source(), right.read_source()) else {
        return false;
    };
    let (Some(left_load), Some(right_load)) = (
        crate::kernel::eval::viewed_as_memory_load(&left),
        crate::kernel::eval::viewed_as_memory_load(&right),
    ) else {
        return false;
    };
    let (
        OldMachineTerm::MemoryLoad(left_memory, left_pointer, left_kind),
        OldMachineTerm::MemoryLoad(right_memory, right_pointer, right_kind),
    ) = (&left_load, &right_load)
    else {
        return false;
    };
    left_pointer.address() == right_pointer.address()
        && left_kind == right_kind
        && !crate::kernel::reasoning::loads_lack_recorded_equality(
            left_memory,
            right_memory,
            left_pointer,
            *left_kind,
        )
        && crate::kernel::reasoning::memories_match_for_pointer_load_under_assumptions(
            &left_memory.seen_memory(),
            &right_memory.seen_memory(),
            left_pointer,
            crate::kernel::reasoning::read_pair_access_width(
                left_memory,
                right_memory,
                left_pointer,
                *left_kind,
            ),
            &PureFactContext::new(),
        )
}

/// Only a root int32 read is materialized by this rule. Arithmetic, other
/// read kinds and unresolved states keep their written operand.
fn exact_materialized_index_fixed_point(
    term: &SharedMachineIntegerTerm,
) -> SharedMachineIntegerTerm {
    let view = term.operand_view();
    if !matches!(view.read(), Some((_, _, LoadKind::Int32))) {
        return term.clone();
    }
    let source = view.read_source().expect("selected root read");
    let result = exact_materialized_load_fixed_point(&source);
    term.with_mapped_index(result)
}

#[cfg(test)]
fn bitvector_terms_equal_after_exact_materialization(
    left: &OldMachineTerm,
    right: &OldMachineTerm,
) -> bool {
    exact_materialized_load_fixed_point(left) == exact_materialized_load_fixed_point(right)
}

fn exact_materialized_load_fixed_point(term: &OldMachineTerm) -> OldMachineTerm {
    let mut current = term.clone();
    let mut visited = std::collections::HashSet::new();
    while visited.insert(current.clone()) {
        crate::instrumentation::record_deterministic_work(1);
        let OldMachineTerm::MemoryLoad(memory, pointer, LoadKind::Int32) = &current else {
            break;
        };
        let Some(ProgramValue::Int32(value)) = memory.seen_memory().known_value(pointer) else {
            break;
        };
        current = value;
    }
    current
}

#[cfg(test)]
mod exact_materialization_tests {
    use super::*;

    fn load_chain(length: usize, tail: u32) -> OldMachineTerm {
        let pointer = Address::new("exact-load-chain".into(), AddressOffset::constant(0));
        (0..length).fold(OldMachineTerm::constant(tail), |value, _| {
            let memory = SymbolicMemory::new().store(pointer.clone(), ProgramValue::Int32(value));
            crate::kernel::OldMachineTerm::read_named(
                ProgramPoint::at(&(intern_memory(memory))),
                pointer.clone(),
                crate::kernel::LoadKind::Int32,
            )
        })
    }

    fn index(value: OldMachineTerm, shared: bool) -> AddressOffset {
        let format = MachineIntegerType::Int32;
        let value = if shared {
            let root = crate::kernel::KernelTerm::retained_machine_operand(
                format,
                MachineOperandView::Old(&value),
            );
            SharedMachineIntegerTerm::from_shared(format, root).unwrap()
        } else {
            SharedMachineIntegerTerm::intern(format, value)
        };
        AddressOffset::int32_scaled(value, 4)
    }

    #[test]
    fn retained_materialization_preserves_root_only_rules_and_read_kinds() {
        use crate::kernel::{KernelTermExport, MachineBinaryOp};
        let _session = crate::kernel::VerificationSession::enter();
        let chain = load_chain(8, 17);
        let add = |value| {
            OldMachineTerm::written_binary(
                MachineIntegerType::Int32,
                MachineBinaryOp::Add,
                value,
                OldMachineTerm::var(Variable(994551)),
            )
        };
        let pointer = Address::new("exact-kind-control".into(), AddressOffset::constant(0));
        let unsigned = crate::kernel::OldMachineTerm::read_named(
            ProgramPoint::at(
                &(intern_memory(
                    SymbolicMemory::new()
                        .store(pointer.clone(), ProgramValue::UInt32(17u32.into())),
                )),
            ),
            pointer,
            LoadKind::UInt32,
        );
        for (left, right, expected) in [
            (chain.clone(), 17u32.into(), true),
            (chain.clone(), 18u32.into(), false),
            (add(chain.clone()), add(17u32.into()), false),
            (add(chain.clone()), add(chain), true),
            (unsigned, 17u32.into(), false),
            (
                OldMachineTerm::constant(17),
                OldMachineTerm::uint32_constant(17),
                false,
            ),
        ] {
            for shared_left in [false, true] {
                for shared_right in [false, true] {
                    let left = index(left.clone(), shared_left);
                    let right = index(right.clone(), shared_right);
                    let exports = KernelTermExport::machine_export_count();
                    assert_eq!(
                        pointer_offsets_equal_after_exact_materialization(&left, &right),
                        expected
                    );
                    assert_eq!(KernelTermExport::machine_export_count(), exports);
                }
            }
        }
    }

    #[test]
    fn retained_materialization_preserves_state_separation_and_havoc() {
        use crate::kernel::KernelTermExport;
        let _session = crate::kernel::VerificationSession::enter();
        let pointer = Address::new("retained-retained_state".into(), AddressOffset::constant(0));
        let before = SymbolicMemory::new().with_block("retained-retained_state", 64);
        let load = |memory| {
            crate::kernel::OldMachineTerm::read_named(
                ProgramPoint::at(&(intern_memory(memory))),
                pointer.clone(),
                LoadKind::Int32,
            )
        };
        for (after, expected) in [
            (
                before
                    .clone()
                    .store(pointer.clone(), ProgramValue::Int32(9u32.into())),
                false,
            ),
            (before.clone().with_block("havoc:994554", 0), false),
        ] {
            for shared_left in [false, true] {
                for shared_right in [false, true] {
                    let left = index(load(before.clone()), shared_left);
                    let right = index(load(after.clone()), shared_right);
                    let exports = KernelTermExport::machine_export_count();
                    assert_eq!(
                        pointer_offsets_equal_after_exact_materialization(&left, &right),
                        expected
                    );
                    assert_eq!(KernelTermExport::machine_export_count(), exports);
                }
            }
        }
    }

    #[test]
    fn exact_materialization_follows_an_acyclic_chain_past_the_old_hop_limit() {
        let chain = load_chain(80, 17);
        assert_eq!(
            exact_materialized_load_fixed_point(&chain),
            OldMachineTerm::constant(17)
        );
        assert!(bitvector_terms_equal_after_exact_materialization(
            &chain,
            &OldMachineTerm::constant(17)
        ));
    }

    #[cfg(test)]
    mod scaling_tests {
        include!("../scaling_tests/kernel/assumptions/exact_materialization_tests.rs");
    }
}

pub(crate) fn proposition_has_free_bitvector_variable(
    proposition: &Proposition,
    variable: Variable,
) -> bool {
    match proposition {
        Proposition::And(left, right)
        | Proposition::Or(left, right)
        | Proposition::Implies(left, right) => {
            proposition_has_free_bitvector_variable(left, variable)
                || proposition_has_free_bitvector_variable(right, variable)
        }
        Proposition::Not(body) => proposition_has_free_bitvector_variable(body, variable),
        Proposition::ForAll { var, body, .. } | Proposition::Exists { var, body, .. } => {
            **var != variable && proposition_has_free_bitvector_variable(body, variable)
        }
        proposition => {
            let mut variables = BTreeSet::new();
            collect_proposition_bitvector_variables(proposition, &mut variables);
            variables.contains(&variable)
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in crate::kernel) enum SignedConstantResolution {
    Unknown,
    Known(i64),
    Ambiguous,
}

impl SignedConstantResolution {
    pub(in crate::kernel) fn merge(self, other: Self) -> Self {
        match (self, other) {
            (Self::Ambiguous, _) | (_, Self::Ambiguous) => Self::Ambiguous,
            (Self::Unknown, resolution) | (resolution, Self::Unknown) => resolution,
            (Self::Known(left), Self::Known(right)) if left == right => Self::Known(left),
            (Self::Known(_), Self::Known(_)) => Self::Ambiguous,
        }
    }

    pub(in crate::kernel) fn from_term(term: OldMachineTerm) -> Self {
        signed_bitvector_constant(&term).map_or(Self::Unknown, Self::Known)
    }

    pub(in crate::kernel) fn map(self, operation: impl FnOnce(i64) -> OldMachineTerm) -> Self {
        match self {
            Self::Known(value) => Self::from_term(operation(value)),
            Self::Unknown => Self::Unknown,
            Self::Ambiguous => Self::Ambiguous,
        }
    }
}

pub(in crate::kernel) fn memory_blind_pointer_fingerprint(pointer: &Address) -> u64 {
    let mut hasher = std::collections::hash_map::DefaultHasher::new();
    hash_memory_blind_pointer(pointer, &mut hasher);
    std::hash::Hasher::finish(&hasher)
}

fn hash_memory_blind_pointer<H: std::hash::Hasher>(pointer: &Address, hasher: &mut H) {
    std::hash::Hash::hash(&pointer.base, hasher);
    hash_memory_blind_pointer_offset(&pointer.offset, hasher);
}

fn hash_memory_blind_pointer_offset<H: std::hash::Hasher>(offset: &AddressOffset, hasher: &mut H) {
    // The native offset enum's discriminant, as `mem::discriminant` hashed it.
    let discriminant: isize = match offset.view() {
        OffsetView::Constant(_) => 0,
        OffsetView::Variable(_) => 1,
        OffsetView::Add(..) => 2,
        OffsetView::Int32Scaled { .. } => 3,
        OffsetView::Int64Scaled { .. } => 4,
    };
    std::hash::Hash::hash(&discriminant, hasher);
    match offset.view() {
        OffsetView::Constant(value) => std::hash::Hash::hash(&value, hasher),
        OffsetView::Variable(variable) => std::hash::Hash::hash(&variable, hasher),
        OffsetView::Add(left, right) => {
            hash_memory_blind_pointer_offset(left, hasher);
            hash_memory_blind_pointer_offset(right, hasher);
        }
        OffsetView::Int32Scaled { index, byte_width }
        | OffsetView::Int64Scaled {
            index, byte_width, ..
        } => {
            std::hash::Hash::hash(
                &memory_blind_operand_fingerprint(index.operand_view()),
                hasher,
            );
            std::hash::Hash::hash(&byte_width, hasher);
        }
    }
}

thread_local! {
    // Syntax only: no cached proof authority or registry interpretation.
    static OPERAND_FINGERPRINTS: RefCell<std::collections::HashMap<(OperandFingerprintPolicy, u64), u64>> =
        RefCell::new(std::collections::HashMap::new());
}

// Child fingerprints keep repeated shared subexpressions compact. The same
// operand-view encoding is used for native and shared index syntax; states
// are omitted only along the paths allowed by the selected policy.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum OperandFingerprintPolicy {
    MemoryBlind,
    MemoryState(bool),
}
impl OperandFingerprintPolicy {
    fn without_frame(self) -> Self {
        match self {
            Self::MemoryBlind => self,
            Self::MemoryState(_) => Self::MemoryState(false),
        }
    }
}
/// Exact-syntax candidate fingerprint. Collisions are not proof authority.
/// Arithmetic nodes are memoized; states and native opaque payloads remain
/// in the key, unlike the framed and memory-blind candidate policies.
pub(in crate::kernel) fn machine_syntax_fingerprint(root: MachineOperandView<'_>) -> u64 {
    operand_fingerprint(root, OperandFingerprintPolicy::MemoryState(false))
}

fn memory_blind_operand_fingerprint(root: MachineOperandView<'_>) -> u64 {
    operand_fingerprint(root, OperandFingerprintPolicy::MemoryBlind)
}
fn operand_fingerprint(root: MachineOperandView<'_>, policy: OperandFingerprintPolicy) -> u64 {
    use std::hash::{Hash, Hasher};
    let key = |policy, value: MachineOperandView<'_>| match value {
        MachineOperandView::Shared(term) => (policy, true, term.id()),
        MachineOperandView::Old(term) => {
            (policy, false, term as *const OldMachineTerm as usize as u64)
        }
    };
    let mut values = std::collections::HashMap::new();
    let mut pending = vec![(policy, root, false)];
    while let Some((policy, value, finish)) = pending.pop() {
        crate::instrumentation::record_deterministic_work(1);
        if values.contains_key(&key(policy, value)) {
            continue;
        }
        if let MachineOperandView::Shared(term) = value
            && let Some(hash) =
                OPERAND_FINGERPRINTS.with(|memo| memo.borrow().get(&(policy, term.id())).copied())
        {
            values.insert(key(policy, value), hash);
            continue;
        }
        let mut hash = std::collections::hash_map::DefaultHasher::new();
        if let Some((source, destination, operand)) = float_conversions::machine_conversion(value) {
            4u8.hash(&mut hash);
            source.hash(&mut hash);
            destination.hash(&mut hash);
            float_conversions::fingerprint(operand, policy.without_frame()).hash(&mut hash);
            let hash = hash.finish();
            values.insert(key(policy, value), hash);
            if let MachineOperandView::Shared(root) = value {
                OPERAND_FINGERPRINTS
                    .with(|memo| memo.borrow_mut().insert((policy, root.id()), hash));
            }
            continue;
        }
        let (child_policy, children) = if let Some((name, words)) = value.word_call() {
            5u8.hash(&mut hash);
            name.hash(&mut hash);
            words.len().hash(&mut hash);
            (policy.without_frame(), words.iter().collect())
        } else if let Some((format, op, args)) = value.binary() {
            0u8.hash(&mut hash);
            format.hash(&mut hash);
            op.hash(&mut hash);
            let child_policy = match policy {
                OperandFingerprintPolicy::MemoryBlind => policy,
                OperandFingerprintPolicy::MemoryState(frame) => {
                    OperandFingerprintPolicy::MemoryState(
                        frame
                            && format.format().bits() == 32
                            && matches!(
                                op,
                                crate::kernel::MachineBinaryOp::Add
                                    | crate::kernel::MachineBinaryOp::Subtract
                                    | crate::kernel::MachineBinaryOp::Multiply
                            ),
                    )
                }
            };
            (child_policy, args.to_vec())
        } else if let Some((format, op, arg)) = value.unary() {
            1u8.hash(&mut hash);
            format.hash(&mut hash);
            op.hash(&mut hash);
            (policy.without_frame(), vec![arg])
        } else if let Some((encoding, source, destination, arg)) = value.cast() {
            2u8.hash(&mut hash);
            encoding.hash(&mut hash);
            source.hash(&mut hash);
            destination.hash(&mut hash);
            (policy.without_frame(), vec![arg])
        } else {
            3u8.hash(&mut hash);
            if let (OperandFingerprintPolicy::MemoryState(true), Some(kind)) =
                (policy, value.read_kind())
            {
                // This selector observes only the kind. Exporting its address
                // would add cold-cache work to an otherwise fixed root query.
                kind.hash(&mut hash);
            } else if let MachineOperandView::Shared(root) = value
                && let KernelTermNode::ApplicationCount(count) = root.node()
            {
                crate::kernel::execution_value::storage_keys::ScalarAtom::ApplicationCount(
                    count.application.identity(),
                )
                .hash(&mut hash);
            } else {
                let leaf = value
                    .literal()
                    .map(std::borrow::Cow::Owned)
                    .unwrap_or_else(|| value.read_source().expect("retained machine leaf"));
                match (policy, leaf.as_ref()) {
                    (OperandFingerprintPolicy::MemoryBlind, _) => {
                        hash_memory_blind_bitvector(&leaf, &mut hash)
                    }
                    (
                        OperandFingerprintPolicy::MemoryState(true),
                        OldMachineTerm::MemoryLoad(_, _, kind),
                    ) => kind.hash(&mut hash),
                    (OperandFingerprintPolicy::MemoryState(_), _) => leaf.hash(&mut hash),
                }
            }
            let hash = hash.finish();
            values.insert(key(policy, value), hash);
            if let MachineOperandView::Shared(term) = value {
                OPERAND_FINGERPRINTS
                    .with(|memo| memo.borrow_mut().insert((policy, term.id()), hash));
            }
            continue;
        };
        if !finish {
            pending.push((policy, value, true));
            pending.extend(
                children
                    .into_iter()
                    .map(|child| (child_policy, child, false)),
            );
        } else {
            for child in children {
                values[&key(child_policy, child)].hash(&mut hash);
            }
            let hash = hash.finish();
            values.insert(key(policy, value), hash);
            if let MachineOperandView::Shared(term) = value {
                OPERAND_FINGERPRINTS
                    .with(|memo| memo.borrow_mut().insert((policy, term.id()), hash));
            }
        }
    }
    values[&key(policy, root)]
}

fn memory_blind_condition_fingerprint(view: BooleanOperandView<'_>) -> u64 {
    use std::hash::{DefaultHasher, Hash, Hasher};
    fn branch<const N: usize>(children: [u64; N]) -> u64 {
        let mut hasher = DefaultHasher::new();
        N.hash(&mut hasher);
        children.hash(&mut hasher);
        hasher.finish()
    }
    view.fold_connectives(
        |leaf| {
            let mut hasher = DefaultHasher::new();
            if let Some(call) = leaf.call_identity() {
                // Applications include every argument, including its memory state.
                1u8.hash(&mut hasher);
                call.hash(&mut hasher);
            } else if let Some(variable) = leaf.variable() {
                2u8.hash(&mut hasher);
                variable.hash(&mut hasher);
            } else if let Some(value) = leaf.constant() {
                3u8.hash(&mut hasher);
                value.hash(&mut hasher);
            } else if let Some((operator, operands)) = leaf.machine_predicate() {
                // The shape distinguishes comparisons from overflow guards.
                // The exact format and operator are checked after lookup.
                4u8.hash(&mut hasher);
                operator.is_overflow().hash(&mut hasher);
                for operand in operands {
                    hash_memory_blind_bitvector(&operand.written_predicate_operand(), &mut hasher);
                }
            } else if let Some(sides) = leaf.written_algebraic_equality() {
                5u8.hash(&mut hasher);
                sides.hash(&mut hasher);
            } else if let Some(predicate) = leaf.float_predicate() {
                6u8.hash(&mut hasher);
                match predicate {
                    FloatCondition::Comparison {
                        operator,
                        left,
                        right,
                    } => {
                        left.format().hash(&mut hasher);
                        operator.hash(&mut hasher);
                        left.written_operand().hash(&mut hasher);
                        right.written_operand().hash(&mut hasher);
                    }
                    FloatCondition::Classification {
                        classification,
                        value,
                    } => {
                        value.format().hash(&mut hasher);
                        classification.hash(&mut hasher);
                        value.written_operand().hash(&mut hasher);
                    }
                }
            } else if let Some(pair) = leaf.pointer_equality() {
                0u8.hash(&mut hasher);
                pair.with_written(|pair| hash_memory_blind_predicate(pair, &mut hasher));
            } else {
                // Integer comparisons can reach this filter inside a cast.
                // Matchers may interpret their machine operands, so only the
                // presence of the predicate is safe in the fingerprint.
                7u8.hash(&mut hasher);
            }
            hasher.finish()
        },
        branch,
        branch,
    )
}

fn hash_memory_blind_predicate<H: std::hash::Hasher>(
    pair: WrittenPointerEquality<'_>,
    hasher: &mut H,
) {
    std::hash::Hash::hash(&std::mem::discriminant(&pair), hasher);
    match pair {
        crate::kernel::WrittenPointerEquality::Pointer([left, right]) => {
            std::hash::Hash::hash(left, hasher);
            std::hash::Hash::hash(right, hasher);
        }

        crate::kernel::WrittenPointerEquality::Offset([left, right]) => {
            hash_memory_blind_pointer_offset(left, hasher);
            hash_memory_blind_pointer_offset(right, hasher);
        }
        crate::kernel::WrittenPointerEquality::Address([left, right]) => {
            hash_memory_blind_pointer(left, hasher);
            hash_memory_blind_pointer(right, hasher);
        }
    }
}

fn hash_memory_blind_bitvector<H: std::hash::Hasher>(term: &OldMachineTerm, hasher: &mut H) {
    std::hash::Hash::hash(&std::mem::discriminant(term), hasher);
    // Keep the distinct per-pair conversion spellings.
    if let OldMachineTerm::Cast { spelling, .. } = term {
        std::hash::Hash::hash(spelling, hasher);
    }
    match term {
        OldMachineTerm::SharedLeaf(leaf) => std::hash::Hash::hash(leaf, hasher),
        OldMachineTerm::Cast {
            spelling: MachineCastSpelling::Generic,
            value,
            from: source,
            to: destination,
        } => {
            std::hash::Hash::hash(source, hasher);
            std::hash::Hash::hash(destination, hasher);
            hash_memory_blind_bitvector(value, hasher);
        }
        OldMachineTerm::BoolCast { to, value } => {
            std::hash::Hash::hash(to, hasher);
            std::hash::Hash::hash(
                &memory_blind_condition_fingerprint(value.producer_view()),
                hasher,
            );
        }

        OldMachineTerm::RetainedLiteral(leaf) => {
            use crate::kernel::MachineIntegerType as M;
            use std::hash::Hash;
            let (format, bits) = leaf.literal_bits();
            format.hash(hasher);
            match format {
                M::Int32 => constant_u32(bits).hash(hasher),
                M::UInt32 => {
                    "uint32".hash(hasher);
                    constant_u32(bits).hash(hasher)
                }
                M::Int64 => constant_i64(bits).hash(hasher),
                M::UInt64 => constant_u64(bits).hash(hasher),
                _ => term.as_machine_constant().hash(hasher),
            }
        }

        OldMachineTerm::RetainedVariable(variable) => {
            std::hash::Hash::hash(variable.variable(), hasher)
        }
        OldMachineTerm::MemoryLoad(_, pointer, kind) => {
            std::hash::Hash::hash(kind, hasher);
            hash_memory_blind_pointer(pointer, hasher)
        }
        OldMachineTerm::IntegerAddress(pointer, _) => {
            std::hash::Hash::hash("address", hasher);
            hash_memory_blind_pointer(pointer, hasher)
        }
        crate::kernel::binary_bitvector32_term!(left, right) => {
            std::hash::Hash::hash(&term.machine_operator(), hasher);
            hash_memory_blind_bitvector(left, hasher);
            hash_memory_blind_bitvector(right, hasher);
        }
        cast_term!(Int64From32, value)
        | cast_term!(Int64FromUInt32, value)
        | cast_term!(UInt64From32, value)
        | cast_term!(UInt32From64, value)
        | cast_term!(UInt64FromInt32, value)
        | cast_term!(UInt64FromInt64, value) => hash_memory_blind_bitvector(value, hasher),
        OldMachineTerm::RetainedUnary(unary) => {
            let (format, op, _) = unary.parts();
            std::hash::Hash::hash(&format, hasher);
            std::hash::Hash::hash(&op, hasher);
            hash_memory_blind_bitvector(unary.written_child(), hasher)
        }
        OldMachineTerm::RetainedBinary {
            format,
            op,
            left,
            right,
        } => {
            std::hash::Hash::hash(format, hasher);
            std::hash::Hash::hash(op, hasher);
            hash_memory_blind_bitvector(left, hasher);
            hash_memory_blind_bitvector(right, hasher);
        }
        OldMachineTerm::FloatArithmetic(operation) => {
            std::hash::Hash::hash(&operation.format(), hasher);
            std::hash::Hash::hash(&operation.operator().is_some(), hasher);
            for operand in operation.written_operands() {
                hash_memory_blind_bitvector(operand, hasher);
            }
        }

        OldMachineTerm::If {
            condition,
            then_term,
            else_term,
        } => {
            std::hash::Hash::hash(
                &memory_blind_condition_fingerprint(condition.producer_view()),
                hasher,
            );
            hash_memory_blind_bitvector(then_term, hasher);
            hash_memory_blind_bitvector(else_term, hasher);
        }
        OldMachineTerm::RangeFold {
            start,
            end,
            initial,
            accumulator,
            item,
            body,
        } => {
            hash_memory_blind_bitvector(start, hasher);
            hash_memory_blind_bitvector(end, hasher);
            hash_memory_blind_bitvector(initial, hasher);
            std::hash::Hash::hash(accumulator, hasher);
            std::hash::Hash::hash(item, hasher);
            hash_memory_blind_bitvector(body, hasher);
        }
        OldMachineTerm::PureFunctionApplication { name, arguments } => {
            std::hash::Hash::hash(name, hasher);
            for argument in arguments {
                hash_memory_blind_bitvector(argument, hasher);
            }
        }
        OldMachineTerm::ClickFunctionApplication { .. } | OldMachineTerm::AlgebraicMatch { .. } => {
            std::hash::Hash::hash(term, hasher)
        }
        OldMachineTerm::PureApplicationCount(application) => {
            std::hash::Hash::hash(application, hasher)
        }
        OldMachineTerm::IntegerToMachine { value, destination } => {
            std::hash::Hash::hash(destination, hasher);
            std::hash::Hash::hash(value, hasher);
        }
    }
}

fn collect_stored_condition_memory_load_keys(
    condition: &StoredConditionTerm,
    keys: &mut BTreeSet<(AddressBase, u64)>,
) {
    if let Some(KernelTermNode::BoolCompare {
        format: MachineIntegerType::Int32 | MachineIntegerType::UInt32,
        relation,
        arguments,
    }) = condition.root().map(KernelTerm::node)
        && *relation != CompareRelation::Equal
        && arguments.iter().all(|arg| {
            matches!(
                arg.node(),
                KernelTermNode::Variable(_) | KernelTermNode::MachineLiteral(_)
            )
        })
    {
        // Neither a variable nor a literal contains a memory read.
        return;
    }
    float_conversions::collect_load_keys(condition.producer_view().root(), keys);
}

fn collect_condition_atom_load_keys(
    condition: &StoredConditionTerm,
    keys: &mut BTreeSet<(AddressBase, u64)>,
) {
    condition
        .operand_view()
        .pointer_equality()
        .expect("pointer equality")
        .with_written(|pair| match pair {
            crate::kernel::WrittenPointerEquality::Pointer([left, right]) => {
                for pointer in left.pointers().chain(right.pointers()) {
                    collect_pointer_offset_memory_load_keys(&pointer.offset, keys);
                }
                for pointer in [left, right] {
                    if let Some(PointerMetadata::ElementCount(word)) = pointer.metadata() {
                        collect_bitvector_memory_load_keys(word, keys);
                    }
                }
            }

            crate::kernel::WrittenPointerEquality::Offset([left, right]) => {
                collect_pointer_offset_memory_load_keys(left, keys);
                collect_pointer_offset_memory_load_keys(right, keys);
            }
            crate::kernel::WrittenPointerEquality::Address([left, right]) => {
                collect_pointer_offset_memory_load_keys(&left.offset, keys);
                collect_pointer_offset_memory_load_keys(&right.offset, keys);
            }
        })
}

fn collect_pointer_offset_memory_load_keys(
    offset: &AddressOffset,
    keys: &mut BTreeSet<(AddressBase, u64)>,
) {
    offset.for_each_scaled_operand(|value| {
        visit_machine_operand_scoped_leaves(value.operand_view(), |leaf| {
            collect_scoped_leaf_memory_load_keys(leaf, keys)
        })
    });
}

fn collect_scoped_leaf_memory_load_keys(
    leaf: MachineOperandView<'_>,
    keys: &mut BTreeSet<(AddressBase, u64)>,
) {
    if let MachineOperandView::Shared(root) = leaf {
        match root.node() {
            KernelTermNode::IntegerToMachine { .. } | KernelTermNode::Match(_) => return,
            KernelTermNode::BoolCast { .. } => {
                let (_, guard) = leaf.boolean_conversion().expect("stored Boolean cast");
                return collect_stored_condition_memory_load_keys(&guard, keys);
            }
            _ => {}
        }
    }
    if let MachineOperandView::Shared(root) = leaf
        && matches!(root.node(), KernelTermNode::FloatConvert { .. })
    {
        float_conversions::collect_load_keys(root, keys);
        return;
    }
    if let MachineOperandView::Shared(root) = leaf
        && let KernelTermNode::Fold(fold) = root.node()
    {
        for child in &fold.arguments {
            visit_machine_operand_scoped_leaves(MachineOperandView::Shared(child), |leaf| {
                collect_scoped_leaf_memory_load_keys(leaf, keys)
            });
        }
    } else {
        collect_bitvector_memory_load_keys(&leaf.read_source().expect("native scoped leaf"), keys);
    }
}

fn collect_float_read_load_keys(pointer: &Address, keys: &mut BTreeSet<(AddressBase, u64)>) {
    keys.insert((
        pointer.base.clone(),
        memory_blind_pointer_fingerprint(pointer),
    ));
    collect_pointer_offset_memory_load_keys(&pointer.offset, keys);
}

fn collect_bitvector_memory_load_keys(
    term: &OldMachineTerm,
    keys: &mut BTreeSet<(AddressBase, u64)>,
) {
    match term {
        OldMachineTerm::SharedLeaf(_) => {}
        OldMachineTerm::RetainedLiteral(_) | OldMachineTerm::RetainedVariable(_) => {}
        OldMachineTerm::MemoryLoad(_, pointer, kind) => {
            // Integer reads name fixed versions, just as the former reserved
            // variables did. This legacy load-time transport index is only
            // for the remaining non-integer read families. Rebuilding an
            // integer descriptor must not launch history searches to retarget
            // facts about it. Explicit transport and step-produced frame
            // equalities retain their ordinary evidence routes.
            if !matches!(kind, LoadKind::Float32 | LoadKind::Float64) {
                return;
            }
            collect_float_read_load_keys(pointer, keys);
        }
        OldMachineTerm::IntegerAddress(pointer, _) => {
            collect_pointer_offset_memory_load_keys(&pointer.offset, keys);
        }
        OldMachineTerm::If {
            condition,
            then_term,
            else_term,
        } => {
            collect_stored_condition_memory_load_keys(condition, keys);
            collect_bitvector_memory_load_keys(then_term, keys);
            collect_bitvector_memory_load_keys(else_term, keys);
        }
        OldMachineTerm::RangeFold {
            start,
            end,
            initial,
            body,
            ..
        } => {
            collect_bitvector_memory_load_keys(start, keys);
            collect_bitvector_memory_load_keys(end, keys);
            collect_bitvector_memory_load_keys(initial, keys);
            collect_bitvector_memory_load_keys(body, keys);
        }
        OldMachineTerm::PureFunctionApplication { arguments, .. } => {
            for argument in arguments {
                collect_bitvector_memory_load_keys(argument, keys);
            }
        }
        OldMachineTerm::ClickFunctionApplication { .. }
        | OldMachineTerm::PureApplicationCount(_)
        | OldMachineTerm::AlgebraicMatch { .. } => {}
        OldMachineTerm::IntegerToMachine { .. } => {}
        OldMachineTerm::BoolCast { value, .. } => {
            collect_stored_condition_memory_load_keys(value, keys)
        }
        term => {
            if let Some((_, left, right)) = term.as_binary() {
                collect_bitvector_memory_load_keys(left, keys);
                collect_bitvector_memory_load_keys(right, keys);
            } else {
                let (_, value) = term
                    .as_unary()
                    .expect("every other term is binary or unary");
                collect_bitvector_memory_load_keys(value, keys);
            }
        }
    }
}

/// Collect every current-state load nested in a lowered term.  This is the
/// boundary used by dynamic resource checking, so an unrecognised carrier is
/// an error rather than an invitation to silently forget a memory dependency.
pub(crate) fn current_memory_loads_in_term(
    term: &Term,
    current_memory: &SymbolicMemory,
) -> Result<Vec<(Address, u32)>, String> {
    let mut loads = Vec::new();
    collect_term_memory_loads(term, current_memory, &mut loads, &mut BTreeSet::new())?;
    loads.sort();
    loads.dedup();
    Ok(loads)
}

/// Check a stored byte-count expression under the same width rules as a
/// standalone word. Its nominal type does not prove the width of a raw read.
pub(crate) fn current_memory_loads_in_count(
    count: &StoredMachineTerm,
    current_memory: &SymbolicMemory,
) -> Result<Vec<(Address, u32)>, String> {
    let mut loads = Vec::new();
    collect_stored_machine_memory_loads(count, current_memory, &mut loads, &mut BTreeSet::new())?;
    loads.sort();
    loads.dedup();
    Ok(loads)
}

fn collect_stored_machine_memory_loads(
    value: &StoredMachineTerm,
    current_memory: &SymbolicMemory,
    loads: &mut Vec<(Address, u32)>,
    seen_integers: &mut BTreeSet<u64>,
) -> Result<(), String> {
    if let Some(root) = value.root()
        && root.is_shared_machine_operand()
        && !root.has_machine_conversions()
    {
        return collect_shared_read_memory_loads(root, current_memory, loads, None, seen_integers);
    }
    collect_bitvector_memory_loads(value.old_form(), current_memory, loads, None, seen_integers)
}

fn collect_condition_operand_memory_loads(
    condition: crate::kernel::BooleanOperandView<'_>,
    current_memory: &SymbolicMemory,
    loads: &mut Vec<(Address, u32)>,
    seen_integers: &mut BTreeSet<u64>,
) -> Result<(), String> {
    condition.try_for_each_dependency_leaf(|leaf| {
        if leaf.variable().is_some() || leaf.constant().is_some() {
            return Ok(());
        }
        if leaf.call_name().is_some() {
            return Err("opaque Click function may hide a current memory load".into());
        }
        if let Some((_, operands)) =
            super::machine_integer::comparison::written_integer_comparison(leaf)
        {
            for operand in operands {
                collect_integer_memory_loads_with_width(
                    &operand,
                    current_memory,
                    loads,
                    None,
                    seen_integers,
                )?;
            }
            return Ok(());
        }
        if let Some((format, operands)) = leaf.machine_arguments() {
            let width = Some(format.carrier_bytes());
            if let [
                MachineOperandView::Shared(left),
                MachineOperandView::Shared(right),
            ] = operands
                && [left, right]
                    .into_iter()
                    .all(|root| root.is_shared_machine_operand() && !root.has_machine_conversions())
            {
                for root in [left, right] {
                    collect_shared_read_memory_loads(
                        root,
                        current_memory,
                        loads,
                        width,
                        seen_integers,
                    )?;
                }
                return Ok(());
            }
            for operand in operands {
                let written = operand.written_predicate_operand();
                collect_bitvector_memory_loads(
                    &written,
                    current_memory,
                    loads,
                    width,
                    seen_integers,
                )?;
            }
            return Ok(());
        }
        if let Some(predicate) = leaf.float_predicate() {
            for operand in predicate.operands() {
                collect_bitvector_memory_loads(
                    operand.written_operand().expect("float operand"),
                    current_memory,
                    loads,
                    Some(operand.format().load_kind().byte_width()),
                    seen_integers,
                )?;
            }
            return Ok(());
        }
        if let Some(sides) = leaf.written_algebraic_equality() {
            for side in sides {
                collect_algebraic_memory_loads(side, current_memory, loads, seen_integers)?;
            }
            return Ok(());
        }
        collect_condition_atom_memory_loads(
            &leaf.stored_field(),
            current_memory,
            loads,
            seen_integers,
        )
    })
}

fn collect_term_memory_loads(
    term: &Term,
    current_memory: &SymbolicMemory,
    loads: &mut Vec<(Address, u32)>,
    seen_integers: &mut BTreeSet<u64>,
) -> Result<(), String> {
    match term {
        Term::Condition(condition) => collect_condition_operand_memory_loads(
            condition.operand_view(),
            current_memory,
            loads,
            seen_integers,
        ),
        Term::Bitvector32(term) => {
            collect_stored_machine_memory_loads(term, current_memory, loads, seen_integers)
        }
        Term::Integer(term) => {
            collect_integer_memory_loads(term.old_form(), current_memory, loads, seen_integers)
        }
        Term::PointerOffset(offset) => {
            let root = offset.root();
            retained_folds::collect_offset_memory_loads(root, current_memory, loads, seen_integers)
        }
        Term::ProgramValue(value) => {
            if let Some(root) = value.root()
                && root.is_shared_machine_operand()
                && !root.has_machine_conversions()
                && let Some(format) =
                    MachineIntegerType::from_program_type(value.value().program_type())
            {
                collect_shared_read_memory_loads(
                    root,
                    current_memory,
                    loads,
                    Some(format.format().byte_width()),
                    seen_integers,
                )
            } else {
                collect_cvalue_memory_loads(value.old_form(), current_memory, loads, seen_integers)
            }
        }
        Term::Sequence(sequence) => {
            collect_sequence_memory_loads(sequence, current_memory, loads, seen_integers)
        }
        Term::Algebraic(term) => {
            collect_algebraic_memory_loads(term.old_form(), current_memory, loads, seen_integers)
        }
        Term::ArrayReadPoint(_) | Term::ExecutionState(_) => Ok(()),
    }
}

fn collect_condition_atom_memory_loads(
    condition: &StoredConditionTerm,
    current_memory: &SymbolicMemory,
    loads: &mut Vec<(Address, u32)>,
    seen_integers: &mut BTreeSet<u64>,
) -> Result<(), String> {
    condition
        .operand_view()
        .pointer_equality()
        .expect("pointer equality")
        .with_written(|pair| match pair {
            crate::kernel::WrittenPointerEquality::Pointer([left, right]) => {
                for pointer in left.pointers().chain(right.pointers()) {
                    collect_pointer_offset_memory_loads(
                        &pointer.offset,
                        current_memory,
                        loads,
                        seen_integers,
                    )?;
                }
                for count in left.metadata().into_iter().chain(right.metadata()) {
                    match count {
                        PointerMetadata::ElementCount(word) => {
                            let width = Some(MachineIntegerType::UInt64.carrier_bytes());
                            collect_bitvector_memory_loads(
                                word,
                                current_memory,
                                loads,
                                width,
                                seen_integers,
                            )?;
                        }
                        PointerMetadata::ApplicationCount(_) => {
                            return Err(
                                "opaque Click function may hide a current memory load".into()
                            );
                        }
                    }
                }
                Ok(())
            }

            crate::kernel::WrittenPointerEquality::Offset([left, right]) => {
                collect_pointer_offset_memory_loads(left, current_memory, loads, seen_integers)?;
                collect_pointer_offset_memory_loads(right, current_memory, loads, seen_integers)
            }
            crate::kernel::WrittenPointerEquality::Address([left, right]) => {
                collect_pointer_offset_memory_loads(
                    &left.offset,
                    current_memory,
                    loads,
                    seen_integers,
                )?;
                collect_pointer_offset_memory_loads(
                    &right.offset,
                    current_memory,
                    loads,
                    seen_integers,
                )
            }
        })
}

fn collect_pointer_offset_memory_loads(
    offset: &AddressOffset,
    current_memory: &SymbolicMemory,
    loads: &mut Vec<(Address, u32)>,
    seen_integers: &mut BTreeSet<u64>,
) -> Result<(), String> {
    match offset.view() {
        OffsetView::Constant(_) | OffsetView::Variable(_) => Ok(()),
        OffsetView::Add(left, right) => {
            collect_pointer_offset_memory_loads(left, current_memory, loads, seen_integers)?;
            collect_pointer_offset_memory_loads(right, current_memory, loads, seen_integers)
        }
        OffsetView::Int32Scaled { index, .. } => collect_shared_machine_memory_loads(
            &index,
            current_memory,
            loads,
            Some(4),
            seen_integers,
        ),
        OffsetView::Int64Scaled { index, .. } => collect_shared_machine_memory_loads(
            &index,
            current_memory,
            loads,
            Some(8),
            seen_integers,
        ),
    }
}

fn collect_bitvector_memory_loads(
    term: &OldMachineTerm,
    current_memory: &SymbolicMemory,
    loads: &mut Vec<(Address, u32)>,
    width: Option<u32>,
    seen_integers: &mut BTreeSet<u64>,
) -> Result<(), String> {
    collect_bitvector_memory_loads_with_width(term, current_memory, loads, width, seen_integers)
}

fn collect_memory_read_descriptor(
    operand: MachineOperandView<'_>,
    current_memory: &SymbolicMemory,
    loads: &mut Vec<(Address, u32)>,
    width: Option<u32>,
    seen_integers: &mut BTreeSet<u64>,
) -> Result<(), String> {
    let (point, pointer, kind) = operand.read_point().expect("read descriptor");
    // Produced reads own an access width and observation point. Their numeric
    // interpretation can be wider (byte promotion) without widening the read.
    // Explicit unmaterialized descriptors retain their caller-supplied width.
    let observation = crate::kernel::eval::is_selected_scalar_read(point, pointer, kind)
        .then(|| crate::kernel::eval::scalar_read_observation(operand).expect("selected read"));
    let memory = observation
        .as_ref()
        .map(|read| read.origin.as_ref().unwrap_or(&read.point).seen_memory())
        .unwrap_or(point.seen_memory());
    if MemoryStateIdentity::of(memory.memory()) == MemoryStateIdentity::of(current_memory) {
        // A point-named read can have a typed access width even when it did
        // not go through legacy comparison selection. In particular, a
        // byte read can occur inside a four-byte comparison carrier.
        let width = observation
            .as_ref()
            .map(|read| read.bytes)
            .or_else(|| {
                point.read_version_id()?;
                crate::kernel::eval::observed_scalar_read_width(point, pointer, kind)
                    // A read named at a point reads its own kind's bytes; a
                    // wider comparison carrier around it reads no more memory.
                    .or(Some(kind.byte_width()))
            })
            .or(width)
            .ok_or_else(|| "current memory load has no statically known byte width".to_string())?;
        loads.push((pointer.clone(), width));
    }
    collect_pointer_offset_memory_loads(&pointer.offset, current_memory, loads, seen_integers)
}

fn collect_bitvector_memory_loads_with_width(
    term: &OldMachineTerm,
    current_memory: &SymbolicMemory,
    loads: &mut Vec<(Address, u32)>,
    width: Option<u32>,
    seen_integers: &mut BTreeSet<u64>,
) -> Result<(), String> {
    match term {
        OldMachineTerm::SharedLeaf(_) => Ok(()),
        OldMachineTerm::Cast {
            spelling: MachineCastSpelling::Generic,
            value,
            from: source,
            ..
        } => collect_bitvector_memory_loads_with_width(
            value,
            current_memory,
            loads,
            Some(source.format().byte_width()),
            seen_integers,
        ),

        OldMachineTerm::RetainedLiteral(_) | OldMachineTerm::RetainedVariable(_) => Ok(()),
        OldMachineTerm::MemoryLoad(..) => collect_memory_read_descriptor(
            MachineOperandView::Old(term),
            current_memory,
            loads,
            width,
            seen_integers,
        ),
        OldMachineTerm::IntegerAddress(pointer, _) => collect_pointer_offset_memory_loads(
            &pointer.offset,
            current_memory,
            loads,
            seen_integers,
        ),
        OldMachineTerm::FloatArithmetic(operation) => {
            let child_width = match operation.format() {
                crate::kernel::KernelFloatType::Float32 => width,
                crate::kernel::KernelFloatType::Float64 => Some(8),
            };
            for operand in operation.written_operands() {
                collect_bitvector_memory_loads_with_width(
                    operand,
                    current_memory,
                    loads,
                    child_width,
                    seen_integers,
                )?;
            }
            Ok(())
        }
        crate::kernel::binary_machine_term!(left, right) => {
            let child_width = if matches!(term, crate::kernel::binary_wide_term!(..)) {
                Some(8)
            } else {
                width
            };
            collect_bitvector_memory_loads_with_width(
                left,
                current_memory,
                loads,
                child_width,
                seen_integers,
            )?;
            collect_bitvector_memory_loads_with_width(
                right,
                current_memory,
                loads,
                child_width,
                seen_integers,
            )
        }
        cast_term!(Int64From32, value)
        | cast_term!(Int64FromUInt32, value)
        | cast_term!(UInt64From32, value)
        | cast_term!(UInt32From64, value)
        | cast_term!(UInt64FromInt32, value)
        | cast_term!(UInt64FromInt64, value) => {
            let child_width = width;
            collect_bitvector_memory_loads_with_width(
                value,
                current_memory,
                loads,
                child_width,
                seen_integers,
            )
        }
        OldMachineTerm::RetainedUnary(unary) => {
            let value = unary.written_child();
            let child_width = width;
            collect_bitvector_memory_loads_with_width(
                value,
                current_memory,
                loads,
                child_width,
                seen_integers,
            )
        }
        OldMachineTerm::IntegerToMachine { value, destination } => {
            let width = Some(match destination {
                MachineIntegerType::Int8 => 1,
                MachineIntegerType::Int16 | MachineIntegerType::UInt16 => 2,
                MachineIntegerType::UInt8 => 1,
                MachineIntegerType::Int32 | MachineIntegerType::UInt32 => 4,
                MachineIntegerType::Int64 | MachineIntegerType::UInt64 => 8,
                MachineIntegerType::Int128 | MachineIntegerType::UInt128 => 16,
            });
            collect_integer_memory_loads_with_width(
                value,
                current_memory,
                loads,
                width,
                seen_integers,
            )
        }
        OldMachineTerm::BoolCast { value, .. } => collect_condition_operand_memory_loads(
            value.producer_view(),
            current_memory,
            loads,
            seen_integers,
        ),
        OldMachineTerm::If {
            condition,
            then_term,
            else_term,
        } => {
            collect_condition_operand_memory_loads(
                condition.producer_view(),
                current_memory,
                loads,
                seen_integers,
            )?;
            collect_bitvector_memory_loads_with_width(
                then_term,
                current_memory,
                loads,
                width,
                seen_integers,
            )?;
            collect_bitvector_memory_loads_with_width(
                else_term,
                current_memory,
                loads,
                width,
                seen_integers,
            )
        }
        OldMachineTerm::RangeFold {
            start,
            end,
            initial,
            body,
            ..
        } => {
            collect_bitvector_memory_loads_with_width(
                start,
                current_memory,
                loads,
                width,
                seen_integers,
            )?;
            collect_bitvector_memory_loads_with_width(
                end,
                current_memory,
                loads,
                width,
                seen_integers,
            )?;
            collect_bitvector_memory_loads_with_width(
                initial,
                current_memory,
                loads,
                width,
                seen_integers,
            )?;
            collect_bitvector_memory_loads_with_width(
                body,
                current_memory,
                loads,
                width,
                seen_integers,
            )
        }
        OldMachineTerm::PureFunctionApplication { arguments, .. } => {
            let _ = (arguments, width, seen_integers);
            Err("opaque pure function may hide a current memory load".into())
        }
        OldMachineTerm::ClickFunctionApplication { .. }
        | OldMachineTerm::PureApplicationCount(_) => {
            Err("opaque Click function may hide a current memory load".into())
        }
        OldMachineTerm::AlgebraicMatch { scrutinee, arms } => {
            collect_algebraic_memory_loads(scrutinee, current_memory, loads, seen_integers)?;
            for arm in arms {
                for binding in &arm.bindings {
                    collect_algebraic_value_memory_loads(
                        binding,
                        current_memory,
                        loads,
                        seen_integers,
                    )?;
                }
                collect_bitvector_memory_loads_with_width(
                    &arm.body,
                    current_memory,
                    loads,
                    width,
                    seen_integers,
                )?;
            }
            Ok(())
        }
    }
}

fn collect_cvalue_memory_loads(
    value: &ProgramValue,
    current_memory: &SymbolicMemory,
    loads: &mut Vec<(Address, u32)>,
    seen_integers: &mut BTreeSet<u64>,
) -> Result<(), String> {
    match value.numeric_value() {
        ProgramValue::PointerInteger(_) => unreachable!("numeric projection"),
        ProgramValue::Int128(term) | ProgramValue::UInt128(term) => {
            collect_bitvector_memory_loads_with_width(
                term,
                current_memory,
                loads,
                Some(16),
                seen_integers,
            )
        }

        ProgramValue::Parameter(term) => {
            collect_algebraic_memory_loads(term, current_memory, loads, seen_integers)
        }
        ProgramValue::Void => Ok(()),
        ProgramValue::Bool(term) | ProgramValue::UInt8(term) => {
            collect_bitvector_memory_loads_with_width(
                term,
                current_memory,
                loads,
                Some(1),
                seen_integers,
            )
        }
        ProgramValue::Int8(term) => collect_bitvector_memory_loads_with_width(
            term,
            current_memory,
            loads,
            Some(1),
            seen_integers,
        ),
        ProgramValue::Int16(term) | ProgramValue::UInt16(term) => {
            collect_bitvector_memory_loads_with_width(
                term,
                current_memory,
                loads,
                Some(2),
                seen_integers,
            )
        }
        ProgramValue::Int32(term) | ProgramValue::UInt32(term) | ProgramValue::Float32(term) => {
            collect_bitvector_memory_loads_with_width(
                term,
                current_memory,
                loads,
                Some(4),
                seen_integers,
            )
        }
        ProgramValue::Int64(term) | ProgramValue::UInt64(term) | ProgramValue::Float64(term) => {
            collect_bitvector_memory_loads_with_width(
                term,
                current_memory,
                loads,
                Some(8),
                seen_integers,
            )
        }
        ProgramValue::Pointer(pointer) => collect_pointer_offset_memory_loads(
            &pointer.address().offset,
            current_memory,
            loads,
            seen_integers,
        ),
    }
}

fn collect_sequence_memory_loads(
    sequence: &SequenceTerm,
    current_memory: &SymbolicMemory,
    loads: &mut Vec<(Address, u32)>,
    seen_integers: &mut BTreeSet<u64>,
) -> Result<(), String> {
    match sequence.node.as_ref() {
        SequenceTermNode::Literal(values) => {
            for value in values.iter() {
                collect_cvalue_memory_loads(value, current_memory, loads, seen_integers)?;
            }
            Ok(())
        }
        SequenceTermNode::Concat(left, right) => {
            collect_sequence_memory_loads(left, current_memory, loads, seen_integers)?;
            collect_sequence_memory_loads(right, current_memory, loads, seen_integers)
        }
    }
}

fn collect_algebraic_value_memory_loads(
    value: &AlgebraicValue,
    current_memory: &SymbolicMemory,
    loads: &mut Vec<(Address, u32)>,
    seen_integers: &mut BTreeSet<u64>,
) -> Result<(), String> {
    match value {
        AlgebraicValue::Program(value) => {
            collect_cvalue_memory_loads(value, current_memory, loads, seen_integers)
        }
        AlgebraicValue::Integer(value) => {
            collect_integer_memory_loads(value, current_memory, loads, seen_integers)
        }
        AlgebraicValue::Algebraic(value) => {
            collect_algebraic_memory_loads(value, current_memory, loads, seen_integers)
        }
    }
}

fn collect_algebraic_memory_loads(
    term: &AlgebraicTerm,
    current_memory: &SymbolicMemory,
    loads: &mut Vec<(Address, u32)>,
    seen_integers: &mut BTreeSet<u64>,
) -> Result<(), String> {
    match &term.node {
        AlgebraicTermNode::Variable(_) => Ok(()),
        AlgebraicTermNode::Constructor { fields, .. } => {
            for field in fields {
                collect_algebraic_value_memory_loads(field, current_memory, loads, seen_integers)?;
            }
            Ok(())
        }
        AlgebraicTermNode::Match { scrutinee, arms } => {
            collect_algebraic_memory_loads(scrutinee, current_memory, loads, seen_integers)?;
            for arm in arms {
                for binding in &arm.bindings {
                    collect_algebraic_value_memory_loads(
                        binding,
                        current_memory,
                        loads,
                        seen_integers,
                    )?;
                }
                collect_algebraic_memory_loads(&arm.body, current_memory, loads, seen_integers)?;
            }
            Ok(())
        }
        AlgebraicTermNode::PureFunctionApplication { arguments, .. } => {
            let _ = (arguments, current_memory, loads, seen_integers);
            Err("opaque algebraic function may hide a current memory load".into())
        }
        AlgebraicTermNode::MemoryLoad {
            point: memory,
            pointer,
        } => collect_bitvector_memory_loads_with_width(
            &AlgebraicTermNode::memory_load_carrier(memory, pointer, &term.algebraic_type),
            current_memory,
            loads,
            Some(crate::kernel::ABSTRACT_VALUE_WIDTH),
            seen_integers,
        ),
        AlgebraicTermNode::If {
            condition,
            then_term,
            else_term,
        } => {
            collect_condition_operand_memory_loads(
                condition.producer_view(),
                current_memory,
                loads,
                seen_integers,
            )?;
            collect_algebraic_memory_loads(then_term, current_memory, loads, seen_integers)?;
            collect_algebraic_memory_loads(else_term, current_memory, loads, seen_integers)
        }
    }
}

fn collect_integer_memory_loads(
    term: &IntegerTerm,
    current_memory: &SymbolicMemory,
    loads: &mut Vec<(Address, u32)>,
    seen_integers: &mut BTreeSet<u64>,
) -> Result<(), String> {
    collect_integer_node_memory_loads(term, current_memory, loads, None, seen_integers)
}

fn collect_integer_memory_loads_with_width(
    term: &SharedIntegerTerm,
    current_memory: &SymbolicMemory,
    loads: &mut Vec<(Address, u32)>,
    width: Option<u32>,
    seen_integers: &mut BTreeSet<u64>,
) -> Result<(), String> {
    if !seen_integers.insert(term.id()) {
        return Ok(());
    }
    if matches!(term.as_ref(), IntegerTerm::AlgebraicMatch { .. }) {
        let root = KernelTermImport::default().integer(term);
        let KernelTermNode::Match(matched) = root.node() else {
            unreachable!("Integer match")
        };
        return retained_matches::collect_match_memory_loads(
            matched,
            current_memory,
            loads,
            width,
            seen_integers,
        );
    }
    if matches!(term.as_ref(), IntegerTerm::RangeFold { .. }) {
        let root = KernelTermImport::default().integer(term);
        let KernelTermNode::Fold(fold) = root.node() else {
            unreachable!("migrated Integer fold");
        };
        return retained_folds::collect_fold_memory_loads(
            fold,
            current_memory,
            loads,
            width,
            seen_integers,
        );
    }
    collect_integer_node_memory_loads(term.as_ref(), current_memory, loads, width, seen_integers)
}

/// Shared arithmetic retains read nodes and Integer conversion carriers.
/// Read their syntax summaries, then resolve each
/// payload against this query's state; never cache memory-dependent results.
fn collect_shared_machine_memory_loads(
    value: &SharedMachineIntegerTerm,
    current_memory: &SymbolicMemory,
    loads: &mut Vec<(Address, u32)>,
    width: Option<u32>,
    seen_integers: &mut BTreeSet<u64>,
) -> Result<(), String> {
    let Some(root) = value.shared_operand() else {
        return collect_bitvector_memory_loads_with_width(
            value.value(),
            current_memory,
            loads,
            width,
            seen_integers,
        );
    };
    collect_shared_machine_root_memory_loads(root, current_memory, loads, width, seen_integers)
}

fn collect_shared_machine_root_memory_loads(
    root: &KernelTerm,
    current_memory: &SymbolicMemory,
    loads: &mut Vec<(Address, u32)>,
    width: Option<u32>,
    seen_integers: &mut BTreeSet<u64>,
) -> Result<(), String> {
    let operand = MachineOperandView::Shared(root);
    // A selected root leaf has no shared arithmetic to summarize. Resolve it
    // directly using the existing width/state/registry rules.
    if let Some(leaf) = operand.read_source() {
        return collect_bitvector_memory_loads_with_width(
            &leaf,
            current_memory,
            loads,
            width,
            seen_integers,
        );
    }
    if operand.written_literal_bits().is_some() {
        return Ok(());
    }
    collect_shared_read_memory_loads(root, current_memory, loads, width, seen_integers)?;
    let interrupted = || "memory-load collection exceeded its checking budget".to_string();
    let leaves = crate::kernel::shared_machine_conversion_leaves(root, || {
        !crate::instrumentation::deadline_exceeded()
    })
    .ok_or_else(interrupted)?;
    for (_, leaf) in leaves.iter() {
        if crate::instrumentation::deadline_exceeded() {
            return Err(interrupted());
        }
        if let KernelTermNode::Match(matched) = leaf.node() {
            retained_matches::collect_match_memory_loads(
                matched,
                current_memory,
                loads,
                width,
                seen_integers,
            )?;
            continue;
        }
        if let KernelTermNode::Fold(fold) = leaf.node() {
            retained_folds::collect_fold_memory_loads(
                fold,
                current_memory,
                loads,
                width,
                seen_integers,
            )?;
            continue;
        }
        if matches!(leaf.node(), KernelTermNode::FloatConvert { .. }) {
            return Err("opaque pure function may hide a current memory load".into());
        }
        // A conversion establishes its own destination width before visiting
        // the Integer payload, independently of surrounding arithmetic/casts.
        collect_bitvector_memory_loads_with_width(
            leaf.machine_conversion_leaf().expect("conversion leaf"),
            current_memory,
            loads,
            width,
            seen_integers,
        )?;
    }
    Ok(())
}

fn collect_shared_read_memory_loads(
    root: &KernelTerm,
    current_memory: &SymbolicMemory,
    loads: &mut Vec<(Address, u32)>,
    width: Option<u32>,
    seen_integers: &mut BTreeSet<u64>,
) -> Result<(), String> {
    let reads = crate::kernel::shared_machine_read_uses(root, width, || {
        !crate::instrumentation::deadline_exceeded_with_work(1)
    })
    .ok_or_else(|| "memory-load collection exceeded its checking budget".to_string())?;
    for ((_, width), read) in reads.iter() {
        if matches!(read.node(), KernelTermNode::MachineWordCall { .. }) {
            return Err("opaque pure function may hide a current memory load".into());
        }
        collect_memory_read_descriptor(
            MachineOperandView::Shared(read),
            current_memory,
            loads,
            *width,
            seen_integers,
        )?;
    }
    Ok(())
}

fn collect_integer_node_memory_loads(
    term: &IntegerTerm,
    current_memory: &SymbolicMemory,
    loads: &mut Vec<(Address, u32)>,
    width: Option<u32>,
    seen_integers: &mut BTreeSet<u64>,
) -> Result<(), String> {
    match term {
        IntegerTerm::Constant(_) | IntegerTerm::Variable(_) => Ok(()),
        IntegerTerm::Machine(value) => collect_shared_machine_memory_loads(
            value,
            current_memory,
            loads,
            Some(match value.ty() {
                MachineIntegerType::UInt8 => 1,
                MachineIntegerType::Int8 => 1,
                MachineIntegerType::Int16 | MachineIntegerType::UInt16 => 2,
                MachineIntegerType::Int32 | MachineIntegerType::UInt32 => 4,
                MachineIntegerType::Int64 | MachineIntegerType::UInt64 => 8,
                MachineIntegerType::Int128 | MachineIntegerType::UInt128 => 16,
            }),
            seen_integers,
        ),
        IntegerTerm::Negate(value) => collect_integer_memory_loads_with_width(
            value,
            current_memory,
            loads,
            width,
            seen_integers,
        ),
        crate::kernel::binary_integer_term!(left, right) => {
            collect_integer_memory_loads_with_width(
                left,
                current_memory,
                loads,
                width,
                seen_integers,
            )?;
            collect_integer_memory_loads_with_width(
                right,
                current_memory,
                loads,
                width,
                seen_integers,
            )
        }
        IntegerTerm::PureFunctionApplication(application) => {
            let _ = (application, current_memory, loads, seen_integers);
            Err("opaque integer function may hide a current memory load".into())
        }
        IntegerTerm::AlgebraicMatch { scrutinee, arms } => {
            collect_algebraic_memory_loads(scrutinee, current_memory, loads, seen_integers)?;
            for arm in arms {
                for binding in &arm.bindings {
                    collect_algebraic_value_memory_loads(
                        binding,
                        current_memory,
                        loads,
                        seen_integers,
                    )?;
                }
                collect_integer_memory_loads_with_width(
                    &arm.body,
                    current_memory,
                    loads,
                    width,
                    seen_integers,
                )?;
            }
            Ok(())
        }
        IntegerTerm::If {
            condition,
            then_term,
            else_term,
        } => {
            collect_condition_operand_memory_loads(
                condition.producer_view(),
                current_memory,
                loads,
                seen_integers,
            )?;
            collect_integer_memory_loads_with_width(
                then_term,
                current_memory,
                loads,
                width,
                seen_integers,
            )?;
            collect_integer_memory_loads_with_width(
                else_term,
                current_memory,
                loads,
                width,
                seen_integers,
            )
        }
        IntegerTerm::RangeFold {
            index,
            initial,
            body,
            ..
        } => {
            match index {
                IntegerRangeFoldIndex::Int32 { start, end }
                | IntegerRangeFoldIndex::UInt64 { start, end } => {
                    let endpoint_width = if matches!(index, IntegerRangeFoldIndex::UInt64 { .. }) {
                        8
                    } else {
                        4
                    };
                    collect_shared_machine_memory_loads(
                        start.machine_operand(),
                        current_memory,
                        loads,
                        Some(endpoint_width),
                        seen_integers,
                    )?;
                    collect_shared_machine_memory_loads(
                        end.machine_operand(),
                        current_memory,
                        loads,
                        Some(endpoint_width),
                        seen_integers,
                    )?;
                }
                IntegerRangeFoldIndex::Integer { start, end } => {
                    collect_integer_memory_loads_with_width(
                        start,
                        current_memory,
                        loads,
                        width,
                        seen_integers,
                    )?;
                    collect_integer_memory_loads_with_width(
                        end,
                        current_memory,
                        loads,
                        width,
                        seen_integers,
                    )?;
                }
            }
            collect_integer_memory_loads_with_width(
                initial,
                current_memory,
                loads,
                width,
                seen_integers,
            )?;
            collect_integer_memory_loads_with_width(
                body,
                current_memory,
                loads,
                width,
                seen_integers,
            )
        }
    }
}

#[cfg(test)]
impl Proposition {
    pub(super) fn peel_implications(&self) -> &Self {
        match self {
            Self::Implies(_, body) => body.peel_implications(),
            _ => self,
        }
    }
}

/// What an equality between an algebraic `if` and a constructor decides:
/// `if c { A } else { B } == K` with `A` a constructor other than `K`'s
/// holds exactly when `c` is false and `B == K`, and with `B` one other than
/// `K`'s exactly when `c` is true and `A == K`. The condition, its value,
/// and the equality of the branch that remains.
fn decided_algebraic_if(
    proposition: &Proposition,
) -> Option<(StoredConditionTerm, bool, Proposition)> {
    let Proposition::Equal(Term::Algebraic(left), Term::Algebraic(right)) = proposition else {
        return None;
    };
    let (conditional, constructor) = match (&left.old_form().node, &right.old_form().node) {
        (AlgebraicTermNode::If { .. }, AlgebraicTermNode::Constructor { .. }) => (left, right),
        (AlgebraicTermNode::Constructor { .. }, AlgebraicTermNode::If { .. }) => (right, left),
        _ => return None,
    };
    let (
        AlgebraicTermNode::If {
            condition,
            then_term,
            else_term,
        },
        AlgebraicTermNode::Constructor { variant, .. },
    ) = (&conditional.old_form().node, &constructor.old_form().node)
    else {
        return None;
    };
    let other_constructor = |term: &AlgebraicTerm| matches!(&term.node, AlgebraicTermNode::Constructor { variant: other, .. } if other != variant);
    let (value, selected) = if other_constructor(then_term) {
        (false, else_term)
    } else if other_constructor(else_term) {
        (true, then_term)
    } else {
        return None;
    };
    Some((
        condition.clone(),
        value,
        Proposition::Equal(
            Term::Algebraic(selected.as_ref().clone().into()),
            Term::Algebraic(constructor.clone()),
        ),
    ))
}

/// Recompute the field equalities justified by one exact equality between
/// applications of the same checked algebraic constructor. This single
/// definition is shared by evidence production, index maintenance, and proof
/// checking so none of those layers can disagree about the rule.
pub(crate) fn algebraic_constructor_field_equalities(
    proposition: &Proposition,
) -> Option<Vec<Proposition>> {
    let Proposition::Equal(Term::Algebraic(left), Term::Algebraic(right)) = proposition else {
        return None;
    };
    if left.old_form().algebraic_type != right.old_form().algebraic_type {
        return None;
    }
    let (
        AlgebraicTermNode::Constructor {
            variant: left_variant,
            ..
        },
        AlgebraicTermNode::Constructor {
            variant: right_variant,
            ..
        },
    ) = (&left.old_form().node, &right.old_form().node)
    else {
        return None;
    };
    if left_variant != right_variant {
        return None;
    }
    let left_fields = left.old_form().checked_constructor_fields()?;
    let right_fields = right.old_form().checked_constructor_fields()?;
    left_fields
        .iter()
        .zip(right_fields)
        .map(|(left, right)| match (left, right) {
            (AlgebraicValue::Program(left), AlgebraicValue::Program(right)) => {
                program_value_comparison_proposition(left, ComparisonOperator::Equal, right)
            }
            (AlgebraicValue::Algebraic(left), AlgebraicValue::Algebraic(right)) => {
                Some(Proposition::Equal(
                    Term::Algebraic(left.clone().into()),
                    Term::Algebraic(right.clone().into()),
                ))
            }
            _ => None,
        })
        .collect()
}

fn is_algebraic_constructor_conflict(proposition: &Proposition) -> bool {
    let Proposition::Equal(Term::Algebraic(left), Term::Algebraic(right)) = proposition else {
        return false;
    };
    if left.old_form().algebraic_type != right.old_form().algebraic_type
        || left.old_form().checked_constructor_fields().is_none()
        || right.old_form().checked_constructor_fields().is_none()
    {
        return false;
    }
    matches!(
        (&left.old_form().node, &right.old_form().node),
        (
            AlgebraicTermNode::Constructor { variant: left, .. },
            AlgebraicTermNode::Constructor { variant: right, .. }
        ) if left != right
    )
}

impl PureFactContext {
    #[cfg(test)]
    pub(crate) fn reset_bitvector_equality_index_fact_visits() {
        BITVECTOR_EQUALITY_INDEX_FACT_VISITS.with(|visits| visits.set(0));
    }

    #[cfg(test)]
    pub(crate) fn bitvector_equality_index_fact_visits() -> usize {
        BITVECTOR_EQUALITY_INDEX_FACT_VISITS.with(Cell::get)
    }

    /// How many condition facts `exact_signed_constant` has examined on this
    /// thread since the last reset.
    #[cfg(test)]
    pub(crate) fn exact_constant_fact_visits() -> usize {
        EXACT_CONSTANT_FACT_VISITS.with(Cell::get)
    }

    /// How many condition facts the condition-fact queries have examined on
    /// this thread since the last reset.
    #[cfg(test)]
    pub(crate) fn condition_fact_visits() -> usize {
        CONDITION_FACT_VISITS.with(Cell::get)
    }

    #[cfg(test)]
    pub(crate) fn reset_condition_fact_visits() {
        CONDITION_FACT_VISITS.with(|visits| visits.set(0));
    }

    #[cfg(test)]
    pub(crate) fn reset_exact_constant_fact_visits() {
        EXACT_CONSTANT_FACT_VISITS.with(|visits| visits.set(0));
    }

    fn fingerprint<T: std::hash::Hash>(tag: u64, value: &T) -> u64 {
        let mut hasher = std::collections::hash_map::DefaultHasher::new();
        std::hash::Hasher::write_u64(&mut hasher, tag);
        std::hash::Hash::hash(value, &mut hasher);
        std::hash::Hasher::finish(&hasher)
    }

    fn recompute_content_fingerprint(&mut self) {
        let mut fingerprint = 0;
        for (condition, value) in self.condition_facts.scan_stored_for_upkeep() {
            fingerprint ^= Self::fingerprint(1, &(condition, value));
        }
        for fact in self.prop_facts.scan_for_upkeep() {
            fingerprint ^= Self::fingerprint(2, fact);
        }
        for (variable, definitions) in self
            .equality_graph
            .admitted
            .typed_pointer_read_definitions
            .iter()
        {
            for (key, (value, _)) in definitions.iter() {
                fingerprint ^= Self::typed_pointer_read_fingerprint(*variable, key, value);
            }
        }
        for resources in self.resource_compositions.scan_for_upkeep() {
            fingerprint ^= Self::fingerprint(3, resources);
        }
        if let Some(owners) = &self.store_owners {
            fingerprint ^= Self::fingerprint(5, owners);
        }
        fingerprint ^= self.reasoning_policy.fingerprint();
        self.content_fingerprint = fingerprint;
    }

    /// [`Self::adjust_signed_order_bound_spelled`] for the fact, and for a native 8- or
    /// 16-bit comparison also for the `int32` comparison of its widenings,
    /// the same fact (rule K8), which the index reads.
    fn adjust_signed_order_bound(&mut self, field: &StoredConditionTerm, value: bool) {
        self.adjust_signed_order_bound_spelled(field, value);
        if let Some(widened) =
            crate::kernel::machine_integer::comparison::narrow_fact_widening(field.producer_view())
        {
            self.adjust_signed_order_bound_spelled(&widened, value);
        }
    }

    fn adjust_signed_order_bound_spelled(&mut self, field: &StoredConditionTerm, value: bool) {
        self.checked_order_bounds.adjust(field, value);
        self.order_facts_by_lower.adjust(field, value);
        self.signed_variable_chains
            .adjust(field.producer_view(), value);
        let Some(view) = retained_order_bounds::order_view(field.producer_view(), value) else {
            return;
        };
        self.file_order_bound_view(view, &Proposition::condition_is(field.clone(), value));
    }

    fn file_order_bound_view(
        &mut self,
        view: super::machine_integer::comparison::NativeComparisonView<'_>,
        source: &Proposition,
    ) {
        let index = match view.format {
            MachineIntegerType::Int32 => &mut self.signed_order_bounds,
            MachineIntegerType::UInt32 => &mut self.uint32_order_bounds,
            MachineIntegerType::Int64 => &mut self.int64_signed_order_bounds,
            MachineIntegerType::UInt64 => &mut self.uint64_order_bounds,
            _ => return,
        };
        index.adjust(&view, source);
        let kind = match view.format {
            MachineIntegerType::UInt64 => 0,
            MachineIntegerType::Int64 => 1,
            _ => return,
        };
        let [left, right] = view
            .operands
            .each_ref()
            .map(|operand| operand.operand_view());
        let strict = view.relation == super::machine_integer::Relation::Less;
        for (direction, from, to) in [(0, left, right), (1, right, left)] {
            self.wide_order_edges[kind][direction].adjust(view.format, from, to, strict);
        }
    }

    /// File the block and polarity only for equality with the null pointer
    /// itself. A displaced address in the null block is not a null test.
    fn adjust_null_pointer_offset(
        &mut self,
        condition: &crate::kernel::StoredConditionTerm,
        value: bool,
    ) {
        let Some([left, right]) = condition.operand_view().pointer_addresses() else {
            return;
        };
        let pointer = match (left.is_null(), right.is_null()) {
            (true, false) => right,
            (false, true) => left,
            _ => return,
        };
        let pointer = pointer.written().expect("written null comparison operand");
        let offset = &pointer.offset;
        let blocks = self
            .null_pointer_offsets
            .get(offset)
            .cloned()
            .unwrap_or_default()
            .with_value((pointer.base.clone(), value));
        self.null_pointer_offsets = self
            .null_pointer_offsets
            .with_inserted(offset.clone(), blocks);
    }

    /// Files one exact pointer equality under both
    /// of its sides. Only a *true* equality says two spellings are one
    /// address; a false one is not an alias and never enters the index.
    fn adjust_pointer_address_source(
        &mut self,
        key: StoredConditionTerm,
        source: &StoredConditionTerm,
    ) -> Option<StoredConditionTerm> {
        let sources = self
            .equality_graph
            .admitted
            .pointer_address_sources
            .get(&key)
            .cloned()
            .unwrap_or_default();
        let sources = sources.with_value(source.clone());
        let selected = sources.iter().next().cloned();
        self.equality_graph.admitted.pointer_address_sources = if sources.is_empty() {
            self.equality_graph
                .admitted
                .pointer_address_sources
                .without_key(&key)
        } else {
            self.equality_graph
                .admitted
                .pointer_address_sources
                .with_inserted(key, sources)
        };
        selected
    }

    fn index_pointer_alignment(&mut self, condition: &StoredConditionTerm, value: bool) {
        if !value {
            return;
        }
        let Some((pointer, alignment)) = condition.as_pointer_alignment() else {
            return;
        };
        if !alignment.is_power_of_two() {
            return;
        }
        let key = (pointer.clone(), alignment);
        let index = &mut self.equality_graph.admitted.pointer_alignment_facts;
        let sources = index
            .get(&key)
            .cloned()
            .unwrap_or_default()
            .with_value(condition.clone());
        index.insert(key, sources);
        self.equality_graph.register_alignment(pointer, alignment);
    }

    fn adjust_address_base_alias(&mut self, condition: &StoredConditionTerm, value: bool) {
        if !value {
            return;
        }
        let Some(pair) = condition.compared_pointer_addresses() else {
            return;
        };
        let [left, right] = pair
            .each_ref()
            .map(|address| address.written().expect("written alias endpoint"));
        if left == right {
            return;
        }
        let key = if left < right {
            StoredConditionTerm::address_equal(left, right)
        } else {
            StoredConditionTerm::address_equal(right, left)
        };
        let source = self.adjust_pointer_address_source(key.clone(), condition);
        if left.base.is_local_block() || right.base.is_local_block() {
            self.equality_graph.admitted.local_pointer_aliases = if source.is_some() {
                self.equality_graph
                    .admitted
                    .local_pointer_aliases
                    .with_value(key)
            } else {
                self.equality_graph
                    .admitted
                    .local_pointer_aliases
                    .without_value(&key)
            };
        }
        for (key, alias) in [(left, right), (right, left)] {
            let aliases = self
                .equality_graph
                .admitted
                .address_base_aliases
                .get(key)
                .cloned()
                .unwrap_or_default();
            let aliases = if let Some(source) = &source {
                aliases.with_inserted(alias.clone(), source.clone())
            } else {
                aliases.without_key(alias)
            };
            let filed = !aliases.is_empty();
            self.equality_graph.admitted.address_base_aliases = if filed {
                self.equality_graph
                    .admitted
                    .address_base_aliases
                    .with_inserted(key.clone(), aliases)
            } else {
                self.equality_graph
                    .admitted
                    .address_base_aliases
                    .without_key(key)
            };
            let bucket = memory_reasoning::parameter_alias_bucket(key);
            if filed {
                self.equality_graph
                    .admitted
                    .numeric_address_connectivity
                    .mark_pointer_alias_bucket(&bucket);
            }
            let endpoints = self
                .equality_graph
                .admitted
                .pointer_alias_endpoints_by_object
                .get(&bucket)
                .cloned()
                .unwrap_or_default();
            let endpoints = if filed {
                endpoints.with_value(key.clone())
            } else {
                endpoints.without_value(key)
            };
            self.equality_graph
                .admitted
                .pointer_alias_endpoints_by_object = if endpoints.is_empty() {
                self.equality_graph
                    .admitted
                    .pointer_alias_endpoints_by_object
                    .without_key(&bucket)
            } else {
                self.equality_graph
                    .admitted
                    .pointer_alias_endpoints_by_object
                    .with_inserted(bucket, endpoints)
            };
        }
        self.equality_graph.add_equality(left, right);
    }

    pub(in crate::kernel) fn provenance_equal(&self, left: &Address, right: &Address) -> bool {
        left == right
            || self
                .equality_graph
                .admitted
                .provenance_graph
                .equal(left, right)
            || self.equality_graph.provenance_equal(left, right)
            || crate::kernel::memory_history::pointer_read_provenance_equal(left, right, self)
            || self
                .equality_graph
                .admitted
                .provenance_graph
                .unique_direct_alias(right)
                .is_some_and(|alias| {
                    crate::instrumentation::record_deterministic_work(1);
                    crate::kernel::memory_history::pointer_read_provenance_equal(left, alias, self)
                })
            || self
                .equality_graph
                .admitted
                .provenance_graph
                .unique_direct_alias(left)
                .is_some_and(|alias| {
                    crate::instrumentation::record_deterministic_work(1);
                    crate::kernel::memory_history::pointer_read_provenance_equal(alias, right, self)
                })
    }

    pub(in crate::kernel) fn bounds_owners_equal(&self, a: &Address, b: &Address) -> bool {
        self.equality_graph.admitted.bounds_graph.equal(a, b)
            || self.equality_graph.bounds_owners_equal(a, b)
            || crate::kernel::memory_history::pointer_read_bounds_equal(a, b, self)
            || self
                .equality_graph
                .admitted
                .bounds_graph
                .unique_direct_alias(b)
                .is_some_and(|alias| {
                    crate::instrumentation::record_deterministic_work(1);
                    crate::kernel::memory_history::pointer_read_bounds_equal(a, alias, self)
                })
            || self
                .equality_graph
                .admitted
                .bounds_graph
                .unique_direct_alias(a)
                .is_some_and(|alias| {
                    crate::instrumentation::record_deterministic_work(1);
                    crate::kernel::memory_history::pointer_read_bounds_equal(alias, b, self)
                })
    }

    /// Whether two pointer values agree in every component but their
    /// address: provenance, array object and bounds, and a wide pointer's
    /// metadata ([`Self::pointer_metadata_known_equal`]). A caller that then
    /// proves the addresses equal has proved the values equal, so a wide
    /// pointer never matches a thin one, nor one of an unproven count. A
    /// thin pointer's match is unchanged.
    pub(in crate::kernel) fn pointer_provenance_match(
        &self,
        left: &Pointer,
        right: &Pointer,
    ) -> bool {
        // A complete read can carry a pointer copied from a different cell.
        // Compare the producer's entire stored value once; scalar address
        // aliases and partial stores cannot supply its provenance or bounds.
        let stored_value = |value: &Pointer| {
            // A cast or member selection has already chosen its own view.
            // Recover only the untouched opaque value of a complete read.
            if value.bounds_are_known()
                || value.bounds().is_some()
                || value.bounds_owner() != Some(value.provenance())
            {
                return None;
            }
            crate::kernel::memory_history::complete_pointer_read_value(value.provenance())
        };
        pointer_checks::complete_match(
            left,
            right,
            |a, b| self.pointer_provenance_match_without_stored_values(a, b),
            stored_value,
        )
    }

    fn pointer_provenance_match_without_stored_values(
        &self,
        left: &Pointer,
        right: &Pointer,
    ) -> bool {
        if !self.pointer_metadata_known_equal(left, right) {
            return false;
        }
        // Null is one pointer value, with no allocation or selected object.
        // Establishing its zero address therefore does not transfer authority.
        ((left.is_null() || self.pointers_known_equal(left.address(), &Address::null()))
            && (right.is_null() || self.pointers_known_equal(right.address(), &Address::null())))
            || self
                .equality_graph
                .admitted
                .pointer_value_classes
                .equal(left, right)
            || self.equality_graph.knows_pointer_equation(
                crate::kernel::WrittenPointerEquality::Pointer([left, right]),
                true,
            )
            || pointer_checks::origins_match(
                pointer_checks::Origins::native(left),
                pointer_checks::Origins::native(right),
                self,
            )
    }

    /// Whether two pointer values carry known-equal metadata: both thin, or
    /// both wide with element counts that are one term or one `UInt64`
    /// class. One indexed class lookup of the two counts, read in place
    /// from the values; nothing else is consulted
    /// (`design/rust-slice-values.md`, "Equality").
    pub(in crate::kernel) fn pointer_metadata_known_equal(
        &self,
        left: &Pointer,
        right: &Pointer,
    ) -> bool {
        if left.same_metadata_as(right) {
            return true;
        }
        match (
            left.shared().element_count_operand(),
            right.shared().element_count_operand(),
        ) {
            (Some(left), Some(right)) => self.equality_graph.are_uint64_equal(left, right),
            _ => false,
        }
    }

    /// `same_allocation(p, q)`: the two pointers were derived from one
    /// allocation, so their provenances are one class, and neither is null.
    fn adjust_same_allocation_fact(&mut self, proposition: &Proposition) {
        let Some((left, right)) = same_allocation_pointers(proposition) else {
            return;
        };
        self.equality_graph.admitted.provenance_graph.insert(
            left.provenance(),
            right.provenance(),
            |a, _| a.clone(),
        );
        for pointer in [left, right] {
            self.equality_graph.admitted.nonnull_allocations = self
                .equality_graph
                .admitted
                .nonnull_allocations
                .with_value(pointer.provenance().object_identity());
        }
    }

    /// Whether a stated `same_allocation` names this allocation, so that a
    /// pointer derived from it is not null. One indexed lookup.
    pub(in crate::kernel) fn allocation_known_nonnull(&self, allocation: &Address) -> bool {
        crate::instrumentation::record_deterministic_work(1);
        self.equality_graph
            .admitted
            .nonnull_allocations
            .contains(&allocation.object_identity())
    }

    /// `same_allocation(p, q)` holds: both pointers are not null and their
    /// provenances are one allocation.
    pub(in crate::kernel) fn knows_same_allocation(&self, left: &Pointer, right: &Pointer) -> bool {
        let nonnull = |pointer: &Pointer| {
            self.allocation_known_nonnull(pointer.provenance())
                || self.decide_boolean_operand(
                    crate::kernel::eval::pointer_object_is_null_condition(pointer.address())
                        .producer_view(),
                ) == Some(false)
        };
        nonnull(left)
            && nonnull(right)
            && self.provenance_equal(left.provenance(), right.provenance())
    }

    fn adjust_pointer_equality(&mut self, proposition: &Proposition) {
        let pair;
        let (left, right) = match proposition {
            Proposition::Equal(
                term_source_0 @ Term::ProgramValue(_),
                term_source_1 @ Term::ProgramValue(_),
            ) if let Some(ProgramValue::Pointer(left)) = term_source_0.program_value_native()
                && let Some(ProgramValue::Pointer(right)) =
                    term_source_1.program_value_native() =>
            {
                (left, right)
            }
            Proposition::ConditionIs(condition, true) => {
                let Some(pointers) = condition.producer_view().written_pointer_values() else {
                    return;
                };
                pair = pointers;
                (&pair[0], &pair[1])
            }
            _ => return,
        };
        let key = (left.clone(), right.clone());
        self.equality_graph.admitted.pointer_equalities = self
            .equality_graph
            .admitted
            .pointer_equalities
            .with_value(key);
        self.equality_graph.admitted.provenance_graph.insert(
            left.provenance(),
            right.provenance(),
            |a, _| a.clone(),
        );
        if left.bounds().is_none()
            && right.bounds().is_none()
            && !left.bounds_are_known()
            && !right.bounds_are_known()
            && let Some((a, b)) = left.bounds_owner().zip(right.bounds_owner())
        {
            self.equality_graph
                .admitted
                .bounds_graph
                .insert(a, b, |a, _| a.clone());
        }
        self.equality_graph.admitted.pointer_value_classes.insert(
            left,
            right,
            super::pointer_provenance::prefer_pointer,
        );
        self.equality_graph.add_pointer_equality(left, right);
    }

    fn adjust_algebraic_graph_equality(&mut self, proposition: &Proposition) {
        let Some((left, right)) = proposition.written_algebraic_sides() else {
            return;
        };
        if left.algebraic_type != right.algebraic_type
            || !left.is_well_formed()
            || !right.is_well_formed()
        {
            return;
        }
        // Retained explicit edges use stable IDs. Deep model keys never enter
        // the persistent graph or its support-count map.
        let atom = |term: &AlgebraicTerm| {
            SharedPureApplication::intern(
                "equality:algebraic-edge".into(),
                vec![PureFunctionArgument::algebraic(term.clone())],
            )
        };
        let (left_atom, right_atom) = (atom(left), atom(right));
        let edge = if left_atom <= right_atom {
            (left_atom, right_atom)
        } else {
            (right_atom, left_atom)
        };
        self.equality_graph
            .admitted
            .algebraic_graph_equalities
            .insert(edge, ());
        self.equality_graph.add_algebraic_equality(left, right);
    }

    fn adjust_uint64_graph_equality(&mut self, condition: BooleanOperandView<'_>, value: bool) {
        let (Some((MachineIntegerType::Int64, CompareRelation::Equal, operands)), true) =
            (condition.comparison(), value)
        else {
            return;
        };
        let [left, right] = operands;
        self.equality_graph.add_uint64_equality(left, right);
    }

    pub(in crate::kernel) fn uint64_values_known_equal(
        &self,
        left: &OldMachineTerm,
        right: &OldMachineTerm,
    ) -> bool {
        self.equality_graph.are_uint64_equal(left, right)
    }

    /// [`Self::adjust_int32_graph_equality_spelled`] for the fact, and for a native 8- or
    /// 16-bit comparison also for the `int32` comparison of its widenings,
    /// the same fact (rule K8), which the index reads.
    fn adjust_int32_graph_equality(&mut self, condition: &StoredConditionTerm, value: bool) {
        if !value {
            return;
        }
        self.adjust_int32_graph_equality_spelled(condition);
        if let Some(widened) = crate::kernel::machine_integer::comparison::narrow_fact_widening(
            condition.producer_view(),
        ) {
            self.adjust_int32_graph_equality_spelled(&widened);
        }
    }

    fn adjust_int32_graph_equality_spelled(&mut self, condition: &StoredConditionTerm) {
        if let Some((
            MachineIntegerType::Int32 | MachineIntegerType::UInt32,
            CompareRelation::Equal,
            [left, right],
        )) = condition.producer_view().comparison()
        {
            self.equality_graph.add_int32_equality(left, right);
        } else if let Some((left, right)) = condition.true_pointer_offset_sides()
            && let Some((left, right)) = shared_element_index_from_offset(left, 4)
                .zip(shared_element_index_from_offset(right, 4))
        {
            self.equality_graph
                .add_int32_equality(left.operand_view(), right.operand_view());
        }
    }

    /// Diagnostic-only access to already admitted read equalities.
    pub(crate) fn read_equality_checkpoint(&self) -> crate::kernel::ReadEqualityCheckpoint {
        self.equality_graph.read_equality_checkpoint()
    }

    pub(crate) fn read_equalities_since(
        &self,
        checkpoint: &crate::kernel::ReadEqualityCheckpoint,
    ) -> crate::kernel::ReadEqualityDelta {
        self.equality_graph.read_equalities_since(checkpoint)
    }

    /// File the typed producer's checked value against an exact defining
    /// equation already admitted on this path. Plain propositions cannot
    /// create this bridge; the execution fact must carry producer metadata.
    pub(in crate::kernel) fn assume_execution_pure_fact(
        mut self,
        fact: &ExecutionPureFact,
    ) -> Self {
        self = self.assume_shared_proposition(fact.shared_proposition());
        if !fact.is_certified() {
            return self;
        }
        if fact.has_checked_pointer_read() {
            fact.retain_pointer_read_definition(&self);
        }
        let Some(
            binding @ GeneratedLoadBinding::Exact {
                variable,
                pointer: address,
                load: OldMachineTerm::MemoryLoad(memory, _, kind),
                typed_pointer_value: Some(value),
                ..
            },
        ) = fact.generated_load_binding()
        else {
            return self;
        };
        if Some(*kind) != LoadKind::of_type(ProgramType::Int32Pointer)
            || crate::kernel::registered_load_bytes_for_variable(variable)
                != Some(C_POINTER_BYTE_WIDTH)
            || !generated_load_binding_matches_proposition(binding, fact.proposition())
            || crate::kernel::eval::typed_pointer_read_variable(value) != Some(*variable)
        {
            return self;
        }
        // The exact proposition was admitted above. The retained producer
        // binding supplies the read descriptor independently of its spelling.
        self.file_typed_pointer_read(*variable, memory, address, value);
        self
    }

    /// Select one unambiguous certified program read retained in this
    /// context. Its immutable pair comes from the retained binding, not the
    /// live naming registry. No definition is published to sibling contexts.
    pub(in crate::kernel) fn retained_pointer_read_application(
        &self,
        value: &Address,
    ) -> Option<Address> {
        let variable = crate::kernel::eval::typed_pointer_read_variable(value)?;
        let definitions = self
            .equality_graph
            .admitted
            .typed_pointer_read_definitions
            .get(&variable)?;
        if definitions.len() != 1 {
            return None;
        }
        let ((_, address), (retained, source)) = definitions.iter().next()?;
        (retained == value).then(|| Address::loaded_value_at(source, address))
    }

    /// Publish a typed read's definition and locally checked source equality.
    /// The graph is part of the trusted kernel. One exact materialization or
    /// separate store edge is checked here;
    /// equality queries never search history.
    /// No proposition or read authority is introduced. Checked unions belong
    /// only to this persistent proof context; definitions are unconditional.
    #[cfg(test)]
    pub(in crate::kernel) fn register_pointer_read(
        &self,
        value: &Address,
        memory: &SharedMemory,
        address: &Address,
    ) {
        self.register_pointer_read_at(value, &crate::kernel::ProgramPoint::at(memory), address);
    }

    /// [`Self::register_pointer_read`] of a read made at `site`, when the
    /// producer has one: the reads it names record that site.
    pub(in crate::kernel) fn register_pointer_read_at(
        &self,
        value: &Address,
        site: &ProgramPoint,
        address: &Address,
    ) {
        self.equality_graph
            .register_pointer_read_definition_at(value, site, address);
        self.register_pointer_read_source(site, address);
    }

    /// Reconcile a retained, checked pointer read with a cached alias value.
    /// Only spellings in its checked address class are queried in this exact
    /// state. Logical term construction does not perform this cell search.
    /// The read was made at `site`.
    pub(in crate::kernel) fn register_checked_pointer_read_at(
        &self,
        value: &Address,
        site: &ProgramPoint,
        address: &Address,
    ) {
        self.register_pointer_read_at(value, site, address);
        self.register_cached_pointer_read_value(site, address);
    }

    fn register_cached_pointer_read_value(&self, site: &ProgramPoint, address: &Address) {
        let memory = site.seen_memory();
        let start = crate::kernel::prelude::canonical_load_projection_source(&memory, address)
            .unwrap_or_else(|| memory.clone());
        for spelling in self.equality_graph.pointer_spellings(address) {
            if let Some(ProgramValue::Pointer(value)) = start.known_value(&spelling) {
                self.equality_graph.add_checked_pointer_equality(
                    &Pointer::new(
                        Address::loaded_value_at(site, address),
                        value.program_type(),
                    ),
                    &value,
                );
                return;
            }
        }
    }

    /// This rule relates load applications only. An execution value's bridge
    /// remains scoped to its certified binding, including restricted contexts.
    fn register_pointer_read_source(&self, site: &ProgramPoint, address: &Address) {
        if let Some(source) = self.pointer_read_source(site, address) {
            self.equality_graph.add_checked_pointer_read_equality(
                &Address::loaded_value_at(site, address),
                &Address::loaded_value_at(&source, address),
            );
        }
    }

    pub(in crate::kernel) fn pointer_read_source(
        &self,
        site: &ProgramPoint,
        address: &Address,
    ) -> Option<ProgramPoint> {
        // This producer names an LP64 pointer read, whose width is known
        // even when no scalar load was recorded at the same address.
        let bytes = crate::kernel::C_POINTER_BYTE_WIDTH;
        let derivation = site.seen_memory().derivation()?;
        match derivation.as_ref() {
            MemoryDerivation::CellsSeeded { run, .. } => run.read_source(address, bytes),
            MemoryDerivation::Store {
                base,
                pointer: write,
                value,
            } => {
                // Select over exactly one store. Align to its explicitly
                // named block using established graph equality, then check
                // complete byte separation, or use the selected ownership
                // composition's two disjoint complete cells. This checks one
                // store edge; it never searches older states.
                let read = if write.blocks_proven_distinct(address) {
                    Some(address.clone())
                } else {
                    self.equality_graph.pointer_in_block(address, &write.base)
                };
                let separate = read.is_some_and(|read| {
                    crate::kernel::reasoning::exact_access_byte_overlap(
                        write,
                        value.byte_width(),
                        &read,
                        bytes,
                    ) == Some(crate::kernel::reasoning::AccessByteOverlap::Separate)
                })
                    || crate::kernel::memory_history::indexed_store_byte_separation_evidence(
                        write,
                        value.byte_width(),
                        address,
                        bytes,
                        self,
                    )
                    .is_some();
                let [before] = &*site.path_link().predecessors() else {
                    return None;
                };
                // The store's base is the predecessor's state, or a view of
                // it that named more of its cells there.
                let before_memory = before.memory()?;
                (separate
                    && (before_memory.arena_id() == base.arena_id()
                        || before.matches_indexed_view(base)))
                .then(|| ProgramPoint::of_fact(base.memory(), before))
            }
            _ => None,
        }
    }

    /// File `variable` as the typed pointer read of `address` at `point`,
    /// the point the read was made at.
    fn file_typed_pointer_read(
        &mut self,
        variable: Variable,
        point: &ProgramPoint,
        address: &Address,
        value: &Address,
    ) {
        let memory = point.seen_memory();
        let site = point;
        let key = (memory.arena_id(), address.clone());
        let definitions = self
            .equality_graph
            .admitted
            .typed_pointer_read_definitions
            .get(&variable)
            .cloned()
            .unwrap_or_default();
        if definitions.contains_key(&key) {
            return;
        }
        let definitions = definitions.with_inserted(key.clone(), (value.clone(), point.clone()));
        self.equality_graph.admitted.typed_pointer_read_definitions = self
            .equality_graph
            .admitted
            .typed_pointer_read_definitions
            .with_inserted(variable, definitions);
        self.content_fingerprint ^= Self::typed_pointer_read_fingerprint(variable, &key, value);
        self.equality_graph
            .add_equality(value, &Address::loaded_value_at(site, address));
        self.register_pointer_read_source(site, address);
        self.register_cached_pointer_read_value(site, address);
    }

    fn typed_pointer_read_fingerprint(
        variable: Variable,
        key: &((u32, u32), Address),
        value: &Address,
    ) -> u64 {
        Self::fingerprint(4, &(variable, key, value))
    }

    fn adjust_pointer_offset_alias(&mut self, condition: &StoredConditionTerm, value: bool) {
        if !value || condition.operand_view().pointer_addresses().is_some() {
            return;
        }
        let Some((left, right)) = condition.true_pointer_offset_sides() else {
            return;
        };
        if left == right {
            return;
        }
        let ordered = if left < right {
            [left, right]
        } else {
            [right, left]
        };
        let key = WrittenPointerEquality::Offset(ordered).stored();
        let source = self.adjust_pointer_address_source(key, condition);
        let retained = source.is_some();
        for (key, alias) in [(left, right), (right, left)] {
            let aliases = self
                .equality_graph
                .admitted
                .pointer_offset_aliases
                .get(key)
                .cloned()
                .unwrap_or_default();
            let aliases = if retained {
                aliases.with_value(alias.clone())
            } else {
                aliases.without_value(alias)
            };
            let root = crate::kernel::primitives::offset_root_atom(alias);
            let rooted = self
                .equality_graph
                .admitted
                .pointer_offset_aliases_by_root
                .get(&root)
                .cloned()
                .unwrap_or_default();
            let pair = (key.clone(), alias.clone());
            let rooted = if retained {
                rooted.with_value(pair)
            } else {
                rooted.without_value(&pair)
            };
            self.equality_graph.admitted.pointer_offset_aliases_by_root = if rooted.is_empty() {
                self.equality_graph
                    .admitted
                    .pointer_offset_aliases_by_root
                    .without_key(&root)
            } else {
                self.equality_graph
                    .admitted
                    .pointer_offset_aliases_by_root
                    .with_inserted(root, rooted)
            };
            self.equality_graph.admitted.pointer_offset_aliases = if aliases.is_empty() {
                self.equality_graph
                    .admitted
                    .pointer_offset_aliases
                    .without_key(key)
            } else {
                self.equality_graph
                    .admitted
                    .pointer_offset_aliases
                    .with_inserted(key.clone(), aliases)
            };
        }
        self.equality_graph.add_offset_equality(left, right);
    }

    /// The offsets with a same-block exact alias whose root atom is `root`
    /// (`resource_algebra::offset_root_atom`): by symmetry of the stated
    /// equalities, the bases one hop from an address at that root. Keyed by
    /// the root, so the answer costs the equalities naming it.
    pub(in crate::kernel) fn offsets_with_an_alias_at_root(
        &self,
        root: &Option<AddressOffset>,
    ) -> Vec<AddressOffset> {
        self.equality_graph.offsets_with_an_alias_at_root(root)
    }

    /// Whether any exact equality joins two blocks.
    pub(in crate::kernel) fn has_address_base_aliases(&self) -> bool {
        self.equality_graph.has_address_base_aliases()
    }

    pub(crate) fn exact_pointer_offset_aliases(
        &self,
        pointer: &Address,
    ) -> impl Iterator<Item = Address> + '_ {
        self.equality_graph.exact_pointer_offset_aliases(pointer)
    }

    pub(in crate::kernel) fn exact_pointer_offset_alias_count(&self, pointer: &Address) -> usize {
        self.equality_graph
            .exact_pointer_offset_alias_count(pointer)
    }

    /// Re-express one selected address using checked graph equality to a
    /// supplied base. This proposes a spelling, not separation authority;
    /// consumers recheck the full pointer equality and complete byte ranges.
    /// `pointer` spelled in `block` when they are one block or one affine
    /// class of the graph. The shallow half of
    /// [`crate::kernel::reasoning::pointer_in_block_for_memory_resolution`]:
    /// no state comparison. It locates an address and grants no access.
    pub(in crate::kernel) fn pointer_in_block(
        &self,
        pointer: &Address,
        block: &AddressBase,
    ) -> Option<Address> {
        if pointer.base == *block {
            return Some(pointer.clone());
        }
        self.equality_graph.pointer_in_block(pointer, block)
    }

    pub(in crate::kernel) fn pointer_at_known_base(
        &self,
        pointer: &Address,
        base: &Address,
    ) -> Option<Address> {
        self.equality_graph.pointer_at_base(pointer, base)
    }

    /// Retain the supplying native index while aligning one selected address.
    /// The spelling supplies no range bounds or access authority.
    pub(in crate::kernel) fn pointer_at_known_base_with_wide_index(
        &self,
        pointer: &Address,
        base: &Address,
    ) -> Option<Address> {
        self.equality_graph
            .pointer_at_base_with_wide_index(pointer, base)
    }

    /// Re-express a selected field only when the maintained affine classes
    /// give a constant byte displacement. This does not expand producer
    /// expressions or retry symbolic range-bound reasoning.
    pub(in crate::kernel) fn pointer_at_known_constant_base(
        &self,
        pointer: &Address,
        base: &Address,
    ) -> Option<Address> {
        fn constant_spine(pointer: &Address) -> Option<(Address, i64)> {
            let mut offset = &pointer.offset;
            let mut bytes = 0i64;
            while let OffsetView::Add(left, right) = offset.view() {
                crate::instrumentation::record_deterministic_work(1);
                let (rest, extra) = match (left.view(), right.view()) {
                    (_, OffsetView::Constant(extra)) => (left, extra),
                    (OffsetView::Constant(extra), _) => (right, extra),
                    _ => break,
                };
                bytes = bytes.checked_add(extra)?;
                offset = rest;
            }
            // A wholly constant offset is its block's origin displaced by
            // it, as `parent->right` is `parent` plus the field's offset.
            if let OffsetView::Constant(extra) = offset.view() {
                return Some((
                    pointer.with_offset(AddressOffset::constant(0)),
                    bytes.checked_add(extra)?,
                ));
            }
            Some((pointer.with_offset(offset.clone()), bytes))
        }
        let (origin, displacement) = constant_spine(pointer)?;
        let (base_origin, base_displacement) = constant_spine(base)?;
        // For residual symbolic arithmetic, consult only recorded affine
        // coordinates. Term registration here would revisit array-index
        // dependencies after the direct membership check already failed.
        if matches!(origin.offset.view(), OffsetView::Add(..))
            || matches!(base_origin.offset.view(), OffsetView::Add(..))
        {
            return self.equality_graph.pointer_at_constant_base(pointer, base);
        }
        if self.equality_graph.are_equal(&origin, &base_origin) {
            return Some(base.with_offset(AddressOffset::add(
                base.offset.clone(),
                AddressOffset::constant(displacement.checked_sub(base_displacement)?),
            )));
        }
        self.equality_graph.pointer_at_constant_base(pointer, base)
    }

    /// The pointers an exact fact proves equal to this one, in the index's
    /// own order. One hop: an alias of an alias is not reported, so the
    /// answer is bounded by the equalities stated about this pointer and no
    /// query walks an equality graph.
    /// The pointers with at least one exact alias, in pointer order.
    pub(crate) fn exactly_aliased_pointers(&self) -> impl ExactSizeIterator<Item = &Address> {
        self.equality_graph.exactly_aliased_pointers()
    }

    pub(crate) fn exact_pointer_aliases(
        &self,
        pointer: &Address,
    ) -> impl Iterator<Item = &Address> {
        self.equality_graph.exact_pointer_aliases(pointer)
    }

    /// The pointers a chain of recorded cross-block equalities joins to
    /// `pointer`. Address-only equalities are edges too, so this proposes
    /// candidates and grants nothing; consumers recheck full equality.
    pub(in crate::kernel) fn pointer_alias_class(&self, pointer: &Address) -> Vec<Address> {
        self.equality_graph.pointer_alias_class(pointer)
    }

    pub(super) fn rebuild_null_pointer_offsets(&mut self) {
        self.null_pointer_offsets = crate::persistent::PersistentMap::default();
        let facts = self.condition_facts.clone();
        for (condition, value) in facts.scan_stored_for_upkeep() {
            self.adjust_null_pointer_offset(condition, *value);
        }
    }

    pub(super) fn separated_anchor_key(
        left: AddressOffset,
        right: AddressOffset,
    ) -> (AddressOffset, AddressOffset) {
        if left <= right {
            (left, right)
        } else {
            (right, left)
        }
    }

    pub(super) fn separated_pointer_key(left: Address, right: Address) -> (Address, Address) {
        if left <= right {
            (left, right)
        } else {
            (right, left)
        }
    }

    /// Index one stated separation by its nonempty anchors. Common-block
    /// anchors also distinguish offsets; different blocks distinguish only
    /// complete pointers. Updates touch just this fact's selected key.
    fn adjust_separated_anchor_offsets(
        &mut self,
        proposition: &Proposition,
        left: &MemoryRange,
        right: &MemoryRange,
    ) {
        let (Some(left_anchor), Some(right_anchor)) =
            (memory_range_anchor(left), memory_range_anchor(right))
        else {
            return;
        };
        if left.base().base != right.base().base {
            let key = Self::separated_pointer_key(
                left.base().with_offset(left_anchor),
                right.base().with_offset(right_anchor),
            );
            let facts = self
                .separated_anchor_pointers
                .get(&key)
                .cloned()
                .unwrap_or_default();
            let facts = facts.with_value(proposition.clone());
            self.separated_anchor_pointers = if facts.is_empty() {
                self.separated_anchor_pointers.without_key(&key)
            } else {
                self.separated_anchor_pointers.with_inserted(key, facts)
            };
            return;
        }
        let key = Self::separated_anchor_key(left_anchor, right_anchor);
        let facts = self
            .separated_anchor_offsets
            .get(&key)
            .cloned()
            .unwrap_or_default();
        let facts = facts.with_value(proposition.clone());
        self.separated_anchor_offsets = if facts.is_empty() {
            self.separated_anchor_offsets.without_key(&key)
        } else {
            self.separated_anchor_offsets.with_inserted(key, facts)
        };
    }

    /// Rebuilds the anchor separation index from the stated memory
    /// separations it mirrors.
    #[cfg(test)]
    pub(super) fn rebuild_separated_anchor_offsets(&mut self) {
        self.separated_anchor_offsets = crate::persistent::PersistentMap::default();
        self.separated_anchor_pointers = crate::persistent::PersistentMap::default();
        let stated = self
            .prop_facts
            .iter()
            .filter_map(|proposition| {
                Self::proposition_memory_separation(proposition)
                    .map(|(left, right)| (proposition.clone(), left, right))
            })
            .collect::<Vec<_>>();
        for (proposition, left, right) in stated {
            self.adjust_separated_anchor_offsets(&proposition, &left, &right);
        }
    }

    pub(super) fn rebuild_signed_order_bounds(&mut self) {
        self.checked_order_bounds = Default::default();
        self.order_facts_by_lower = OrderFactsByLower::default();
        self.signed_order_bounds = Default::default();
        self.int64_signed_order_bounds = Default::default();
        self.uint32_order_bounds = Default::default();
        self.uint64_order_bounds = Default::default();
        self.wide_order_edges = Default::default();
        let facts = self.condition_facts.clone();
        for (condition, value) in facts.scan_stored_for_upkeep() {
            if condition.producer_view().is_integer_comparison() {
                self.index_integer_order_bound(
                    condition,
                    *value,
                    &Proposition::condition_is(condition.clone(), *value),
                );
            } else if condition.producer_view().comparison().is_some() {
                self.adjust_signed_order_bound(condition, *value);
            }
        }
    }

    pub(super) fn rebuild_memory_load_condition_facts(&mut self) {
        self.memory_load_condition_facts = crate::persistent::PersistentMap::default();
        let conditions = self.condition_facts.clone();
        for (condition, _) in conditions.scan_stored_for_upkeep() {
            self.adjust_memory_load_condition_index(condition);
        }
        self.equality_graph.admitted.scalar_evidence_inputs = Default::default();
        self.equality_graph.admitted.scalar_dependencies = Default::default();
        self.equality_graph.admitted.scalar_evidence_keys = Default::default();
        self.equality_graph.admitted.bitvector64_equality_facts =
            crate::persistent::PersistentMap::default();
        self.equality_graph.admitted.wide_address_citations =
            crate::persistent::PersistentMap::default();
        self.equality_graph.admitted.wide_load_sources = Default::default();
        self.equality_graph.admitted.wide_constant_sources = Default::default();
        self.equality_graph.admitted.numeric_address_connectivity = Default::default();
        self.equality_graph
            .admitted
            .wide_pointer_alias_endpoints_by_object = crate::persistent::PersistentMap::default();
        self.equality_graph.admitted.exact_constant_equalities =
            crate::persistent::PersistentMap::default();
        for (stored, value) in conditions.scan_stored_for_upkeep() {
            let source = Proposition::condition_is(stored.clone(), *value);
            self.adjust_scalar_evidence_input(stored, *value, Some(&source));
            self.adjust_exact_constant_equality(stored, *value);
            self.adjust_bitvector64_equality(stored, *value, &source);
        }
    }

    /// Rebuilds the condition-match indexes from `condition_facts`, for a
    /// context whose condition facts were replaced wholesale.
    ///
    /// The exact pointer-alias indexes are derived from the same facts and
    /// are rebuilt with them: a restricted context must not answer an alias
    /// query from an equality it no longer holds.
    fn rebuild_condition_match_indexes(&mut self) {
        self.equality_graph.admitted.scalar_evidence_inputs = Default::default();
        self.equality_graph.admitted.scalar_dependencies = Default::default();
        self.equality_graph.admitted.scalar_evidence_keys = Default::default();
        let prior_typed_reads = self
            .equality_graph
            .admitted
            .typed_pointer_read_definitions
            .clone();
        self.checked_scalar_facts = Default::default();
        self.observation_comparisons = Default::default();
        self.condition_facts_by_sides = Default::default();
        self.bool_equation_partners = crate::persistent::PersistentMap::default();
        self.address_offset_equalities_by_shape = crate::persistent::PersistentMap::default();
        self.shared_condition_variables = Default::default();
        self.condition_facts_by_variable = crate::persistent::PersistentMap::default();
        self.state_condition_variable_base = crate::persistent::PersistentMap::default();
        self.state_condition_variable_changes = crate::persistent::PersistentMap::default();
        self.state_condition_variables = std::sync::Arc::new(std::sync::OnceLock::new());
        self.order_condition_facts = Default::default();
        self.difference_graph.reset();
        self.contradictions.reset();
        self.equality_graph.admitted.pointer_alignment_facts =
            crate::persistent::PersistentMap::default();
        self.equality_graph.admitted.address_base_aliases =
            crate::persistent::PersistentMap::default();
        self.equality_graph.admitted.local_pointer_aliases = Default::default();
        self.equality_graph
            .admitted
            .pointer_alias_endpoints_by_object = crate::persistent::PersistentMap::default();
        self.equality_graph
            .admitted
            .numeric_address_connectivity
            .clear_pointer_alias_marks();
        self.equality_graph.clear_condition_pointer_facts();
        self.equality_graph.reset_closure();
        self.equality_graph.admitted.algebraic_graph_equalities = Default::default();
        self.equality_graph.admitted.typed_pointer_read_definitions =
            crate::persistent::PersistentMap::default();
        self.equality_graph.admitted.pointer_offset_aliases =
            crate::persistent::PersistentMap::default();
        self.equality_graph.admitted.pointer_offset_aliases_by_root =
            crate::persistent::PersistentMap::default();
        self.equality_graph.admitted.pointer_address_sources = Default::default();
        self.equality_graph.admitted.provenance_graph = Default::default();
        self.equality_graph.admitted.bounds_graph = Default::default();
        self.equality_graph.admitted.nonnull_allocations = Default::default();
        self.equality_graph.admitted.pointer_value_classes = Default::default();
        self.equality_graph.admitted.pointer_equalities = Default::default();
        let conditions = self.condition_facts.clone();
        for (stored, value) in conditions.scan_stored_for_upkeep() {
            let view = stored.producer_view();
            if view.is_bool_value_form() || view.constant().is_some() {
                crate::instrumentation::record_deterministic_work(1);
                self.index_retained_boolean(stored, view.written_call(), *value);
                continue;
            }
            let source = Proposition::condition_is(stored.clone(), *value);
            if let Some((operator, operands)) =
                super::machine_integer::comparison::written_integer_comparison(view)
            {
                self.index_integer_comparison(
                    stored,
                    *value,
                    &source,
                    operator,
                    operands.each_ref(),
                    false,
                );
                continue;
            }
            if let Some((format, operation, operands)) = view.overflow() {
                let key = overflow_condition_match_key(format, operation, operands);
                self.index_overflow_condition(stored, *value, key, false);
                continue;
            }
            let condition = if view.comparison().is_some()
                || stored.is_pointer_equality()
                || view.float_predicate().is_some()
                || view.algebraic_equality().is_some()
            {
                view
            } else {
                stored.operand_view()
            };
            self.adjust_pointer_class_fact(&source);
            if condition.pointer_values().is_some() {
                self.adjust_pointer_equality(&source);
            }
            self.adjust_scalar_evidence_input(stored, *value, Some(&source));
            self.adjust_condition_variable_index(stored, *value, false);
            self.adjust_condition_side_indexes(condition, *value, &source);
            self.index_pointer_alignment(stored, *value);
            self.adjust_address_base_alias(stored, *value);
            self.adjust_pointer_offset_alias(stored, *value);
            self.adjust_int32_graph_equality(stored, *value);
            self.adjust_uint64_graph_equality(stored.producer_view(), *value);
            self.adjust_algebraic_graph_equality(&source);
            self.equality_graph.add_condition(stored, *value);
        }
        // Restore typing support by the selected equations' load variables,
        // rather than walking every pointer read in the ambient context.
        for (condition, value) in conditions.scan_stored_for_upkeep() {
            if !*value {
                continue;
            }
            if !matches!(
                condition.producer_view().comparison(),
                Some((
                    MachineIntegerType::Int32 | MachineIntegerType::UInt32,
                    CompareRelation::Equal,
                    _,
                ))
            ) {
                continue;
            }
            let Some((
                _,
                [
                    OldMachineTerm::RetainedVariable(variable),
                    OldMachineTerm::MemoryLoad(..),
                ],
            )) = condition.written_machine_predicate_operands()
            else {
                continue;
            };
            let Some(kind) = crate::kernel::registered_load_kind_for_variable(variable.variable())
            else {
                continue;
            };
            if let Some(definitions) = prior_typed_reads.get(variable.variable()) {
                let name = OldMachineTerm::var(*variable.variable());
                for ((_, address), (pointer_value, point)) in definitions.iter() {
                    crate::instrumentation::record_deterministic_work(1);
                    let read = crate::kernel::KernelMemoryRead::at(point.clone(), address)
                        .written_scalar(kind);
                    if self
                        .condition_facts
                        .written_comparison_fact(
                            MachineIntegerType::Int32,
                            CompareRelation::Equal,
                            &name,
                            &read,
                        )
                        .is_some_and(|(_, value)| value)
                    {
                        // The filed definition keeps the point it was read
                        // at.
                        self.file_typed_pointer_read(
                            *variable.variable(),
                            point,
                            address,
                            pointer_value,
                        );
                    }
                }
            }
        }
        // The scalar and condition model fragments above already describe
        // the selected context. Add its proposition model edges directly;
        // do not reconstruct those fragments a second time.
        let propositions = self.prop_facts.clone();
        for proposition in propositions.scan_for_upkeep() {
            self.adjust_algebraic_graph_equality(proposition);
            self.adjust_pointer_class_fact(proposition);
            self.adjust_pointer_equality(proposition);
            self.adjust_same_allocation_fact(proposition);
        }
    }

    /// File the admitted source under its variables, operands, and proof indexes.
    fn adjust_condition_match_indexes(
        &mut self,
        condition: BooleanOperandView<'_>,
        value: bool,
        proposition: &Proposition,
    ) {
        if condition.pointer_values().is_some() {
            self.adjust_pointer_equality(proposition);
        }
        let Proposition::ConditionIs(stored, _) = proposition else {
            unreachable!("condition fact source");
        };
        self.adjust_condition_variable_index(stored, value, true);
        self.adjust_condition_side_indexes(condition, value, proposition);
        self.adjust_comparison_view(proposition);
        self.adjust_atomic_connection_fact(proposition);
    }

    fn adjust_condition_variable_index(
        &mut self,
        stored: &StoredConditionTerm,
        value: bool,
        entry_charged: bool,
    ) {
        let _index_timing =
            crate::instrumentation::OperationTiming::new("", "", "condition variable indexing");
        // assume_condition charges one unit for filing the context entry,
        // including its first adjacency. A restriction rebuild has no such
        // entry charge. Account for additional variables separately so a
        // wide condition remains charged in proportion to its syntax.
        if !entry_charged {
            crate::instrumentation::record_deterministic_work(1);
        }
        let indexed = WrittenConditionKey(stored.clone());
        if self.shared_condition_variables.adjust(&indexed, value) {
            return;
        }
        let mut variables = BTreeSet::new();
        let deferred =
            super::reasoning::variable_collection::collect_stored_condition_index_variables(
                stored,
                &mut variables,
            );
        self.file_condition_variables(indexed, variables, value, deferred);
    }

    fn file_condition_variables(
        &mut self,
        indexed: WrittenConditionKey,
        variables: BTreeSet<Variable>,
        value: bool,
        deferred: bool,
    ) {
        if deferred {
            // Extend the last completed index by a deferred delta. Adding a
            // new state fact must not re-index older state facts.
            if let Some(index) = self.state_condition_variables.get() {
                self.state_condition_variable_base = index.clone();
                self.state_condition_variable_changes = crate::persistent::PersistentMap::default();
            }
            self.state_condition_variable_changes = self
                .state_condition_variable_changes
                .with_inserted(indexed, value);
            self.state_condition_variables = std::sync::Arc::new(std::sync::OnceLock::new());
        } else {
            crate::instrumentation::record_deterministic_work(variables.len().saturating_sub(1));
            for variable in variables {
                let facts = self
                    .condition_facts_by_variable
                    .get(&variable)
                    .cloned()
                    .unwrap_or_default();
                let facts = facts.with_inserted(indexed.clone(), value);
                self.condition_facts_by_variable = self
                    .condition_facts_by_variable
                    .with_inserted(variable, facts);
            }
        }
    }

    fn adjust_condition_side_indexes(
        &mut self,
        condition: BooleanOperandView<'_>,
        value: bool,
        source: &Proposition,
    ) {
        let Proposition::ConditionIs(stored, _) = source else {
            unreachable!("condition index source is a condition fact");
        };
        self.observation_comparisons
            .adjust_native_equality(stored, value, source);
        self.index_condition_observations(stored, value);
        if value && let Some(offsets) = stored.operand_view().pointer_offsets() {
            let offsets = offsets.map(|offset| {
                AddressOffset::try_from_shared(offset).expect("condition fact has written offsets")
            });
            for shape in offsets.each_ref().map(offset_state_shape) {
                let filed = self
                    .address_offset_equalities_by_shape
                    .get(&shape)
                    .cloned()
                    .unwrap_or_default()
                    .with_value(offsets.clone());
                self.address_offset_equalities_by_shape = self
                    .address_offset_equalities_by_shape
                    .with_inserted(shape, filed);
            }
        }
        self.adjust_bool_equation_partners(stored, value);
        if retained_order_bounds::order_view(condition, value)
            .is_some_and(|view| view.format == MachineIntegerType::Int32)
        {
            self.order_condition_facts = self
                .order_condition_facts
                .with_inserted(stored.clone(), value);
        }
        self.index_condition_side_key(stored, value, condition_match_key_for_view(condition));
    }

    fn index_condition_observations(&mut self, stored: &StoredConditionTerm, value: bool) {
        self.difference_graph.assume(stored, value);
        self.checked_scalar_facts.adjust(stored, value);
        self.observation_comparisons.adjust(stored, value);
        self.contradictions.adjust(stored, value);
    }

    fn index_condition_side_key(
        &mut self,
        stored: &StoredConditionTerm,
        value: bool,
        key: Option<crate::kernel::primitives::ConditionMatchKey>,
    ) {
        let Some(key) = key else {
            return;
        };
        let facts = self
            .condition_facts_by_sides
            .get(&key)
            .cloned()
            .unwrap_or_default()
            .with_inserted(WrittenConditionKey(stored.clone()), value);
        self.condition_facts_by_sides = self.condition_facts_by_sides.with_inserted(key, facts);
    }

    fn adjust_bool_equation_partners(&mut self, stored: &StoredConditionTerm, value: bool) {
        if let Some([left, right]) = BoolEquationOperand::pair(stored) {
            for (operand, partner) in [(left.clone(), right.clone()), (right, left)] {
                let partners = self
                    .bool_equation_partners
                    .get(&operand)
                    .cloned()
                    .unwrap_or_default()
                    .with_inserted(partner, value);
                self.bool_equation_partners =
                    self.bool_equation_partners.with_inserted(operand, partners);
            }
        }
    }

    /// Files one true equality under each side it pins to a
    /// constant. The two sides are filed exactly as `exact_signed_constant`
    /// used to read them from a scan: the left side names the right side's
    /// constant, and the right side, unless it is the left side itself,
    /// names the left side's.
    /// [`Self::adjust_exact_constant_equality_spelled`] for the fact, and for a native 8- or
    /// 16-bit comparison also for the `int32` comparison of its widenings,
    /// the same fact (rule K8), which the index reads.
    fn adjust_exact_constant_equality(&mut self, condition: &StoredConditionTerm, value: bool) {
        self.adjust_exact_constant_equality_spelled(condition, value);
        if let Some(widened) = crate::kernel::machine_integer::comparison::narrow_fact_widening(
            condition.producer_view(),
        ) {
            self.adjust_exact_constant_equality_spelled(&widened, value);
        }
    }

    fn adjust_exact_constant_equality_spelled(
        &mut self,
        condition: &StoredConditionTerm,
        value: bool,
    ) {
        use crate::kernel::machine_integer::{
            Relation,
            comparison::{comparison_field_view, structural_native_comparison_view},
        };
        // This index names the written operand, including its exact casts.
        // Value-reading simplifications belong to checking, not source keys.
        let field = condition.producer_view();
        let view = if field.is_integer_comparison() {
            structural_native_comparison_view(field, value)
        } else {
            comparison_field_view(field, value)
        };
        let Some(view) = view.filter(|view| {
            view.relation == Relation::Equal
                && matches!(
                    view.format,
                    MachineIntegerType::Int32
                        | MachineIntegerType::UInt32
                        | MachineIntegerType::Int64
                        | MachineIntegerType::UInt64
                )
                // Native uint64 equality is spelled by the int64 bitwise
                // equality constructor. Keep the old native admission set.
                && !(view.format == MachineIntegerType::UInt64
                    && field.comparison().is_some())
        }) else {
            return;
        };
        let [left, right] = view
            .operands
            .each_ref()
            .map(|operand| operand.operand_view());
        let mut previous = None;
        for (term, constant) in [
            (left, exact_equality_constant(right)),
            (right, exact_equality_constant(left)),
        ] {
            let Some(constant) = constant else {
                continue;
            };
            let key = checked_scalar_facts::ScalarOperandKey::new(term);
            if previous.as_ref() == Some(&key) {
                continue;
            }
            previous = Some(key.clone());
            let facts = self
                .equality_graph
                .admitted
                .exact_constant_equalities
                .get(&key)
                .cloned()
                .unwrap_or_default();
            let facts = facts.with_inserted(condition.clone(), constant);
            self.equality_graph.admitted.exact_constant_equalities = if facts.is_empty() {
                self.equality_graph
                    .admitted
                    .exact_constant_equalities
                    .without_key(&key)
            } else {
                self.equality_graph
                    .admitted
                    .exact_constant_equalities
                    .with_inserted(key, facts)
            };
        }
    }

    fn adjust_bitvector64_equality(
        &mut self,
        stored: &StoredConditionTerm,
        value: bool,
        source: &Proposition,
    ) {
        let comparison = stored
            .operand_view()
            .comparison()
            .or_else(|| stored.producer_view().comparison());
        let (true, Some((MachineIntegerType::Int64, CompareRelation::Equal, operands))) =
            (value, comparison)
        else {
            self.equality_graph
                .admitted
                .wide_constant_sources
                .adjust(stored, value, source);
            return;
        };
        let [left, right] = operands;
        let mentions_address = operands.map(mentions_pointer_address);
        // A word whose recorded equal names a pointer address is filed by
        // class, so the integer-to-pointer cast finds the fact from an equal
        // word (`pointer_tags::form_of`). Other equalities file nothing.
        for (endpoint, other_mentions) in
            [(left, mentions_address[1]), (right, mentions_address[0])]
        {
            if other_mentions {
                self.equality_graph.record_wide_equation_endpoint(endpoint);
            }
        }

        self.equality_graph
            .admitted
            .file_wide_citations(operands, source, mentions_address);
    }

    /// Exact full-width equality neighbours of this term, with their checked
    /// premise. This indexed query never searches unrelated state facts.
    pub(in crate::kernel) fn exact_uint64_equalities(
        &self,
        term: MachineOperandView<'_>,
    ) -> impl Iterator<Item = (MachineOperandView<'_>, &Proposition)> {
        self.equality_graph.exact_uint64_equalities(term)
    }

    /// A full-width observer result can name the same unchanged cell at a
    /// later state. Inspect only equality neighbors of the queried values;
    /// never search unrelated conditions for a matching load.
    #[cfg(test)]
    pub(in crate::kernel) fn uint64_values_equal_for_range_resolution(
        &self,
        left: &OldMachineTerm,
        right: &OldMachineTerm,
    ) -> bool {
        self.uint64_values_equal_for_range_resolution_views(
            MachineOperandView::Old(left),
            MachineOperandView::Old(right),
        )
    }

    pub(in crate::kernel) fn uint64_values_equal_for_range_resolution_views(
        &self,
        left: MachineOperandView<'_>,
        right: MachineOperandView<'_>,
    ) -> bool {
        let same_load = |a: MachineOperandView<'_>, b: MachineOperandView<'_>| {
            let (Some((am, ap, ak)), Some((bm, bp, bk))) =
                (load_state_and_pointer(a), load_state_and_pointer(b))
            else {
                return false;
            };
            ak == LoadKind::Bits64
                && bk == ak
                && ap == bp
                && memories_match_for_pointer_load(&am, &bm, &ap)
        };
        let equal = |a: MachineOperandView<'_>, b: MachineOperandView<'_>| {
            a.retain(MachineIntegerType::UInt64) == b.retain(MachineIntegerType::UInt64)
        };
        equal(left, right)
            || self.decide_boolean_operand(
                wide_index_comparison(CompareRelation::Equal, left, right).producer_view(),
            ) == Some(true)
            || same_load(left, right)
            || self.exact_uint64_equalities(left).any(|(other, _)| {
                crate::instrumentation::record_deterministic_work(1);
                equal(other, right) || same_load(other, right)
            })
            || self.exact_uint64_equalities(right).any(|(other, _)| {
                crate::instrumentation::record_deterministic_work(1);
                equal(other, left) || same_load(other, left)
            })
    }

    /// The terms recorded as 64-bit equal to `term` by one exact fact, each
    /// with the stored fact so a certificate can cite it exactly. Loads may
    /// also match the same pointer in a state whose differing cells are
    /// structurally irrelevant to that pointer; this is an assumption-free
    /// state check, not contextual frame reconstruction.
    pub(in crate::kernel) fn recorded_uint64_equals<'a>(
        &self,
        term: impl Into<MachineOperandView<'a>>,
    ) -> Vec<(MachineOperandView<'_>, &Proposition)> {
        self.equality_graph.recorded_uint64_equals(term.into())
    }

    /// [`Self::recorded_uint64_equals`] restricted to the equals that mention
    /// a pointer address, read from their own index: the only equals whose
    /// structure can name a tagged address (`pointer_tags::form_of`).
    pub(in crate::kernel) fn recorded_uint64_address_equals<'a>(
        &self,
        term: impl Into<MachineOperandView<'a>>,
    ) -> Vec<(MachineOperandView<'_>, &Proposition)> {
        self.equality_graph
            .recorded_uint64_address_equals(term.into())
    }

    /// File the original evidence and, for a narrow comparison, its widened
    /// spelling (rule K8). Each spelling retains its own premise.
    fn adjust_scalar_evidence_input(
        &mut self,
        condition: &StoredConditionTerm,
        value: bool,
        source: Option<&Proposition>,
    ) {
        self.equality_graph
            .adjust_scalar_evidence_input(condition, value, source);
        if let Some(widened) = crate::kernel::machine_integer::comparison::narrow_fact_widening(
            condition.producer_view(),
        ) {
            self.equality_graph
                .adjust_scalar_evidence_input(&widened, value, None);
        }
    }

    /// The members of `term`'s recorded-equality class other than `term`:
    /// one walk over the indexed equality graph, bounded by the class.
    #[cfg(test)]
    pub(in crate::kernel) fn recorded_equality_class(
        &self,
        term: &OldMachineTerm,
    ) -> BTreeSet<OldMachineTerm> {
        self.equality_graph
            .scalar_evidence_class(term)
            .into_iter()
            .collect()
    }

    pub(in crate::kernel) fn recorded_equality_class_view(
        &self,
        term: MachineOperandView<'_>,
    ) -> Vec<SharedMachineIntegerTerm> {
        self.equality_graph.scalar_evidence_class_view(term)
    }

    /// Files `condition` under each memory load it mentions.
    /// The cost is one walk of the condition and one update per load key.
    fn adjust_memory_load_condition_index(&mut self, condition: &StoredConditionTerm) {
        let mut keys = BTreeSet::new();
        collect_stored_condition_memory_load_keys(condition, &mut keys);
        for key in keys {
            let bucket = self
                .memory_load_condition_facts
                .get(&key)
                .cloned()
                .unwrap_or_default();
            let bucket = bucket.with_value(WrittenConditionKey(condition.clone()));
            self.memory_load_condition_facts = if bucket.is_empty() {
                self.memory_load_condition_facts.without_key(&key)
            } else {
                self.memory_load_condition_facts.with_inserted(key, bucket)
            };
        }
    }

    pub(crate) fn exact_memory_load_condition_candidates(
        &self,
        pointer: &Address,
    ) -> impl Iterator<Item = (&StoredConditionTerm, bool)> {
        let exact_key = (
            pointer.base.clone(),
            memory_blind_pointer_fingerprint(pointer),
        );
        self.memory_load_condition_facts
            .get(&exact_key)
            .into_iter()
            .flat_map(|conditions| conditions.iter())
            .filter_map(|condition| {
                self.condition_facts
                    .stored_value(&condition.0)
                    .map(|value| (&condition.0, value))
            })
    }

    fn adjust_stated_proposition_index(&mut self, proposition: &Proposition) {
        let index = match &self.stated_proposition_index {
            StatedPropositionIndex::Built(index) => index,
            // A fact the key builder declines by shape never enters the
            // index, so it needs no node (and no copy of a deep chain).
            StatedPropositionIndex::Deferred(_)
                if crate::kernel::proof::proposition_identity_key_declines_shape(proposition) =>
            {
                return;
            }
            StatedPropositionIndex::Deferred(node) => {
                self.stated_proposition_index = StatedPropositionIndex::Deferred(
                    std::sync::Arc::new(DeferredStatedIndexNode {
                        parent: std::sync::Mutex::new(Some(node.clone())),
                        adjustment: Some(crate::kernel::clone_proposition_iteratively(proposition)),
                        built: std::sync::OnceLock::new(),
                    }),
                );
                return;
            }
        };
        let Some(key) = crate::kernel::proof::proposition_identity_key(proposition) else {
            // A checked key walk may stop at an exhausted tactic budget after
            // the source fact map has already changed. Drop the whole derived
            // index in that case: a missing index only loses an optimization,
            // while retaining an old entry could make a removed fact appear
            // available. The next insertion/rebuild repopulates it.
            if crate::instrumentation::deadline_exceeded_with_work(0) {
                self.stated_proposition_index = StatedPropositionIndex::default();
            }
            return;
        };
        let index = adjust_stated_index(index, key, proposition);
        self.stated_proposition_index = StatedPropositionIndex::Built(index);
    }

    fn rebuild_stated_proposition_index(&mut self) {
        let mut index = StatedIndexMap::default();
        let mut add = |proposition: &Proposition| {
            let Some(key) = crate::kernel::proof::proposition_identity_key(proposition) else {
                return;
            };
            index = adjust_stated_index(&index, key, proposition);
        };
        for (condition, value) in self.condition_facts.scan_stored_for_upkeep() {
            add(&Proposition::condition_is(condition.clone(), *value));
        }
        for proposition in self.prop_facts.scan_for_upkeep() {
            add(proposition);
        }
        self.stated_proposition_index = StatedPropositionIndex::Built(index);
    }

    /// Builds a deferred stated-proposition index now, as the first query
    /// would. Tests that measure the query itself call it so the one-time
    /// keying of the facts assumed since the last query is not counted
    /// against the lookup.
    #[cfg(test)]
    pub(crate) fn build_stated_proposition_index(&self) {
        let _ = self.stated_proposition_index();
    }

    /// The stated facts alpha-equal to `goal` can only be those filed under
    /// its identity key: the facts of that bucket. None when the key builder
    /// declines `goal` or the index could not be completed in budget.
    pub(in crate::kernel) fn stated_identity_bucket(
        &self,
        goal: &Proposition,
    ) -> impl Iterator<Item = &Proposition> {
        crate::kernel::proof::proposition_identity_key(goal)
            .and_then(|key| self.stated_proposition_index()?.get(&key))
            .into_iter()
            .flat_map(|bucket| bucket.iter())
            .inspect(|_| crate::instrumentation::record_deterministic_work(1))
    }

    /// The stated-proposition index, or `None` when a deferred index could
    /// not be completed within the active budget.
    fn stated_proposition_index(&self) -> Option<&StatedIndexMap> {
        match &self.stated_proposition_index {
            StatedPropositionIndex::Built(index) => Some(index),
            StatedPropositionIndex::Deferred(node) => node.force(),
        }
    }

    /// Drops every proposition fact and its indexes, for a restriction about
    /// to replace the condition indexes and refile the selected facts.
    pub(super) fn clear_proposition_facts(&mut self) {
        self.prop_facts = Default::default();
        self.exact_propagation = Default::default();
        self.comparison_views = Default::default();
        self.equality_graph.clear_proposition_pointer_facts();
        self.execution_fact_projection = self
            .execution_fact_projection
            .iter()
            .filter(|(key, _)| matches!(key, ContextFactKey::Condition(_)))
            .map(|(key, fact)| (key.clone(), fact.clone()))
            .collect();
        self.rebuild_atomic_connection_facts();
        self.rebuild_stated_proposition_index();
        self.disjunction_facts = crate::kernel::fact_collections::ScanSet::default();
        self.equality_graph
            .admitted
            .algebraic_constructor_field_equalities = crate::persistent::PersistentMap::default();
        self.algebraic_constructor_conflicts = crate::persistent::PersistentMap::default();
        self.algebraic_variable_constructors = crate::persistent::PersistentMap::default();
        self.algebraic_variable_variant_evidence = crate::persistent::PersistentMap::default();
        self.resource_compositions = Default::default();
        self.store_owners = None;
        self.composition_members = Default::default();
        self.composition_object_resources = Default::default();
        self.memory_read_defined_facts = crate::persistent::PersistentMap::default();
        self.memory_loadable_facts = crate::persistent::PersistentMap::default();
        self.memory_loadable_object_facts = crate::persistent::PersistentMap::default();
        self.memory_loadable_shape_facts = crate::persistent::PersistentMap::default();
        self.explicit_memory_boundaries = Default::default();
        self.memory_separation_facts = crate::persistent::PersistentMap::default();
        self.resource_contains_facts = crate::persistent::PersistentMap::default();
        self.nonmemory_separation_facts = std::sync::Arc::new(Vec::new());
        self.nonmemory_separations_by_side = crate::persistent::PersistentMap::default();
        self.resource_containers = crate::persistent::PersistentMap::default();
        self.memory_containers = crate::persistent::PersistentMap::default();
        self.separation_facts = crate::kernel::fact_collections::ScanSet::default();
        self.separation_facts_by_block = crate::persistent::PersistentMap::default();
        self.wide_separation_facts_by_block = crate::persistent::PersistentMap::default();
        self.separated_address_classes = Default::default();
        self.separated_anchor_offsets = crate::persistent::PersistentMap::default();
        self.separated_anchor_pointers = crate::persistent::PersistentMap::default();
        self.recompute_content_fingerprint();
    }

    fn adjust_pointer_class_fact(&mut self, proposition: &Proposition) {
        match proposition {
            Proposition::Equal(..)
            | Proposition::Predicate { .. }
            | Proposition::ResourceSeparate { .. } => {}
            Proposition::ConditionIs(condition, true) => {
                let eligible = matches!(
                    condition.operand_view().root().node(),
                    KernelTermNode::AlgebraicEqual { .. } | KernelTermNode::PointerEqual(_)
                );
                if !eligible {
                    return;
                }
            }
            _ => return,
        }
        let key = ContextFactKey::for_proposition(proposition);
        if let Some(source) = self.execution_fact_projection.get(&key) {
            self.equality_graph.adjust_pointer_fact(source, true);
        }
    }

    pub(crate) fn function_contract_facts_for(
        &self,
        pointer: &Address,
    ) -> impl Iterator<Item = (String, Proposition)> {
        self.equality_graph.pointer_function_contracts(pointer)
    }

    fn proposition_memory_separation(
        proposition: &Proposition,
    ) -> Option<(MemoryRange, MemoryRange)> {
        proposition
            .memory_separation()
            .map(|(left, right)| (left.clone(), right.clone()))
    }

    fn adjust_memory_loadable_fact(&mut self, proposition: &Proposition) {
        if let Proposition::MemoryReadDefined {
            memory,
            point,
            pointer,
            value_type,
            ..
        } = proposition
        {
            let key = (
                crate::kernel::api::canonicalize_pointer_loads(pointer),
                *value_type,
            );
            let facts = self
                .memory_read_defined_facts
                .get(&key)
                .cloned()
                .unwrap_or_default();
            // The evaluator asks about validity of a memory view. The exact
            // fact store separately retains the observation's point.
            let validity = Proposition::MemoryReadDefined {
                at: None,
                memory: memory.clone(),
                point: point.clone(),
                pointer: pointer.clone(),
                value_type: *value_type,
            };
            let sources = facts
                .get(&validity)
                .cloned()
                .unwrap_or_default()
                .with_value(proposition.clone());
            self.memory_read_defined_facts = self
                .memory_read_defined_facts
                .with_inserted(key, facts.with_inserted(validity, sources));
            return;
        }
        let Proposition::MemoryLoadable { base, .. } = proposition else {
            return;
        };
        let object = base.object_identity();
        let object_facts = self
            .memory_loadable_object_facts
            .get(&object)
            .cloned()
            .unwrap_or_default();
        let object_facts = object_facts.with_value(proposition.clone());
        self.memory_loadable_object_facts = if object_facts.is_empty() {
            self.memory_loadable_object_facts.without_key(&object)
        } else {
            self.memory_loadable_object_facts
                .with_inserted(object, object_facts)
        };

        // Persistent, so a context forked from this one shares every block's
        // facts and an insertion copies only the path to its own block.
        let block_facts = self
            .memory_loadable_facts
            .get(&base.base)
            .cloned()
            .unwrap_or_default();
        let block_facts = block_facts.with_value(proposition.clone());
        self.memory_loadable_facts = if block_facts.is_empty() {
            self.memory_loadable_facts.without_key(&base.base)
        } else {
            self.memory_loadable_facts
                .with_inserted(base.base.clone(), block_facts)
        };

        let fingerprint = memory_blind_pointer_fingerprint(base);
        let block_shapes = self
            .memory_loadable_shape_facts
            .get(&base.base)
            .cloned()
            .unwrap_or_default();
        let shape_facts = block_shapes.get(&fingerprint).cloned().unwrap_or_default();
        let shape_facts = shape_facts.with_value(proposition.clone());
        let block_shapes = if shape_facts.is_empty() {
            block_shapes.without_key(&fingerprint)
        } else {
            block_shapes.with_inserted(fingerprint, shape_facts)
        };
        self.memory_loadable_shape_facts = if block_shapes.is_empty() {
            self.memory_loadable_shape_facts.without_key(&base.base)
        } else {
            self.memory_loadable_shape_facts
                .with_inserted(base.base.clone(), block_shapes)
        };
    }

    fn adjust_algebraic_constructor_field_equalities(&mut self, proposition: &Proposition) {
        let Some(fields) = algebraic_constructor_field_equalities(proposition) else {
            return;
        };
        for (field_index, field) in fields.into_iter().enumerate() {
            let source = (proposition.clone(), field_index);
            let mut sources = self
                .equality_graph
                .admitted
                .algebraic_constructor_field_equalities
                .get(&field)
                .cloned()
                .unwrap_or_default();
            sources = sources.with_inserted(source, ());

            self.equality_graph
                .admitted
                .algebraic_constructor_field_equalities = if sources.is_empty() {
                self.equality_graph
                    .admitted
                    .algebraic_constructor_field_equalities
                    .without_key(&field)
            } else {
                self.equality_graph
                    .admitted
                    .algebraic_constructor_field_equalities
                    .with_inserted(field, sources)
            };
        }
    }

    fn adjust_algebraic_constructor_conflict(&mut self, proposition: &Proposition) {
        if !is_algebraic_constructor_conflict(proposition) {
            return;
        }
        self.algebraic_constructor_conflicts = self
            .algebraic_constructor_conflicts
            .with_inserted(proposition.clone(), ());
    }

    fn adjust_algebraic_variable_constructor(&mut self, proposition: &Proposition) {
        let Proposition::Equal(Term::Algebraic(left), Term::Algebraic(right)) = proposition else {
            return;
        };
        let (variable, constructor) = match (&left.old_form().node, &right.old_form().node) {
            (AlgebraicTermNode::Variable(variable), AlgebraicTermNode::Constructor { .. }) => {
                (*variable, right)
            }
            (AlgebraicTermNode::Constructor { .. }, AlgebraicTermNode::Variable(variable)) => {
                (*variable, left)
            }
            _ => return,
        };
        if left.old_form().algebraic_type != right.old_form().algebraic_type
            || !left.old_form().is_well_formed()
            || !right.old_form().is_well_formed()
        {
            return;
        }
        let entries = self
            .algebraic_variable_constructors
            .get(&variable)
            .cloned()
            .unwrap_or_default();
        let entries = entries.with_inserted(proposition.clone(), constructor.old_form().clone());
        self.algebraic_variable_constructors = if entries.is_empty() {
            self.algebraic_variable_constructors.without_key(&variable)
        } else {
            self.algebraic_variable_constructors
                .with_inserted(variable, entries)
        };
    }

    /// The variant a premise rules out or witnesses for one symbolic
    /// algebraic value, with the scrutinee it speaks about.
    ///
    /// Only the two shapes arm selection can act on are recognized: a
    /// disequality against a field-free constructor, which rules that variant
    /// out, and an existential equality against a constructor, which witnesses
    /// it. Anything else indexes nothing.
    fn proposition_variant_evidence(
        proposition: &Proposition,
    ) -> Option<(Variable, AlgebraicVariantEvidence)> {
        fn scrutinee_and_constructor(
            proposition: &Proposition,
            bound: &BTreeSet<Variable>,
        ) -> Option<(Variable, String, usize)> {
            let Proposition::Equal(Term::Algebraic(left), Term::Algebraic(right)) = proposition
            else {
                return None;
            };
            if left.old_form().algebraic_type != right.old_form().algebraic_type
                || !left.old_form().is_well_formed()
                || !right.old_form().is_well_formed()
            {
                return None;
            }
            let (variable, constructor) = match (&left.old_form().node, &right.old_form().node) {
                (AlgebraicTermNode::Variable(variable), AlgebraicTermNode::Constructor { .. }) => {
                    (*variable, right)
                }
                (AlgebraicTermNode::Constructor { .. }, AlgebraicTermNode::Variable(variable)) => {
                    (*variable, left)
                }
                _ => return None,
            };
            if bound.contains(&variable) {
                return None;
            }
            let AlgebraicTermNode::Constructor { variant, fields } = &constructor.old_form().node
            else {
                return None;
            };
            Some((variable, variant.clone(), fields.len()))
        }

        match proposition {
            Proposition::Not(body) => {
                let (variable, variant, arity) = scrutinee_and_constructor(body, &BTreeSet::new())?;
                // `model != Some(3)` leaves `Some` possible; only a field-free
                // constructor names the whole variant.
                (arity == 0).then_some((
                    variable,
                    AlgebraicVariantEvidence {
                        kind: AlgebraicVariantEvidenceKind::Excluded,
                        variant,
                    },
                ))
            }
            Proposition::Exists { .. } => {
                let mut bound = BTreeSet::new();
                let mut body = proposition;
                while let Proposition::Exists {
                    var, body: inner, ..
                } = body
                {
                    bound.insert(**var);
                    body = inner;
                }
                let (variable, variant, _) = scrutinee_and_constructor(body, &bound)?;
                Some((
                    variable,
                    AlgebraicVariantEvidence {
                        kind: AlgebraicVariantEvidenceKind::Witnessed,
                        variant,
                    },
                ))
            }
            _ => None,
        }
    }

    fn adjust_algebraic_variable_variant_evidence(&mut self, proposition: &Proposition) {
        let Some((variable, evidence)) = Self::proposition_variant_evidence(proposition) else {
            return;
        };
        let entries = self
            .algebraic_variable_variant_evidence
            .get(&variable)
            .cloned()
            .unwrap_or_default();
        let entries = entries.with_inserted(proposition.clone(), evidence);
        self.algebraic_variable_variant_evidence = if entries.is_empty() {
            self.algebraic_variable_variant_evidence
                .without_key(&variable)
        } else {
            self.algebraic_variable_variant_evidence
                .with_inserted(variable, entries)
        };
    }

    /// Every premise of this context that rules out or witnesses a variant of
    /// `variable`, with the premise itself so a selection can cite it.
    pub(in crate::kernel) fn algebraic_variant_evidence(
        &self,
        variable: Variable,
    ) -> impl Iterator<Item = (&Proposition, &AlgebraicVariantEvidence)> {
        crate::instrumentation::record_deterministic_work(1);
        self.algebraic_variable_variant_evidence
            .get(&variable)
            .into_iter()
            .flat_map(crate::persistent::PersistentMap::iter)
            .inspect(|_| crate::instrumentation::record_deterministic_work(1))
    }

    /// Whether these facts give `value` a constructor.
    pub(crate) fn knows_algebraic_constructor(&self, value: &AlgebraicTerm) -> bool {
        self.known_algebraic_constructor(value).is_some()
    }

    /// The constructor a fact equates algebraic variable `variable` to.
    pub(in crate::kernel) fn variable_algebraic_constructor(
        &self,
        variable: Variable,
    ) -> Option<AlgebraicTerm> {
        let (premise, constructor) = self
            .algebraic_variable_constructors
            .get(&variable)?
            .iter()
            .next()
            .map(|(premise, constructor)| (premise.clone(), constructor.clone()))?;
        record_consulted_premises(self, &premise);
        Some(constructor)
    }

    /// Whether a fact equates some algebraic variable to a constructor.
    pub(crate) fn has_algebraic_constructor_facts(&self) -> bool {
        !self.algebraic_variable_constructors.is_empty()
    }

    pub(crate) fn known_algebraic_constructor(
        &self,
        value: &AlgebraicTerm,
    ) -> Option<AlgebraicTerm> {
        match &value.node {
            AlgebraicTermNode::Constructor { .. } => value.is_well_formed().then(|| value.clone()),
            // A constructor stated for the variable itself comes first. On an
            // infeasible path the variable's class can join two constructors
            // (a matched `Left` arm and a derived `Top`), and the class keeps
            // only the first witness it saw; the stated one is what the proof
            // is reasoning about.
            AlgebraicTermNode::Variable(variable)
                if let Some((premise, constructor)) = self
                    .algebraic_variable_constructors
                    .get(variable)
                    .and_then(|constructors| {
                        constructors
                            .iter()
                            .inspect(|_| crate::instrumentation::record_deterministic_work(1))
                            .find(|(_, constructor)| {
                                constructor.algebraic_type == value.algebraic_type
                            })
                    }) =>
            {
                record_consulted_premises(self, premise);
                Some(constructor.clone())
            }
            _ => {
                let constructor = self.equality_graph.known_algebraic_constructor(value)?;
                record_consulted_premises(
                    self,
                    &Proposition::Equal(
                        Term::Algebraic(value.clone().into()),
                        Term::Algebraic(constructor.clone().into()),
                    ),
                );
                Some(constructor)
            }
        }
    }

    pub(crate) fn algebraic_constructor_field_sources(
        &self,
        field: &Proposition,
    ) -> impl Iterator<Item = &(Proposition, usize)> {
        self.equality_graph
            .algebraic_constructor_field_sources(field)
    }

    /// Test census of the loadable facts whose base is in `block`.
    #[cfg(test)]
    pub(crate) fn memory_loadable_candidates(
        &self,
        block: &AddressBase,
    ) -> impl Iterator<Item = &Proposition> {
        self.memory_loadable_facts
            .get(block)
            .into_iter()
            .flat_map(|facts| facts.iter())
            .inspect(|_| crate::instrumentation::record_deterministic_work(1))
    }

    /// Return at most one fact per structural or indexed address shape.
    /// Ambiguous buckets and other alias spellings require premise search.
    /// A singleton selected source may be checked across block spellings.
    pub(crate) fn memory_loadable_candidates_for_base(
        &self,
        base: &Address,
    ) -> impl Iterator<Item = &Proposition> {
        self.memory_loadable_candidates_for_base_with_aliases(base, true, None)
    }

    pub(crate) fn memory_loadable_exact_candidates_for_base(
        &self,
        base: &Address,
    ) -> impl Iterator<Item = &Proposition> {
        self.memory_loadable_candidates_for_base_with_aliases(base, false, None)
    }

    /// Enumerating an ambiguous address bucket is premise search. The checker
    /// can instead receive one explicitly selected source view.
    pub(crate) fn search_memory_loadable_candidates_for_base(
        &self,
        permission: crate::SearchPermission,
        base: &Address,
    ) -> impl Iterator<Item = &Proposition> {
        self.memory_loadable_candidates_for_base_with_aliases(base, true, Some(permission))
    }

    fn memory_loadable_candidates_for_base_with_aliases(
        &self,
        base: &Address,
        include_other_spellings: bool,
        permission: Option<crate::SearchPermission>,
    ) -> impl Iterator<Item = &Proposition> {
        crate::instrumentation::record_deterministic_work(1);
        let search = permission.is_some();
        let exact = self
            .memory_loadable_shape_facts
            .get(&base.base)
            .and_then(|shapes| shapes.get(&memory_blind_pointer_fingerprint(base)))
            .filter(|facts| search || facts.len() == 1)
            .into_iter()
            .flat_map(|facts| facts.iter());
        // Do not even prepare an alias class when the exact address answers.
        let related =
            std::iter::once_with(move || self.memory_loadable_related_candidates(base, permission))
                .take(usize::from(
                    include_other_spellings && !self.memory_loadable_facts.is_empty(),
                ))
                .flatten();
        exact
            .chain(related)
            .inspect(|_| crate::instrumentation::record_deterministic_work(1))
            .filter(move |fact| match fact {
                Proposition::MemoryLoadable { base: source, .. } => {
                    !base.blocks_proven_distinct(source)
                }
                _ => false,
            })
    }

    /// Class enumeration is premise selection, not part of checked lookup.
    fn memory_loadable_aliases_for_search(
        &self,
        _permission: crate::SearchPermission,
        base: &Address,
    ) -> impl Iterator<Item = Address> {
        self.exact_pointer_aliases(base)
            .cloned()
            .chain(self.equality_graph.pointer_spellings(base))
            .inspect(|_| crate::instrumentation::record_deterministic_work(1))
    }

    fn memory_loadable_related_candidates(
        &self,
        base: &Address,
        permission: Option<crate::SearchPermission>,
    ) -> impl Iterator<Item = &Proposition> {
        let search = permission.is_some();
        // Structural and maintained class coordinates select keys, never all
        // class members or ranges sharing a block. The exact key was already
        // visited by the caller. Only a planner can append other spellings.
        let mut anchors = vec![base.with_offset(AddressOffset::constant(0))];
        let mut offsets = vec![&base.offset];
        while let Some(offset) = offsets.pop() {
            crate::instrumentation::record_deterministic_work(1);
            if let OffsetView::Add(left, right) = offset.view() {
                for part in [left, right] {
                    anchors.push(base.with_offset(part.clone()));
                    offsets.push(part);
                }
            }
        }
        // Two indexed coordinates, independent of the number of spellings:
        // the maintained affine representative and a unique concrete anchor.
        if let Some(coordinate) = self.equality_graph.canonical_pointer(base)
            && let Some(offset) = coordinate.offset.to_offset_term()
        {
            anchors.push(Address::new(
                coordinate.representative.clone(),
                AddressOffset::constant(0),
            ));
            anchors.push(Address::new(coordinate.representative, offset));
        }
        let storage = self.equality_graph.storage_address(base);
        anchors.push(storage.with_offset(AddressOffset::constant(0)));
        anchors.push(storage);
        if let Some(permission) = permission {
            anchors.extend(self.memory_loadable_aliases_for_search(permission, base));
        }
        let mut keys =
            BTreeSet::from([(base.base.clone(), memory_blind_pointer_fingerprint(base))]);
        let anchors = anchors
            .into_iter()
            .filter_map(|anchor| {
                crate::instrumentation::record_deterministic_work(1);
                let key = (
                    anchor.base.clone(),
                    memory_blind_pointer_fingerprint(&anchor),
                );
                keys.insert(key.clone()).then_some(key)
            })
            .collect::<Vec<_>>();
        // A selected singleton can cover an address whose structural anchor
        // normalization erased. Cached length avoids an ambient walk.
        let singleton = self
            .memory_loadable_facts
            .get(&base.base)
            .filter(|facts| facts.len() == 1)
            .or_else(|| {
                // An explicitly selected view may use another block's
                // spelling. Cached lengths select it without an alias
                // walk; coverage still checks the two supplied addresses.
                (self.memory_loadable_facts.len() == 1)
                    .then(|| self.memory_loadable_facts.values().next())
                    .flatten()
                    .filter(|facts| facts.len() == 1)
            })
            .and_then(|facts| facts.iter().next())
            .filter(|fact| match fact {
                Proposition::MemoryLoadable { base, .. } => {
                    !keys.contains(&(base.base.clone(), memory_blind_pointer_fingerprint(base)))
                }
                _ => false,
            });
        anchors
            .into_iter()
            .flat_map(move |(block, fingerprint)| {
                crate::instrumentation::record_deterministic_work(1);
                self.memory_loadable_shape_facts
                    .get(&block)
                    .and_then(|shapes| shapes.get(&fingerprint))
                    .filter(|facts| search || facts.len() == 1)
                    .into_iter()
                    .flat_map(|facts| facts.iter())
            })
            .chain(singleton)
    }

    /// The read-defined facts stated at `pointer` for `value_type`, at one
    /// of its exact aliases, or at another spelling in its equality class:
    /// the keys [`Self::has_memory_read_defined_evidence`] looks up.
    pub(crate) fn search_memory_read_defined_candidates(
        &self,
        _permission: crate::SearchPermission,
        pointer: &Address,
        value_type: ProgramType,
    ) -> Vec<&Proposition> {
        let spellings = self.equality_graph.pointer_spellings(pointer);
        std::iter::once(pointer)
            .chain(self.exact_pointer_aliases(pointer))
            .chain(spellings.iter())
            .filter_map(|candidate| {
                crate::instrumentation::record_deterministic_work(1);
                self.memory_read_defined_facts.get(&(
                    crate::kernel::api::canonicalize_pointer_loads(candidate),
                    value_type,
                ))
            })
            .flat_map(|facts| {
                facts
                    .values()
                    .flat_map(crate::persistent::PersistentSet::iter)
            })
            .inspect(|_| crate::instrumentation::record_deterministic_work(1))
            .collect()
    }

    /// The separation facts the prover consults directly for two memory
    /// ranges: those stated between their blocks, and the residue with a
    /// non-memory side. `None` for any other query shape, which the prover
    /// answers by scanning.
    pub(crate) fn resource_separation_candidates(
        &self,
        left: &Resource,
        right: &Resource,
    ) -> Option<Vec<&Proposition>> {
        let (Resource::Memory(left), Resource::Memory(right)) = (left, right) else {
            return None;
        };
        Some(
            self.memory_separation_candidates(&left.base().base, &right.base().base)
                .map(|(proposition, _, _)| proposition)
                .chain(self.nonmemory_separation_facts.iter())
                .collect(),
        )
    }

    /// SymbolicMemory separations selected by the caller's containment blocks.
    /// Callers additionally name pointers whose related roots and affine
    /// block classes a wide side may cover. A translated window may have no
    /// exact alias at its shifted address, but retains its base's block class.
    /// Results retain proposition order, so a `find`
    /// selects the same witness as the full scan.
    pub(in crate::kernel) fn memory_separations_near<'a, 'b>(
        &'a self,
        blocks: impl IntoIterator<Item = &'b AddressBase>,
        wide_pointers: impl IntoIterator<Item = &'b Address>,
    ) -> std::collections::BTreeSet<&'a Proposition> {
        let blocks = blocks.into_iter().cloned().collect::<BTreeSet<_>>();
        let mut candidates = BTreeSet::new();
        let mut visit = |index: &'a crate::persistent::PersistentMap<
            AddressBase,
            crate::persistent::PersistentSet<Proposition>,
        >,
                         block: &AddressBase| {
            crate::instrumentation::record_deterministic_work(1);
            for fact in index
                .get(block)
                .into_iter()
                .flat_map(crate::persistent::PersistentSet::iter)
            {
                crate::instrumentation::record_deterministic_work(1);
                candidates.insert(fact);
            }
        };
        for block in &blocks {
            visit(&self.separation_facts_by_block, block);
        }
        if !self.wide_separation_facts_by_block.is_empty() {
            let mut wide_blocks = blocks;
            for pointer in wide_pointers {
                wide_blocks.extend(self.equality_graph.pointer_class_blocks(&pointer.base));
                wide_blocks.extend(crate::kernel::primitives::related_pointer_root_blocks(
                    pointer, self,
                ));
            }
            for block in wide_blocks {
                visit(&self.wide_separation_facts_by_block, &block);
            }
        }
        candidates
    }

    pub(in crate::kernel) fn memory_loadable_candidates_for_object(
        &self,
        pointer: &Address,
    ) -> impl Iterator<Item = &Proposition> {
        crate::instrumentation::record_deterministic_work(1);
        self.memory_loadable_object_facts
            .get(&pointer.object_identity())
            .into_iter()
            .flat_map(crate::persistent::PersistentSet::iter)
            .inspect(|_| crate::instrumentation::record_deterministic_work(1))
    }

    fn memory_separation_key(
        left: &AddressBase,
        right: &AddressBase,
    ) -> (AddressBase, AddressBase) {
        if left <= right {
            (left.clone(), right.clone())
        } else {
            (right.clone(), left.clone())
        }
    }

    /// Files a `ResourceContains` fact under its parent's key.
    fn adjust_resource_contains_fact(&mut self, proposition: &Proposition) {
        let Proposition::ResourceContains { parent, child } = proposition else {
            return;
        };
        match &**child {
            Resource::Memory(range) => {
                self.memory_containers =
                    with_adjusted_member(&self.memory_containers, &range.base().base, proposition);
            }
            child => {
                self.resource_containers =
                    with_adjusted_member(&self.resource_containers, child, proposition);
            }
        }
        let key = ResourceContainsKey::of(parent);
        let facts = self
            .resource_contains_facts
            .get(&key)
            .cloned()
            .unwrap_or_default();
        let facts = facts.with_value(proposition.clone());
        self.resource_contains_facts = if facts.is_empty() {
            self.resource_contains_facts.without_key(&key)
        } else {
            self.resource_contains_facts.with_inserted(key, facts)
        };
    }

    /// The separation facts with a side that may contain `resource`, a
    /// non-memory resource. Containment of a non-memory resource is identity
    /// or a chain of containment facts down to it
    /// (`proves_resource_contains_inner`), so its containers are walked
    /// upward through the facts filed under each child. A memory parent on
    /// the way is contained by range, up to memory resolution: by a stated
    /// separation's memory side filed under a block related to its base
    /// (`memory_separations_near`), or by a non-memory side, which the
    /// residual list holds (`nonmemory_separation_facts`).
    pub(in crate::kernel) fn separations_with_side_containing(
        &self,
        resource: &Resource,
    ) -> BTreeSet<&Proposition> {
        let mut containers = BTreeSet::from([resource]);
        let mut memory_parents = Vec::new();
        let mut pending = vec![resource];
        while let Some(current) = pending.pop() {
            for fact in self
                .resource_containers
                .get(current)
                .into_iter()
                .flat_map(crate::persistent::PersistentSet::iter)
            {
                crate::instrumentation::record_deterministic_work(1);
                let Proposition::ResourceContains { parent, .. } = fact else {
                    continue;
                };
                if let Resource::Memory(range) = &**parent {
                    memory_parents.push(range);
                    continue;
                }
                if containers.insert(parent) {
                    pending.push(parent);
                }
            }
        }
        let mut separations = BTreeSet::new();
        for container in containers {
            crate::instrumentation::record_deterministic_work(1);
            for fact in self
                .nonmemory_separations_by_side
                .get(container)
                .into_iter()
                .flat_map(crate::persistent::PersistentSet::iter)
            {
                crate::instrumentation::record_deterministic_work(1);
                separations.insert(fact);
            }
        }
        if !memory_parents.is_empty() {
            let blocks = memory_parents
                .iter()
                .flat_map(|range| {
                    crate::kernel::primitives::related_pointer_root_blocks(range.base(), self)
                })
                .collect::<BTreeSet<_>>();
            separations.extend(self.memory_separations_near(
                blocks.iter(),
                memory_parents.iter().map(|range| range.base()),
            ));
            separations.extend(self.nonmemory_separation_facts.iter().inspect(|_| {
                crate::instrumentation::record_deterministic_work(1);
            }));
        }
        separations
    }

    /// The `ResourceContains` facts whose parent `current` may contain by
    /// `resource_contains_builtin`: filed under `current` itself, or for a
    /// memory range under its base block and the blocks of the base's exact
    /// aliases.
    pub(super) fn resource_contains_candidates(&self, current: &Resource) -> Vec<&Proposition> {
        let mut keys = vec![ResourceContainsKey::of(current)];
        if let Resource::Memory(range) = current {
            for alias in self.exact_pointer_aliases(range.base()) {
                let key = ResourceContainsKey::Block(alias.base.clone());
                if !keys.contains(&key) {
                    keys.push(key);
                }
            }
        }
        keys.iter()
            .filter_map(|key| self.resource_contains_facts.get(key))
            .flat_map(crate::persistent::PersistentSet::iter)
            .inspect(|_| crate::instrumentation::record_deterministic_work(1))
            .collect()
    }

    fn adjust_memory_separation_fact(&mut self, proposition: &Proposition) {
        let Some(pair) = Self::proposition_memory_separation(proposition) else {
            return;
        };
        self.adjust_separated_anchor_offsets(proposition, &pair.0, &pair.1);
        // A whole object of symbolic size is a fixed interval too: its span
        // is its size term.
        let anchor = |range: &MemoryRange| {
            memory_range_anchor(range).or_else(|| {
                range
                    .wide_bounds()
                    .filter(|(start, end)| {
                        range.element_width() == 1
                            && start.uint64_as_const() == Some(0)
                            && (range.symbolic_object().is_some()
                                || TypeParameterName::of_size_term(end).is_some())
                    })
                    .map(|_| range.start_pointer().offset.clone())
            })
        };
        if let (Some(left), Some(right)) = (anchor(&pair.0), anchor(&pair.1)) {
            self.separated_address_classes.adjust(
                proposition,
                pair.0.base().with_offset(left),
                pair.1.base().with_offset(right),
                &self.equality_graph,
            );
        }
        let key = Self::memory_separation_key(&pair.0.base().base, &pair.1.base().base);
        // Persistent by block pair, so an insertion copies only its own
        // pair's bucket, not every other pair's.
        let mut pairs = self
            .memory_separation_facts
            .get(&key)
            .cloned()
            .unwrap_or_default();
        std::sync::Arc::make_mut(&mut pairs).push((proposition.clone(), pair.0, pair.1));

        self.memory_separation_facts = if pairs.is_empty() {
            self.memory_separation_facts.without_key(&key)
        } else {
            self.memory_separation_facts.with_inserted(key, pairs)
        };
    }

    /// Files a memory separation under each endpoint block,
    /// in the narrow or wide index according to its bounds.
    fn adjust_separation_block_fact(&mut self, proposition: &Proposition) {
        let Some((left, right)) = proposition.memory_separation() else {
            return;
        };
        let index = if left.wide_bounds().is_some() || right.wide_bounds().is_some() {
            &mut self.wide_separation_facts_by_block
        } else {
            &mut self.separation_facts_by_block
        };
        let mut blocks = vec![left.base().base.clone()];
        if right.base().base != left.base().base {
            blocks.push(right.base().base.clone());
        }
        for key in blocks {
            let bucket = index.get(&key).cloned().unwrap_or_default();
            let bucket = bucket.with_value(proposition.clone());
            *index = if bucket.is_empty() {
                index.without_key(&key)
            } else {
                index.with_inserted(key, bucket)
            };
        }
    }

    /// Maintains the residual separation-fact list: `ResourceSeparate`
    /// facts with at least one non-memory side, which the block-pair index
    /// cannot serve but whose containment may entail memory separation.
    fn adjust_nonmemory_separation_fact(&mut self, proposition: &Proposition) {
        self.index_explicit_memory_boundary(proposition);
        let Proposition::ResourceSeparate { left, right } = proposition else {
            return;
        };
        if Self::proposition_memory_separation(proposition).is_some() {
            return;
        }
        for side in [left, right] {
            if !matches!(**side, Resource::Memory(_)) {
                self.nonmemory_separations_by_side =
                    with_adjusted_member(&self.nonmemory_separations_by_side, side, proposition);
            }
        }
        let residuals = std::sync::Arc::make_mut(&mut self.nonmemory_separation_facts);
        if !residuals.contains(proposition) {
            residuals.push(proposition.clone());
        }
    }

    /// Stated separations whose nonempty anchors are exactly these addresses.
    /// Unlike the block-pair bucket, unrelated external parameters cannot be
    /// candidates. Consumers must still check both complete access widths.
    pub(in crate::kernel) fn anchored_memory_separation_candidates(
        &self,
        left: &Address,
        right: &Address,
    ) -> impl Iterator<Item = &Proposition> {
        let left = self.equality_graph.storage_address(left);
        let right = self.equality_graph.storage_address(right);
        let facts = if left.base == right.base {
            self.separated_anchor_offsets
                .get(&Self::separated_anchor_key(
                    left.offset.clone(),
                    right.offset.clone(),
                ))
        } else {
            self.separated_anchor_pointers
                .get(&Self::separated_pointer_key(left, right))
        };
        facts.into_iter().flat_map(|facts| facts.iter())
    }

    /// The stated memory separations between these two blocks, from the
    /// block-pair index. A composition's same-block separations are not
    /// here: they are asked of the composition when a query needs one
    /// ([`Self::composition_separated_members`]).
    pub(super) fn memory_separation_candidates(
        &self,
        left: &AddressBase,
        right: &AddressBase,
    ) -> impl Iterator<Item = (&Proposition, &MemoryRange, &MemoryRange)> + Clone {
        let key = Self::memory_separation_key(left, right);
        self.memory_separation_facts
            .get(&key)
            .map(|pairs| pairs.as_slice())
            .unwrap_or(&[])
            .iter()
            .map(|(proposition, left, right)| (proposition, left, right))
    }

    /// The composition law, asked on demand: the first held composition with
    /// two distinct owned members that it separates, `left` accepting the
    /// first, `right` the second, and `admit` the pair
    /// (`ResourceContext::separated_owned_members`). The members may lie in
    /// different blocks. Each composition asks its members of the two
    /// blocks, so the query costs the members it reads and never their
    /// pairs, and nothing is stated into this context beforehand.
    ///
    /// `left_at` and `right_at` are addresses the two sides are spelled at;
    /// they choose which members are asked first and never change the
    /// answer (`ResourceContext::separated_owned_members`).
    pub(in crate::kernel) fn composition_separated_members<'a>(
        &'a self,
        left_at: &Address,
        right_at: &Address,
        left: impl Fn(&MemoryRange) -> bool,
        right: impl Fn(&MemoryRange) -> bool,
        admit: impl Fn(&MemoryRange, &MemoryRange) -> bool,
    ) -> Option<(&'a ResourceContext, &'a MemoryRange, &'a MemoryRange)> {
        let (left_block, right_block) = (&left_at.base, &right_at.base);
        // A composition holding the pair is listed under each member's
        // block (`CompositionMemberIndex`).
        self.composition_members
            .listed_under([], [left_block, right_block])
            .into_iter()
            .find_map(|resources| {
                resources
                    .separated_owned_members(
                        left_block,
                        right_block,
                        left_at,
                        right_at,
                        self,
                        &left,
                        &right,
                        &admit,
                    )
                    .map(|(left, right)| (resources, left, right))
            })
    }

    /// Separation of an exposed owner and a checked borrow-bound projection.
    /// Candidate lookup uses only the queried address keys, and the retained
    /// composition is the authority subsequently checked by memory evidence.
    pub(in crate::kernel) fn borrow_partition_separated_members<'a>(
        &'a self,
        left: &Address,
        right: &Address,
        contains_left: impl Fn(&MemoryRange) -> bool,
        contains_right: impl Fn(&MemoryRange) -> bool,
    ) -> Option<(&'a ResourceContext, &'a MemoryRange, &'a MemoryRange)> {
        for source in self
            .composition_object_resources
            .partition_sources_at(&[left, right])
        {
            if !self.resource_compositions.contains(source) {
                continue;
            }
            for borrowed in [false, true] {
                if let Some((a, b)) = source
                    .partition_memory_member_at(left, borrowed, &contains_left)
                    .zip(source.partition_memory_member_at(right, !borrowed, &contains_right))
                    && !self.memory_ranges_overlap_after_base_equality(a, b)
                {
                    record_implicit_consulted_premises(
                        self,
                        &Proposition::ResourceComposition(source.clone()),
                    );
                    return Some((source, a, b));
                }
            }
        }
        None
    }

    /// Publish the held entry composition's address input once in this
    /// context's lineage. This prepares an index over the explicit input;
    /// subsequent equality facts advance only their own class deltas.
    /// The publication changes no logical facts or resource permissions.
    pub(crate) fn with_prepared_resource_addresses(mut self, resources: &ResourceContext) -> Self {
        let observable = resources.observable_composition();
        observable.synchronize_memory_equalities(&self);
        self.composition_object_resources.admit(&observable);
        self
    }

    fn adjust_comparison_view(&mut self, source: &Proposition) {
        // A bare machine comparison (including an observed Integer comparison)
        // is covered by the atomic index. Other bare conditions have no
        // comparison view. Only compound propositions and resources file here.
        if matches!(source, Proposition::ConditionIs(..)) {
            return;
        }
        // Only the newly admitted proposition is visited, never the context.
        let Some(view) = observation_comparisons::PropositionKey::for_source(source) else {
            return;
        };
        let sources = self
            .comparison_views
            .get(&view)
            .cloned()
            .unwrap_or_default();
        self.comparison_views
            .insert(view, sources.with_value(source.clone()));
    }

    pub(super) fn insert_proposition_fact(&mut self, proposition: Proposition) {
        self.insert_shared_proposition_fact(std::sync::Arc::new(proposition));
    }

    fn insert_shared_proposition_fact(&mut self, shared: std::sync::Arc<Proposition>) {
        let proposition = shared.as_ref();
        #[cfg(test)]
        crate::kernel::load_variable_fact_census::observe(proposition);
        self.execution_variable_ceiling.file_proposition(&shared);
        if let Proposition::ResourceComposition(resources) = proposition {
            if !self.resource_compositions.contains(resources) {
                self.resource_compositions =
                    self.resource_compositions.with_value(resources.clone());
                self.composition_members.admit(resources);
                self.composition_object_resources.admit(resources);
                self.composition_object_resources
                    .advance_memory_equalities(self);
                self.content_fingerprint ^= Self::fingerprint(3, &resources);
                self.admit_shared_exact_propagation(shared);
            }
            return;
        }
        if self
            .prop_facts
            .insert(crate::kernel::clone_proposition_iteratively(proposition))
            .is_none()
        {
            self.execution_fact_projection.insert(
                ContextFactKey::Proposition(proposition.clone()),
                std::sync::Arc::new(ExecutionPureFact::from_shared(shared.clone())),
            );
            self.adjust_comparison_view(proposition);
            self.adjust_atomic_connection_fact(proposition);
            self.adjust_stated_proposition_index(proposition);
            if matches!(proposition, Proposition::Or(_, _)) {
                self.disjunction_facts = self
                    .disjunction_facts
                    .with_value(crate::kernel::clone_proposition_iteratively(proposition));
            }
            if matches!(proposition, Proposition::ResourceSeparate { .. }) {
                self.separation_facts = self
                    .separation_facts
                    .with_value(crate::kernel::clone_proposition_iteratively(proposition));
            }
            self.adjust_algebraic_constructor_field_equalities(proposition);
            self.adjust_algebraic_constructor_conflict(proposition);
            self.adjust_algebraic_variable_constructor(proposition);
            self.adjust_algebraic_graph_equality(proposition);
            self.adjust_pointer_equality(proposition);
            self.adjust_same_allocation_fact(proposition);
            self.adjust_algebraic_variable_variant_evidence(proposition);
            self.adjust_memory_loadable_fact(proposition);
            self.adjust_separation_block_fact(proposition);
            self.adjust_memory_separation_fact(proposition);
            self.adjust_nonmemory_separation_fact(proposition);
            self.adjust_resource_contains_fact(proposition);
            self.adjust_pointer_class_fact(proposition);
            self.content_fingerprint ^= Self::fingerprint(2, &proposition);
            let closed_if =
                crate::kernel::proof::fact_reasoning::closed_algebraic_if_comparison(proposition);
            self.admit_shared_exact_propagation(shared);
            if let Some(reading) = closed_if {
                self.insert_proposition_fact(reading);
            }
        }
    }

    #[cfg(test)]
    pub(crate) fn disjunction_fact_count(&self) -> usize {
        self.disjunction_facts.len()
    }

    #[cfg(test)]
    pub(super) fn reset_condition_implication_antecedent_checks() {
        CONDITION_IMPLICATION_ANTECEDENT_CHECKS.with(|checks| checks.set(0));
    }

    #[cfg(test)]
    pub(super) fn condition_implication_antecedent_checks() -> usize {
        CONDITION_IMPLICATION_ANTECEDENT_CHECKS.with(Cell::get)
    }

    #[cfg(test)]
    pub(super) fn reset_memory_separation_candidate_checks() {
        MEMORY_SEPARATION_CANDIDATE_CHECKS.with(|checks| checks.set(0));
    }

    #[cfg(test)]
    pub(super) fn memory_separation_candidate_checks() -> usize {
        MEMORY_SEPARATION_CANDIDATE_CHECKS.with(Cell::get)
    }

    #[cfg(test)]
    pub(super) fn reset_memory_separation_recursive_candidate_checks() {
        MEMORY_SEPARATION_RECURSIVE_CANDIDATE_CHECKS.with(|checks| checks.set(0));
    }

    #[cfg(test)]
    pub(super) fn memory_separation_recursive_candidate_checks() -> usize {
        MEMORY_SEPARATION_RECURSIVE_CANDIDATE_CHECKS.with(Cell::get)
    }

    /// Keep repeated decisions over this borrowed fact set under one memo
    /// identity. Recursive memory resolution can ask several alias questions
    /// about the same large context; without an enclosing scope each question
    /// re-hashes the entire context before consulting the decision memo.
    pub(super) fn enter_id_scope(&self) -> PureFactContextIdScope {
        PureFactContextIdScope::enter(self)
    }

    pub fn new() -> Self {
        Self::default()
    }

    /// Whether this context's facts (`pure_facts`) are `other`'s by storage
    /// identity: the two hold one and the same condition and proposition
    /// sets, so every fact of either is exactly a fact of the other. A
    /// `false` says nothing.
    pub(crate) fn holds_the_facts_of(&self, other: &Self) -> bool {
        self.condition_facts
            .shares_root_with(&other.condition_facts)
            && self.prop_facts.ptr_eq(&other.prop_facts)
    }

    #[cfg(test)]
    pub(crate) fn shares_fact_storage_with(&self, other: &Self) -> bool {
        self.condition_facts
            .shares_root_with(&other.condition_facts)
            && self
                .signed_order_bounds
                .shares_root_with(&other.signed_order_bounds)
            && self
                .int64_signed_order_bounds
                .shares_root_with(&other.int64_signed_order_bounds)
            && self
                .uint32_order_bounds
                .shares_root_with(&other.uint32_order_bounds)
            && self
                .uint64_order_bounds
                .shares_root_with(&other.uint64_order_bounds)
            && self
                .memory_load_condition_facts
                .shares_root_with(&other.memory_load_condition_facts)
            && self.prop_facts.ptr_eq(&other.prop_facts)
            && self
                .stated_proposition_index
                .shares_storage_with(&other.stated_proposition_index)
            && self
                .equality_graph
                .admitted
                .algebraic_constructor_field_equalities
                .shares_root_with(
                    &other
                        .equality_graph
                        .admitted
                        .algebraic_constructor_field_equalities,
                )
            && self
                .algebraic_constructor_conflicts
                .shares_root_with(&other.algebraic_constructor_conflicts)
            && self
                .algebraic_variable_constructors
                .shares_root_with(&other.algebraic_variable_constructors)
            && self
                .resource_compositions
                .shares_root_with(&other.resource_compositions)
            && self
                .memory_loadable_facts
                .shares_root_with(&other.memory_loadable_facts)
            && self
                .memory_loadable_object_facts
                .shares_root_with(&other.memory_loadable_object_facts)
            && self
                .memory_loadable_shape_facts
                .shares_root_with(&other.memory_loadable_shape_facts)
            && self
                .memory_separation_facts
                .shares_root_with(&other.memory_separation_facts)
    }

    #[cfg(test)]
    pub(crate) fn memory_separation_candidate_count(
        &self,
        left: &AddressBase,
        right: &AddressBase,
    ) -> usize {
        self.memory_separation_candidates(left, right).count()
    }

    #[cfg(test)]
    pub(crate) fn memory_loadable_candidate_count(&self, block: &AddressBase) -> usize {
        self.memory_loadable_candidates(block).count()
    }

    pub(crate) fn memo_fingerprint(&self) -> u64 {
        self.content_fingerprint
    }

    /// This context with `owner`, the writer's current observable
    /// composition or `None` when it has none to state, as the ownership its
    /// stores are separated by. A store writes only memory its writer owns
    /// now, so a cached cell in a different member of that ownership keeps
    /// its value; compositions stated earlier on the path are not consulted,
    /// which keeps a store's work independent of the path's length.
    pub(in crate::kernel) fn with_store_owner(self, owner: Option<ResourceContext>) -> Self {
        self.with_store_owners(owner.into_iter().collect())
    }

    /// This context with `opened`, a composition the store opened from what
    /// its writer holds now, stated and added to the store's owners. Without
    /// owners (a context no writer stated them in) it is only stated.
    pub(in crate::kernel) fn with_additional_store_owner(self, opened: ResourceContext) -> Self {
        match &self.store_owners {
            Some(owners) => {
                let mut owners = owners.as_ref().clone();
                owners.push(opened);
                self.with_store_owners(owners)
            }
            None => self.assume_proposition(Proposition::ResourceComposition(opened)),
        }
    }

    fn with_store_owners(mut self, owners: Vec<ResourceContext>) -> Self {
        for owner in &owners {
            self = self.assume_proposition(Proposition::ResourceComposition(owner.clone()));
        }
        if let Some(previous) = &self.store_owners {
            self.content_fingerprint ^= Self::fingerprint(5, previous);
        }
        let owners = std::sync::Arc::new(owners);
        self.content_fingerprint ^= Self::fingerprint(5, &owners);
        self.store_owners = Some(owners);
        self
    }

    /// The compositions the writer stated as its store owners, if it did.
    pub(in crate::kernel) fn store_owners(&self) -> Option<&[ResourceContext]> {
        self.store_owners.as_deref().map(Vec::as_slice)
    }

    /// Return required verification conditions even when the input already
    /// proves them. Statement preparation leaves their proofs to its driver;
    /// this policy changes obligations, never the terms being evaluated.
    pub(crate) fn retaining_required_obligations(self) -> Self {
        self.with_reasoning_policy(ReasoningPolicy::RETAIN_REQUIRED_OBLIGATIONS)
    }

    /// Argument capture retains its domains for explicit theorem evidence.
    /// This is separate from statement obligation presentation: Integer path
    /// guards must not become extra wrappers on unrelated statement goals.
    pub(crate) fn retaining_argument_obligations(self) -> Self {
        self.retaining_required_obligations()
            .with_reasoning_policy(ReasoningPolicy::RETAIN_ARGUMENT_DOMAINS)
    }

    pub(crate) fn retains_argument_obligations(&self) -> bool {
        self.reasoning_policy
            .contains(ReasoningPolicy::RETAIN_ARGUMENT_DOMAINS)
    }

    pub(crate) fn retains_required_obligations(&self) -> bool {
        self.reasoning_policy
            .contains(ReasoningPolicy::RETAIN_REQUIRED_OBLIGATIONS)
    }

    /// Keep contextual loadability consequences as explicit proof obligations
    /// instead of silently discharging them while symbolic execution is being
    /// planned.
    ///
    /// Condition reasoning is unchanged: this flag only controls the
    /// obligation boundary used by the evaluator.
    pub(crate) fn defer_non_exact_loadability_obligations(self) -> Self {
        self.with_reasoning_policy(ReasoningPolicy::DEFER_NON_EXACT_LOADABILITY_OBLIGATIONS)
    }

    pub(crate) fn should_defer_non_exact_loadability_obligations(&self) -> bool {
        self.reasoning_policy
            .contains(ReasoningPolicy::DEFER_NON_EXACT_LOADABILITY_OBLIGATIONS)
    }

    /// Surface-certificate synthesis uses this only to structurally lower a
    /// candidate form before comparing it with an already-certified
    /// kernel proposition. Ordinary proof checking must not enable it.
    pub(crate) fn allow_symbolic_contract_loads(self) -> Self {
        self.with_reasoning_policy(ReasoningPolicy::ALLOW_SYMBOLIC_CONTRACT_LOADS)
    }

    pub(crate) fn should_allow_symbolic_contract_loads(&self) -> bool {
        self.reasoning_policy
            .contains(ReasoningPolicy::ALLOW_SYMBOLIC_CONTRACT_LOADS)
    }

    /// Evaluate a contract entry's own resource clauses. Each states what the
    /// opaque bounds of its pointer covers, so it is assumed, not checked;
    /// the entry builder then records the coverage it states.
    pub(crate) fn assume_entry_clause_spans(self) -> Self {
        self.with_reasoning_policy(ReasoningPolicy::ASSUME_ENTRY_CLAUSE_SPANS)
    }

    pub(crate) fn should_assume_entry_clause_spans(&self) -> bool {
        self.reasoning_policy
            .contains(ReasoningPolicy::ASSUME_ENTRY_CLAUSE_SPANS)
    }

    /// Project a held resource's body using the domains its fold established.
    /// Ordinary entry requirements and new folds keep their domain obligations.
    pub(crate) fn assume_held_resource_domains(self) -> Self {
        self.with_reasoning_policy(ReasoningPolicy::ASSUME_HELD_RESOURCE_DOMAINS)
    }

    pub(crate) fn should_assume_held_resource_domains(&self) -> bool {
        self.reasoning_policy
            .contains(ReasoningPolicy::ASSUME_HELD_RESOURCE_DOMAINS)
    }

    pub(crate) fn require_owned_expression_loads(mut self) -> Self {
        if self.should_allow_symbolic_contract_loads() {
            self.toggle_reasoning_policy(ReasoningPolicy::ALLOW_SYMBOLIC_CONTRACT_LOADS);
        }
        self.with_reasoning_policy(ReasoningPolicy::REQUIRE_OWNED_EXPRESSION_LOADS)
    }

    /// An empty context with this one's reasoning policy: the context a
    /// fact-free lowering runs in (`kernel::fact_stability`).
    pub(crate) fn without_facts(&self) -> Self {
        let mut empty = Self::new();
        empty.reasoning_policy = self.reasoning_policy;
        empty
    }

    fn with_reasoning_policy(mut self, choice: ReasoningPolicy) -> Self {
        if !self.reasoning_policy.contains(choice) {
            self.toggle_reasoning_policy(choice);
        }
        self
    }

    pub(in crate::kernel) fn with_reasoning_policy_of(mut self, source: &Self) -> Self {
        self.content_fingerprint ^=
            self.reasoning_policy.fingerprint() ^ source.reasoning_policy.fingerprint();
        self.reasoning_policy = source.reasoning_policy;
        self
    }

    fn toggle_reasoning_policy(&mut self, choice: ReasoningPolicy) {
        self.reasoning_policy.toggle(choice);
        self.content_fingerprint ^= choice.fingerprint();
    }

    pub(in crate::kernel) fn should_require_owned_expression_loads(&self) -> bool {
        self.reasoning_policy
            .contains(ReasoningPolicy::REQUIRE_OWNED_EXPRESSION_LOADS)
    }

    pub(crate) fn transport_memory_load_condition_facts(self) -> Self {
        self.with_reasoning_policy(ReasoningPolicy::TRANSPORT_MEMORY_LOAD_CONDITION_FACTS)
    }

    pub(crate) fn should_transport_memory_load_condition_facts(&self) -> bool {
        self.reasoning_policy
            .contains(ReasoningPolicy::TRANSPORT_MEMORY_LOAD_CONDITION_FACTS)
    }

    pub(crate) fn defer_non_exact_condition_reasoning(self) -> Self {
        self.with_reasoning_policy(ReasoningPolicy::DEFER_NON_EXACT_CONDITION_REASONING)
    }

    pub(super) fn should_defer_non_exact_condition_reasoning(&self) -> bool {
        self.reasoning_policy
            .contains(ReasoningPolicy::DEFER_NON_EXACT_CONDITION_REASONING)
    }

    /// The pure function definitions the kernel evaluates constant
    /// applications by. A context carries one table.
    pub(crate) fn prefer_symbolic_external_loads(self) -> Self {
        self.with_reasoning_policy(ReasoningPolicy::PREFER_SYMBOLIC_EXTERNAL_LOADS)
    }

    pub(super) fn should_prefer_symbolic_external_loads(&self) -> bool {
        self.reasoning_policy
            .contains(ReasoningPolicy::PREFER_SYMBOLIC_EXTERNAL_LOADS)
    }

    #[cfg(test)]
    pub(crate) fn force_symbolic_external_loads(self) -> Self {
        self.with_reasoning_policy(ReasoningPolicy::FORCE_SYMBOLIC_EXTERNAL_LOADS)
    }

    pub(crate) fn should_force_symbolic_external_loads(&self) -> bool {
        self.reasoning_policy
            .contains(ReasoningPolicy::FORCE_SYMBOLIC_EXTERNAL_LOADS)
    }

    pub(crate) fn keep_spec_loads_symbolic(self) -> Self {
        self.with_reasoning_policy(ReasoningPolicy::KEEP_SPEC_LOADS_SYMBOLIC)
    }

    pub(super) fn should_keep_spec_loads_symbolic(&self) -> bool {
        self.reasoning_policy
            .contains(ReasoningPolicy::KEEP_SPEC_LOADS_SYMBOLIC)
    }

    pub(in crate::kernel) fn condition_difference_graph(
        &self,
    ) -> &crate::kernel::difference_graph::DifferenceGraph {
        self.difference_graph.graph(|| {
            self.condition_facts
                .scan_stored_for_upkeep()
                .map(|(condition, value)| (condition, *value))
                .collect()
        })
    }

    /// What difference logic over this context's condition facts decides
    /// about `condition` (`docs/internals/verification-efficiency.md`), with `extra` facts
    /// assumed on top: a path's facts not yet in the context.
    pub(crate) fn difference_decision(
        &self,
        condition: &StoredConditionTerm,
        extra: &[(StoredConditionTerm, bool)],
    ) -> Option<bool> {
        self.difference_decision_with_graph(condition, || self.difference_graph_with_facts(extra))
    }

    pub(in crate::kernel) fn difference_decision_with_graph<'a>(
        &self,
        condition: &StoredConditionTerm,
        graph: impl FnOnce() -> Cow<'a, DifferenceGraph>,
    ) -> Option<bool> {
        self.fast_leaf_decision_with_graph(condition, graph)
    }

    pub(in crate::kernel) fn stored_difference_decision(
        &self,
        condition: &StoredConditionTerm,
    ) -> Option<bool> {
        self.stored_difference_decision_with_graph(condition, || {
            Cow::Borrowed(self.condition_difference_graph())
        })
    }

    pub(in crate::kernel) fn stored_difference_decision_with_graph<'a>(
        &self,
        condition: &StoredConditionTerm,
        graph: impl FnOnce() -> Cow<'a, DifferenceGraph>,
    ) -> Option<bool> {
        let view = condition.producer_view();
        if view.overflow().is_some() {
            return self.fast_overflow_decision(view);
        }
        if let Some((format, relation, operands)) = view.comparison()
            && literal_machine_match_operand(format, relation, operands).is_some()
        {
            // The literal and the opaque match are unchanged by native read
            // canonicalization. The graph accepts their retained endpoints.
            return graph().decide_comparison_operands(format, relation, operands);
        }
        if let Some((format, relation, operands)) = condition.written_comparison_operands() {
            return self
                .fast_machine_comparison(view, format, relation, operands, graph)
                .or_else(|| self.tagged_comparison_decision(format, relation, operands));
        }
        self.difference_decision_with_graph(
            condition.is_pointer_equality().then_some(condition)?,
            graph,
        )
    }

    /// The fast decisions with no search: the difference graph, asked the
    /// question and its canonical form, and the keyed pointer and division
    /// rules.
    pub(in crate::kernel) fn fast_leaf_decision(
        &self,
        condition: &StoredConditionTerm,
        extra: &[(StoredConditionTerm, bool)],
    ) -> Option<bool> {
        self.fast_leaf_decision_with_graph(condition, || self.difference_graph_with_facts(extra))
    }

    fn difference_graph_with_facts(
        &self,
        facts: &[(StoredConditionTerm, bool)],
    ) -> Cow<'_, DifferenceGraph> {
        let mut graph = Cow::Borrowed(self.condition_difference_graph());
        for (fact, value) in facts {
            graph.to_mut().assume_condition(fact, *value);
        }
        graph
    }

    fn has_numeric_pointer_source(&self, condition: &StoredConditionTerm) -> bool {
        let sources = &self.equality_graph.admitted.pointer_address_sources;
        if sources.is_empty() {
            return false;
        }
        match condition.pointer_equality() {
            Some(pair @ (PointerEquality::Address(_) | PointerEquality::Offset(_))) => {
                sources.contains_key(condition) || sources.contains_key(&pair.mirrored())
            }
            _ => false,
        }
    }

    fn fast_leaf_decision_with_graph<'a>(
        &self,
        condition: &StoredConditionTerm,
        graph: impl FnOnce() -> Cow<'a, DifferenceGraph>,
    ) -> Option<bool> {
        if self.has_numeric_pointer_source(condition) {
            return Some(true);
        }
        let graph = graph();
        let view = condition.operand_view();
        graph
            .decide_stored(condition)
            .or_else(|| {
                let canonical = crate::kernel::eval::canonical_condition(view);
                (canonical != *condition)
                    .then(|| graph.decide_stored(&canonical))
                    .flatten()
            })
            .or_else(|| {
                if view.written_address_operands().is_some()
                    || view.written_offset_operands().is_some()
                {
                    self.decide_pointer_disequality(view)
                } else {
                    None
                }
            })
    }

    fn fast_machine_comparison<'a>(
        &self,
        view: BooleanOperandView<'_>,
        format: MachineIntegerType,
        relation: CompareRelation,
        operands: [&OldMachineTerm; 2],
        graph: impl FnOnce() -> Cow<'a, DifferenceGraph>,
    ) -> Option<bool> {
        let [left, right] = operands;
        if format == MachineIntegerType::Int64
            && relation == CompareRelation::Equal
            && left.address_pointer().is_some()
            && right.address_pointer().is_some()
        {
            if self.equality_graph.are_uint64_equal(left, right) {
                return Some(true);
            }
            if self.equality_graph.knows_machine_comparison(
                format,
                relation,
                operands.map(MachineOperandView::Old),
                false,
            ) || self.indexed_address_separation(view)
            {
                return Some(false);
            }
        }
        let graph = graph();
        graph
            .decide_comparison_operands(format, relation, operands.map(MachineOperandView::Old))
            .or_else(|| {
                let canonical = operands.map(crate::kernel::eval::canonical_term);
                if canonical.each_ref() == operands {
                    return None;
                }
                graph.decide_comparison_operands(
                    format,
                    relation,
                    canonical.each_ref().map(MachineOperandView::Old),
                )
            })
    }

    /// Pointer-tag rules may call the fast leaf decision on subgoals.
    fn tagged_comparison_decision(
        &self,
        format: MachineIntegerType,
        relation: CompareRelation,
        [left, right]: [&OldMachineTerm; 2],
    ) -> Option<bool> {
        if format != MachineIntegerType::Int64 || relation != CompareRelation::Equal {
            return None;
        }
        let mut used = crate::kernel::eval::pointer_tags::UsedFacts::fast_only();
        self.decide_pointer_word_equality_citing(left, right, &mut used)
    }

    pub(in crate::kernel) fn fast_overflow_decision(
        &self,
        view: BooleanOperandView<'_>,
    ) -> Option<bool> {
        let (format, operation, operands) = view.overflow()?;
        self.fast_overflow_on_graph(
            self.condition_difference_graph(),
            format,
            operation,
            operands,
        )
    }

    pub(in crate::kernel) fn fast_overflow_on_graph(
        &self,
        graph: &crate::kernel::difference_graph::DifferenceGraph,
        format: MachineIntegerType,
        operation: OverflowOperation,
        operands: [MachineOperandView<'_>; 2],
    ) -> Option<bool> {
        // Keep the exact names used by the division fact and alias registries.
        let written = operands.map(MachineOperandView::written_predicate_operand);
        let written = written.each_ref().map(|operand| operand.as_ref());
        let operands = written.map(MachineOperandView::Old);
        graph
            .decide_overflow_operands(format, operation, operands)
            .or_else(|| {
                let canonical = written.map(crate::kernel::eval::canonical_term);
                if canonical.each_ref() == written {
                    return None;
                }
                let canonical = StoredConditionTerm::written_overflow(
                    format,
                    operation,
                    canonical.each_ref().map(MachineOperandView::Old),
                );
                graph.decide_stored(&canonical)
            })
            .or_else(|| {
                (format == MachineIntegerType::Int32
                    && operation == OverflowOperation::Divide
                    && self.divide_overflow_excluded_by_disjunction(operands))
                .then_some(false)
            })
            .or_else(|| aliased_overflow_operands(graph, format, operation, operands))
    }

    pub(crate) fn proves_exact(&self, proposition: &Proposition) -> bool {
        if solve_builtin_prop(proposition) {
            return true;
        }
        // The read-over-write authority: a read of a stored cell is the
        // value stored there (`eval::read_over_write_value`). Consulted only
        // when the proposition does not hold as written.
        self.proves_exact_unresolved(proposition)
            || crate::kernel::eval::comparison_form(proposition).is_some_and(|resolved| {
                self.proves_exact_unresolved(&resolved)
                    || crate::kernel::proof::fact_reasoning::normalizes_context_free_leaf(&resolved)
            })
    }

    /// Select the admitted pointer, address or offset premise before projecting an undirected alias.
    /// Equal numeric operands can carry different declarations in each orientation.
    pub(in crate::kernel) fn consult_pointer_equality_premise(
        &self,
        proposition: &Proposition,
    ) -> Option<Proposition> {
        let Proposition::ConditionIs(stored, truth) = proposition else {
            return None;
        };
        let view = stored.operand_view();
        let numeric = view.pointer_addresses().is_some() || view.pointer_offsets().is_some();
        if !numeric && view.pointer_values().is_none() {
            return None;
        }
        let premise = self
            .condition_facts
            .stored_premise(stored, *truth)
            .or_else(|| {
                // A true full-pointer premise can supply its numeric equality.
                let sources = &self.equality_graph.admitted.pointer_address_sources;
                if !numeric || !truth || sources.is_empty() {
                    return None;
                }
                let source = sources
                    .get(stored)
                    .or_else(|| {
                        let mirrored = view.stored_field().pointer_equality()?.mirrored();
                        sources.get(&mirrored)
                    })?
                    .iter()
                    .next()?;
                Some(Proposition::condition_is(source.clone(), true))
            })?;
        record_implicit_consulted_premises(self, &premise);
        Some(premise)
    }

    fn proves_exact_unresolved(&self, proposition: &Proposition) -> bool {
        if solve_builtin_prop(proposition) {
            return true;
        }
        if !self
            .equality_graph
            .admitted
            .pointer_address_sources
            .is_empty()
            && self.consult_pointer_equality_premise(proposition).is_some()
        {
            return true;
        }
        if self.contains_assumed_exact(proposition) {
            record_implicit_consulted_premises(self, proposition);
            return true;
        }
        if let Some(holds) = crate::kernel::spec::checks_retained_sequence_comparison(
            proposition,
            true,
            |condition, truth| {
                self.proves_exact_unresolved(&Proposition::condition_is(condition.clone(), truth))
            },
        ) {
            return holds;
        }
        // Compound comparison identities select a held source, not a newly
        // manufactured alias. Exact membership stays separate.
        if !self.comparison_views.is_empty()
            && matches!(
                proposition,
                Proposition::ResourceContains { .. }
                    | Proposition::ResourceSeparate { .. }
                    | Proposition::Not(_)
                    | Proposition::And(_, _)
                    | Proposition::Or(_, _)
                    | Proposition::Implies(_, _)
                    | Proposition::ForAll { .. }
                    | Proposition::Exists { .. }
            )
            && let Some(source) = self
                .comparison_views
                .get(&observation_comparisons::PropositionKey::new(proposition))
                .and_then(|sources| sources.iter().next())
        {
            record_implicit_consulted_premises(self, source);
            return true;
        }
        false
    }

    /// Exact membership in the explicitly assumed fact set, without builtin
    /// solving or consulted-premise side effects. This is the indexed analogue
    /// of searching an ambient proposition slice for an atomic conjunct.
    pub(crate) fn contains_assumed_exact(&self, proposition: &Proposition) -> bool {
        match proposition {
            Proposition::ConditionIs(condition, value) => {
                self.condition_facts.stored_value(condition) == Some(*value)
                    || self.prop_facts.contains(proposition)
            }
            Proposition::And(left, right) => {
                self.contains_assumed_exact(left) && self.contains_assumed_exact(right)
            }
            Proposition::ResourceComposition(resources) => {
                self.resource_compositions.contains(resources)
            }
            Proposition::Not(body) => match body.as_ref() {
                Proposition::ConditionIs(condition, value) => {
                    self.condition_facts.stored_value(condition) == Some(!*value)
                }
                _ => self.prop_facts.contains(proposition),
            },
            _ => self.prop_facts.contains(proposition),
        }
    }

    /// Semantic availability through the shared scoped equality graph and
    /// indexed stated separation and exact native Integer observations.
    /// Exact membership remains separate for
    /// consulted premises and admission.
    /// This performs no unfolding, implication search, or state transport.
    pub(crate) fn contains_known(&self, proposition: &Proposition) -> bool {
        // An indexed conflict among checked scalar equalities makes this
        // scoped context impossible. Its semantic consequences need no new
        // search or materialized negation; exact membership stays unchanged.
        if self.equality_graph.has_scalar_constant_conflict() {
            return true;
        }
        // Logical structure is handled by the proof rule. Do not repeatedly
        // traverse a whole conjunction while its caller visits its leaves.
        if matches!(proposition, Proposition::And(..) | Proposition::Or(..)) {
            return self.prop_facts.contains(proposition);
        }
        if self.contains_assumed_exact(proposition) {
            return true;
        }
        if matches!(
            proposition,
            Proposition::ForAll { .. } | Proposition::Exists { .. } | Proposition::Implies(..)
        ) && self.contains_proposition_fact(proposition)
        {
            return true;
        }
        if let Some(holds) = crate::kernel::spec::checks_retained_sequence_comparison(
            proposition,
            true,
            |condition, value| {
                crate::kernel::machine_integer::comparison::closed_condition_value(
                    condition.producer_view(),
                ) == Some(value)
                    || self.knows_condition_or_stated_separation(condition, value)
            },
        ) {
            return holds;
        }
        match proposition {
            Proposition::MemoryReadDefined {
                memory,
                point,
                pointer,
                value_type,
                ..
            } => {
                // Reuse a typed validity fact for this exact view. The fact's
                // point remains distinct in exact membership and in proofs
                // that construct a fact at a specific footprint endpoint.
                // This lookup takes no alias or history steps.
                self.memory_read_defined_facts
                    .get(&(
                        crate::kernel::api::canonicalize_pointer_loads(pointer),
                        *value_type,
                    ))
                    .is_some_and(|facts| {
                        facts.contains_key(&Proposition::MemoryReadDefined {
                            at: None,
                            memory: memory.clone(),
                            point: point.clone(),
                            pointer: pointer.clone(),
                            value_type: *value_type,
                        })
                    })
            }
            Proposition::Equal(
                term_source_0 @ Term::ProgramValue(_),
                term_source_1 @ Term::ProgramValue(_),
            ) if let Some(ProgramValue::Pointer(left)) = term_source_0.program_value_native()
                && let Some(ProgramValue::Pointer(right)) =
                    term_source_1.program_value_native() =>
            {
                self.equality_graph
                    .admitted
                    .pointer_value_classes
                    .equal(left, right)
                    // Value equality compares the whole provenance, the
                    // allocation and the array object, and the address.
                    || (pointer_checks::origins_match(
                        pointer_checks::Origins::native(left),
                        pointer_checks::Origins::native(right),
                        self,
                    ) && self.pointers_known_equal(left.address(), right.address()))
            }
            Proposition::Equal(Term::Algebraic(a), Term::Algebraic(b)) => self
                .equality_graph
                .are_algebraic_equal(a.old_form(), b.old_form()),
            Proposition::Predicate { .. } => {
                self.equality_graph.knows_pointer_predicate(proposition)
                    || same_allocation_pointers(proposition)
                        .is_some_and(|(left, right)| self.knows_same_allocation(left, right))
            }
            Proposition::ConditionIs(condition, value)
                if condition.producer_view().constant().is_some() =>
            {
                self.exact_written_condition_value(condition) == Some(*value)
            }
            Proposition::ConditionIs(condition, value)
                if condition.operand_view().is_bool_value_form() =>
            {
                self.equality_graph
                    .knows_bool_value(condition.producer_view(), *value)
            }
            Proposition::ConditionIs(condition, value)
                if condition.producer_view().pointer_values().is_some() =>
            {
                self.decide(condition) == Some(*value)
            }
            Proposition::ConditionIs(condition, value) => {
                self.knows_condition_or_stated_separation(condition, *value)
            }
            Proposition::ResourceSeparate { .. } => self.states_memory_separation(proposition),
            Proposition::Not(body) => match body.as_ref() {
                Proposition::ConditionIs(condition, value)
                    if condition.producer_view().constant().is_some() =>
                {
                    self.exact_written_condition_value(condition) == Some(!*value)
                }
                Proposition::ConditionIs(condition, value)
                    if condition.producer_view().is_bool_value_form() =>
                {
                    self.equality_graph
                        .knows_bool_value(condition.producer_view(), !*value)
                }
                Proposition::ConditionIs(condition, value) => {
                    self.knows_condition_or_stated_separation(condition, !*value)
                }
                _ => false,
            },
            _ => false,
        }
    }

    /// Read the stated separation for these exact physical byte spans. This
    /// proves only separation, without transferring either range's authority.
    pub(crate) fn states_memory_separation(&self, proposition: &Proposition) -> bool {
        self.states_memory_separation_with_upkeep(proposition, true)
    }

    pub(crate) fn states_prepared_memory_separation(&self, proposition: &Proposition) -> bool {
        self.states_memory_separation_with_upkeep(proposition, false)
    }

    fn states_memory_separation_with_upkeep(
        &self,
        proposition: &Proposition,
        synchronize: bool,
    ) -> bool {
        let Proposition::ResourceSeparate { left, right } = proposition else {
            return false;
        };
        let (Resource::Memory(left_range), Resource::Memory(right_range)) =
            (left.as_ref(), right.as_ref())
        else {
            return false;
        };
        if self.resource_separation_conflicts_with_equalities(left, right) {
            return false;
        }
        let source = if synchronize {
            self.separated_address_classes.exact_spans(
                left_range,
                right_range,
                &self.equality_graph,
            )
        } else {
            self.separated_address_classes.prepared_exact_spans(
                left_range,
                right_range,
                &self.equality_graph,
            )
        };
        let Some(source) = source else {
            return false;
        };
        record_implicit_consulted_premises(self, &source);
        true
    }

    fn knows_overflow_in_equality_graph(
        &self,
        format: MachineIntegerType,
        operation: OverflowOperation,
        operands: [MachineOperandView<'_>; 2],
        value: bool,
    ) -> bool {
        if format != MachineIntegerType::Int32 || operation != OverflowOperation::Add {
            return false;
        }
        self.equality_graph
            .knows_int32_add_overflow_views(operands, value)
    }

    fn knows_condition_or_stated_separation(
        &self,
        field: &StoredConditionTerm,
        value: bool,
    ) -> bool {
        use crate::kernel::machine_integer::comparison::{
            native_comparison_from_integer_operands, written_integer_comparison,
        };
        let view = field.producer_view();
        if let Some((format, operation, operands)) = view.overflow() {
            return self.knows_overflow_in_equality_graph(format, operation, operands, value);
        }
        let sign_bit_known = |equivalents: Vec<StoredConditionTerm>| {
            equivalents.into_iter().any(|equivalent| {
                Self::without_sign_bit_rule(|| {
                    if let Some((op, operands)) =
                        written_integer_comparison(equivalent.producer_view())
                    {
                        self.equality_graph
                            .knows_integer_comparison(op, operands.each_ref(), value)
                    } else if let Some((format, relation, operands)) =
                        equivalent.written_comparison_operands()
                    {
                        self.equality_graph.knows_machine_comparison(
                            format,
                            relation,
                            operands.map(MachineOperandView::Old),
                            value,
                        )
                    } else if let Some(written) =
                        equivalent.is_pointer_equality().then_some(&equivalent)
                    {
                        self.equality_graph.knows_condition(written, value)
                    } else {
                        self.equality_graph
                            .knows_bool_value(equivalent.producer_view(), value)
                    }
                })
            })
        };
        if let Some((op, operands)) = written_integer_comparison(field.producer_view()) {
            if let Some(source) =
                self.observation_comparisons
                    .integer_source(op, operands.each_ref(), value)
            {
                record_implicit_consulted_premises(self, source);
                return true;
            }
            return self
                .equality_graph
                .knows_integer_comparison(op, operands.each_ref(), value)
                || sign_bit_known(self.integer_sign_bit_equivalents(op, operands.each_ref()))
                || native_comparison_from_integer_operands(op, operands.each_ref(), value)
                    .is_some_and(|view| {
                        let (read, truth) = view.retained_condition();
                        (truth != value
                            || written_integer_comparison(read.producer_view()).as_ref()
                                != Some(&(op, operands)))
                            && self.contains_known(&Proposition::condition_is(read, truth))
                    });
        }
        let knows_machine =
            |format: MachineIntegerType,
             relation: CompareRelation,
             operands @ [a, b]: [MachineOperandView<'_>; 2]| {
                if let Some(source) = self
                    .observation_comparisons
                    .machine_source(format, relation, operands, value)
                {
                    record_implicit_consulted_premises(self, source);
                    return true;
                }
                let known = |relation, operands| {
                    self.equality_graph
                        .knows_machine_comparison(format, relation, operands, value)
                };
                known(relation, [a, b])
                // An order fact over a widening may be indexed in the opposite direction.
                || (matches!(format, MachineIntegerType::Int32 | MachineIntegerType::UInt32)
                    && relation != CompareRelation::Equal
                    && known(relation.mirrored(), [b, a]))
                || sign_bit_known(self.sign_bit_equivalent_conditions(view))
                || (!value && self.indexed_address_separation(view))
            };
        if let Some((BitvectorComparisonOp::Compare(format, relation), operands)) =
            field.root().and_then(KernelTerm::machine_predicate_roots)
            && (operands.iter().any(|operand| operand.has_machine_folds())
                || (format == MachineIntegerType::Int32
                    && relation == CompareRelation::Equal
                    && value
                    && operands
                        .iter()
                        .any(|operand| matches!(operand.node(), KernelTermNode::Match(_)))))
        {
            return knows_machine(format, relation, operands.map(MachineOperandView::Shared));
        }
        if let Some((format, relation, operands)) = field.written_comparison_operands() {
            return knows_machine(format, relation, operands.map(MachineOperandView::Old));
        }
        if let Some(condition) = field.is_pointer_equality().then_some(field) {
            self.equality_graph.knows_condition(condition, value)
                || (!value && self.addresses_separated_by_class(condition))
        } else {
            self.equality_graph.knows_bool_value(view, value)
        }
    }

    pub(in crate::kernel) fn addresses_separated_by_class<'a>(
        &self,
        condition: impl Into<BooleanOperandView<'a>>,
    ) -> bool {
        let condition = condition.into();
        // Preserve the direct anchor lookup. Only an alias-dependent query
        // needs to register a condition application in the shared classes.
        if self.stated_pointer_disequality(condition) == Some(false) {
            return true;
        }
        self.indexed_address_separation(condition)
    }

    fn indexed_address_separation(&self, condition: BooleanOperandView<'_>) -> bool {
        let Some(source) = self.equality_graph.address_separation_source(condition) else {
            return false;
        };
        record_implicit_consulted_premises(self, &source);
        true
    }

    /// This context extended by `condition == value`, charged one unit of
    /// deterministic work: every fact a context is built from is charged
    /// once, so a caller that rebuilds a context from a growing list per
    /// item shows as quadratic work rather than hiding in wall time.
    pub fn assume_condition(self, condition: StoredConditionTerm, value: bool) -> Self {
        crate::instrumentation::record_deterministic_work(1);
        self.assume_condition_uncharged(condition, value)
    }

    /// Extend the context with a condition supplied by a shared-term producer.
    pub fn assume_condition_field(self, condition: StoredConditionTerm, value: bool) -> Self {
        crate::instrumentation::record_deterministic_work(1);
        self.assume_stored_condition(condition, value, None)
    }

    fn assume_condition_uncharged(self, condition: StoredConditionTerm, value: bool) -> Self {
        self.assume_stored_condition(condition, value, None)
    }

    fn assume_stored_condition(
        self,
        condition: StoredConditionTerm,
        value: bool,
        source: Option<std::sync::Arc<Proposition>>,
    ) -> Self {
        let known = self.condition_facts.stored_value(&condition);
        // Repeated facts can still file a closed Integer conditional's selected
        // comparison. A cold root of any other kind has no such written form.
        if known == Some(value) {
            let reading = crate::kernel::proof::fact_reasoning::closed_integer_if_comparison(
                condition.producer_view(),
            );
            return self.assume_selected_integer_comparison(reading, value);
        }
        let source = source.unwrap_or_else(|| {
            std::sync::Arc::new(Proposition::condition_is(condition.clone(), value))
        });
        let view = condition.producer_view();
        if let Some((format, operation, operands)) = view.overflow() {
            return self
                .assume_overflow_condition(source, value, known, format, operation, operands);
        }
        {
            let root = condition.operand_view().root();
            if matches!(
                root.node(),
                KernelTermNode::BoolLiteral(_)
                    | KernelTermNode::Variable(_)
                    | KernelTermNode::BoolEqual { .. }
                    | KernelTermNode::BoolIf { .. }
            ) {
                return self.assume_retained_boolean(source, None, value, known);
            }
            if let Some(call) = root.boolean_call_application() {
                return self.assume_retained_boolean(source, Some(call), value, known);
            }
        }
        if let Some((operator, operands)) =
            super::machine_integer::comparison::written_integer_comparison(
                condition.producer_view(),
            )
        {
            return self.assume_integer_comparison(source, operator, operands, value, known);
        }
        self.assume_condition_with_source(view, value, Some(source), known)
    }

    fn assume_overflow_condition(
        mut self,
        source: std::sync::Arc<Proposition>,
        value: bool,
        known: Option<bool>,
        format: MachineIntegerType,
        operation: OverflowOperation,
        operands: [MachineOperandView<'_>; 2],
    ) -> Self {
        let Proposition::ConditionIs(stored, _) = source.as_ref() else {
            unreachable!("overflow fact source");
        };
        let reduced = if known == Some(value) {
            None
        } else {
            self.reduce_by_decided_conditions(&source)
        };
        if !self.restates_known_condition(known, value) {
            crate::kernel::eval::check_canonical_at_creation(stored.producer_view(), value);
            #[cfg(test)]
            if crate::kernel::load_variable_fact_census::active() {
                crate::kernel::load_variable_fact_census::observe(&source);
            }
            self.check_assumed_condition_widths(stored, || {
                crate::kernel::overflow_variable_widths(format, operation, operands)
            });
            if let Some(Proposition::ConditionIs(resolved, truth)) =
                crate::kernel::eval::comparison_form(&source)
                && &resolved != stored
            {
                self = self.assume_stored_condition(resolved, truth, None);
            }
            if !self.restates_known_condition(self.condition_facts.stored_value(stored), value) {
                let key = overflow_condition_match_key(format, operation, operands);
                self.file_condition_source(&source);
                self.index_overflow_condition(stored, value, key, true);
                self.adjust_atomic_connection_fact(&source);
                self.content_fingerprint ^= Self::fingerprint(1, &(stored, value));
                self.admit_shared_exact_propagation(source);
            }
        }
        if let Some(reduced) = reduced {
            self = self.assume_proposition_uncharged(reduced);
        }
        self
    }

    fn index_overflow_condition(
        &mut self,
        stored: &StoredConditionTerm,
        value: bool,
        key: Option<crate::kernel::primitives::ConditionMatchKey>,
        entry_charged: bool,
    ) {
        self.adjust_condition_variable_index(stored, value, entry_charged);
        self.index_condition_observations(stored, value);
        self.index_condition_side_key(stored, value, key);
        self.equality_graph.add_condition(stored, value);
    }

    fn assume_integer_comparison(
        mut self,
        source: std::sync::Arc<Proposition>,
        operator: crate::kernel::IntegerComparisonOperator,
        operands: [crate::kernel::SharedIntegerTerm; 2],
        value: bool,
        known: Option<bool>,
    ) -> Self {
        let Proposition::ConditionIs(stored, _) = source.as_ref() else {
            unreachable!("Integer comparison source")
        };
        let view = stored.producer_view();
        let selected = crate::kernel::proof::fact_reasoning::closed_integer_if_comparison(view);
        let (sign_bit_equivalents, sign_cast_division) =
            self.signedness_readings(view, known != Some(value));
        let reduced = self.reduce_by_decided_conditions(&source);
        if !self.restates_known_condition(known, value) {
            crate::kernel::eval::check_canonical_at_creation(view, value);
            #[cfg(test)]
            if crate::kernel::load_variable_fact_census::active() {
                crate::kernel::load_variable_fact_census::observe(&source);
            }
            if let Some(Proposition::ConditionIs(resolved, truth)) =
                crate::kernel::eval::comparison_form(&source)
                && !resolved.operand_view().syntax_equal(view)
            {
                self = self.assume_stored_condition(resolved, truth, None);
            }
            self = self.assume_integer_operation_bound(view, value);
            if !self.restates_known_condition(self.condition_facts.stored_value(stored), value) {
                self.file_condition_source(&source);
                self.index_integer_order_bound(stored, value, &source);
                self.index_integer_comparison(
                    stored,
                    value,
                    &source,
                    operator,
                    operands.each_ref(),
                    true,
                );
                self.adjust_exact_constant_equality(stored, value);
                self.adjust_atomic_connection_fact(&source);
                self.content_fingerprint ^= Self::fingerprint(1, &(stored, value));
                self.admit_shared_exact_propagation(source.clone());
            }
        }
        self = self.assume_selected_integer_comparison(selected, value);
        self = self.file_signedness_readings(view, value, sign_bit_equivalents, sign_cast_division);
        if let Some(reduced) = reduced {
            self = self.assume_proposition_uncharged(reduced);
        }
        self
    }

    fn index_integer_order_bound(
        &mut self,
        stored: &StoredConditionTerm,
        value: bool,
        source: &Proposition,
    ) {
        self.checked_order_bounds.adjust(stored, value);
        self.order_facts_by_lower.adjust(stored, value);
        self.signed_variable_chains
            .adjust(stored.producer_view(), value);
        if let Some(order) = retained_order_bounds::order_view(stored.producer_view(), value) {
            self.file_order_bound_view(order, source);
        }
    }

    fn index_integer_comparison(
        &mut self,
        stored: &StoredConditionTerm,
        value: bool,
        source: &Proposition,
        operator: crate::kernel::IntegerComparisonOperator,
        operands: [&SharedIntegerTerm; 2],
        entry_charged: bool,
    ) {
        self.adjust_bitvector64_equality(stored, value, source);
        self.index_pointer_alignment(stored, value);
        self.adjust_condition_variable_index(stored, value, entry_charged);
        self.adjust_scalar_evidence_input(stored, value, Some(source));

        if retained_order_bounds::order_view(stored.producer_view(), value)
            .is_some_and(|order| order.format == MachineIntegerType::Int32)
        {
            self.order_condition_facts = self
                .order_condition_facts
                .with_inserted(stored.clone(), value);
        }
        self.index_condition_observations(stored, value);
        self.equality_graph
            .add_integer_comparison(operator, operands, value);
    }

    fn assume_retained_boolean(
        mut self,
        source: std::sync::Arc<Proposition>,
        call: Option<SharedPureApplication>,
        value: bool,
        known: Option<bool>,
    ) -> Self {
        let Proposition::ConditionIs(stored, _) = source.as_ref() else {
            unreachable!("Boolean fact")
        };
        let view = stored.producer_view();
        let reduced = self.reduce_by_decided_conditions(&source);
        if !self.restates_known_condition(known, value) {
            if call.is_none() {
                crate::kernel::eval::check_canonical_at_creation(view, value);
            }
            #[cfg(test)]
            if crate::kernel::load_variable_fact_census::active() {
                crate::kernel::load_variable_fact_census::observe(&source);
            }
            // Read-over-write can change a call argument and file a second fact.
            if let Some(Proposition::ConditionIs(resolved, truth)) =
                crate::kernel::eval::comparison_form(&source)
                && let Proposition::ConditionIs(original, _) = source.as_ref()
                && !resolved
                    .operand_view()
                    .syntax_equal(original.operand_view())
            {
                self = self.assume_stored_condition(resolved, truth, None);
            }
            if !self.restates_known_condition(self.condition_facts.stored_value(stored), value) {
                self.file_condition_source(&source);
                self.adjust_atomic_connection_fact(&source);
                let connective = call.is_none();
                self.index_retained_boolean(stored, call, value);
                if connective {
                    self.admit_bool_binder_truths(view);
                }
                self.content_fingerprint ^= Self::fingerprint(1, &(stored, value));
                self.admit_shared_exact_propagation(source);
            }
        }
        if let Some(reduced) = reduced {
            self = self.assume_proposition_uncharged(reduced);
        }
        self
    }

    fn index_retained_boolean(
        &mut self,
        stored: &StoredConditionTerm,
        call: Option<SharedPureApplication>,
        value: bool,
    ) {
        self.contradictions.adjust(stored, value);
        // A stated literal carries its exact polarity, even on an impossible
        // path. It supplies no binder or scalar equality to the e-graph.
        if stored.producer_view().constant().is_some() {
            return;
        }
        if let Some(call) = call {
            self.equality_graph.add_bool_call(&call, value);
        } else {
            let mut variables = BTreeSet::new();
            let deferred =
                super::reasoning::variable_collection::collect_stored_condition_index_variables(
                    stored,
                    &mut variables,
                );
            self.file_condition_variables(
                WrittenConditionKey(stored.clone()),
                variables,
                value,
                deferred,
            );
            self.adjust_bool_equation_partners(stored, value);
            self.equality_graph
                .add_bool_connective(stored.producer_view(), value);
        }
    }

    fn assume_condition_with_source(
        self,
        view: BooleanOperandView<'_>,
        value: bool,
        mut source: Option<std::sync::Arc<Proposition>>,
        known: Option<bool>,
    ) -> Self {
        let (decided, reduced) = if known == Some(value) {
            (None, None)
        } else {
            let proposition = source.get_or_insert_with(|| {
                std::sync::Arc::new(Proposition::condition_is(view.stored_field(), value))
            });
            let decided = if value && let Some([left, right]) = view.written_algebraic_equality() {
                decided_algebraic_if(&Proposition::Equal(
                    Term::Algebraic(left.clone().into()),
                    Term::Algebraic(right.clone().into()),
                ))
            } else {
                None
            };
            (decided, self.reduce_by_decided_conditions(proposition))
        };
        let (sign_bit_equivalents, sign_cast_division) =
            self.signedness_readings(view, known != Some(value));
        // A constructor-selected match gives the same bound on its
        // payload. File that bound for overflow checks when admitting the
        // specialized premise, keeping the written comparison as a fact.
        let match_order = if known.is_none()
            && let Some((MachineIntegerType::Int32, relation, operands)) = view.comparison()
            && relation != CompareRelation::Equal
        {
            crate::kernel::proof::fact_reasoning::reduce_known_int32_match_comparison(
                relation, operands,
            )
        } else {
            None
        };
        let closed_if = crate::kernel::proof::fact_reasoning::closed_integer_if_comparison(view);
        let mut next = self
            .assume_condition_once_shared(view, value, source)
            .assume_selected_integer_comparison(closed_if, value);
        if let Some(reading) = match_order {
            let source = std::sync::Arc::new(Proposition::condition_is(reading.clone(), value));
            next = next.assume_condition_once_shared(reading.producer_view(), value, Some(source));
        }
        next = next.file_signedness_readings(view, value, sign_bit_equivalents, sign_cast_division);
        if let Some((condition, value, selected)) = decided {
            next = next.assume_decided_algebraic_if(condition, value, selected);
        }
        if let Some(reduced) = reduced {
            next = next.assume_proposition_uncharged(reduced);
        }
        next
    }

    // Compute narrow sign-bit equivalents against the incoming context. Rule C
    // checks quotient and remainder signs after the written premise is filed.
    fn signedness_readings(
        &self,
        view: BooleanOperandView<'_>,
        fresh: bool,
    ) -> (Vec<StoredConditionTerm>, bool) {
        if !fresh {
            return (Vec::new(), false);
        }
        let equivalents = if view.names_narrow_signedness_cast() || view.names_sign_cast32() {
            self.sign_bit_equivalent_conditions(view)
        } else {
            Vec::new()
        };
        (equivalents, view.names_sign_cast_division())
    }

    fn file_signedness_readings(
        mut self,
        view: BooleanOperandView<'_>,
        value: bool,
        equivalents: Vec<StoredConditionTerm>,
        sign_cast_division: bool,
    ) -> Self {
        if !equivalents.is_empty() {
            self = Self::without_sign_bit_rule(|| {
                equivalents
                    .into_iter()
                    .filter(|reading| reading.producer_view().constant().is_none())
                    .fold(self, |next, reading| {
                        next.file_signedness_reading(reading, value)
                    })
            });
        }
        if sign_cast_division
            && let Some(reading) = self.sign_cast_division_equivalent(view)
            && !reading.producer_view().syntax_equal(view)
        {
            self = self.file_signedness_reading(reading, value);
        }
        self
    }

    fn file_signedness_reading(self, reading: StoredConditionTerm, value: bool) -> Self {
        if let Some(written) = reading.is_pointer_equality().then_some(&reading) {
            self.assume_condition_once_shared(written.operand_view(), value, None)
        } else {
            self.assume_selected_integer_comparison(Some(reading), value)
        }
    }

    fn assume_integer_operation_bound(
        mut self,
        condition: BooleanOperandView<'_>,
        value: bool,
    ) -> Self {
        // Ordinary exact observations retain their written source and shared
        // comparison indexes. The operation bridge still handles an in-range
        // machine `+` or `-`: an Integer
        // comparison whose side is the exact value of such an operation,
        // `to_integer(a) <= 4294967295 - to_integer(b)` on `uint32`, holds
        // exactly when the native comparison of the operation does
        // (`a <= 4294967295u32 - b`), once the operation's result lies in
        // its type. A range bound the operands' types do not already imply
        // must be a fact here (`IntegerOperationRangeBound`). At most two
        // sides and two bounds of three spellings each are looked up.
        if let Some((view, bounds)) =
            (super::machine_integer::comparison::native_comparison_view(condition, value).is_none()
                && !super::machine_integer::modular::has_word_equality_projection(condition, value))
            .then(|| {
                super::machine_integer::comparison::comparison_view_through_integer_operations(
                    condition, value,
                )
            })
            .flatten()
            && bounds
                .iter()
                .all(|bound| self.knows_operation_range_bound(bound))
        {
            self = self.assume_stored_condition(view.integer_condition(), true, None);
        }
        self
    }

    fn assume_selected_integer_comparison(
        mut self,
        reading: Option<StoredConditionTerm>,
        value: bool,
    ) -> Self {
        let Some(reading) = reading else {
            return self;
        };
        if self.restates_known_condition(self.condition_facts.stored_value(&reading), value) {
            return self;
        }
        let source = std::sync::Arc::new(Proposition::condition_is(reading.clone(), value));
        self.assume_stored_condition(reading, value, Some(source))
    }

    /// A repeated assumption is either redundant or immediately contradictory.
    /// Keep the first condition entry and all its indexes. Record contradiction
    /// as an ordinary false proposition, so retained premises and reconstruction
    /// preserve it without needing a hidden flag or an index rebuild. The
    /// proposition set is distinct from the condition map: even a prior
    /// `false == false` fact must not be replaced to record falsehood.
    fn restates_condition(&mut self, condition: BooleanOperandView<'_>, value: bool) -> bool {
        let known = match condition {
            BooleanOperandView::Shared(_) => {
                self.condition_facts.stored_value(&condition.stored_field())
            }
        };
        self.restates_known_condition(known, value)
    }

    fn restates_known_condition(&mut self, known: Option<bool>, value: bool) -> bool {
        let Some(known) = known else {
            return false;
        };
        if known != value {
            self.insert_proposition_fact(Proposition::condition_is(
                crate::kernel::StoredConditionTerm::constant(false),
                true,
            ));
        }
        true
    }

    fn check_assumed_condition_widths(
        &mut self,
        condition: &dyn std::fmt::Debug,
        read_widths: impl FnOnce() -> Result<
            Vec<(Variable, crate::kernel::CarrierWidth)>,
            crate::kernel::WidthMismatch,
        >,
    ) {
        crate::kernel::debug_assert_widths(
            "an assumed condition",
            || {
                let used = match read_widths() {
                    Ok(used) => used,
                    Err(mismatch) => return Some(mismatch),
                };
                // A quantifier's bound variable must be opened before admission.
                if let Some((variable, _)) = used.iter().find(|(variable, _)| variable.is_bound()) {
                    panic!(
                        "an assumed condition mentions the bound variable {variable:?}: {condition:?}"
                    );
                }
                let widths = &mut self.variable_widths;
                used.into_iter()
                    .find_map(|(variable, width)| match widths.get(&variable) {
                        Some(&first) if first != width => {
                            Some(crate::kernel::variable_conflict(first, width))
                        }
                        Some(_) => None,
                        None => {
                            widths.insert(variable, width);
                            None
                        }
                    })
            },
            condition,
        );
    }

    fn assume_condition_once_shared(
        mut self,
        condition: BooleanOperandView<'_>,
        value: bool,
        source: Option<std::sync::Arc<Proposition>>,
    ) -> Self {
        // Proof branches frequently restate a path fact (for example while
        // lowering the consequent of an implication). Preserve the shared
        // persistent view on that idempotent insertion: `Arc::make_mut`
        // would otherwise clone the complete fact map and every derived
        // index before discovering that nothing changed.
        if self.restates_condition(condition, value) {
            return self;
        }
        crate::kernel::eval::check_canonical_at_creation(condition, value);
        let proposition = source.unwrap_or_else(|| {
            std::sync::Arc::new(Proposition::condition_is(condition.stored_field(), value))
        });
        #[cfg(test)]
        if crate::kernel::load_variable_fact_census::active() {
            crate::kernel::load_variable_fact_census::observe(&proposition);
        }
        let retained = condition.stored_field();
        // An opaque match and a literal contribute no variable widths,
        // additions or cast carriers. Only unsigned upper bounds can publish
        // the additional signed range projection below.
        let comparison = if condition
            .comparison()
            .is_some_and(|(format, relation, operands)| {
                is_opaque_machine_match_comparison(format, relation, operands)
                    || is_unsigned_match_bound_without_signed_range(
                        format, relation, operands, value,
                    )
            }) {
            None
        } else {
            retained.written_comparison_operands()
        };
        let matches_written = |field: &StoredConditionTerm| field.matches_written_field(&retained);
        self.check_assumed_condition_widths(&condition, || {
            if let Some((format, relation, operands)) = comparison {
                crate::kernel::comparison_variable_widths(format, relation, operands)
            } else {
                Ok(Vec::new())
            }
        });
        if let Some((
            format @ (MachineIntegerType::Int32 | MachineIntegerType::UInt32),
            CompareRelation::Equal,
            [left, right],
        )) = comparison
        {
            if let Some((left, right)) = bitvector_equality_after_additive_cancellation(left, right)
            {
                self = self.assume_stored_condition(
                    StoredConditionTerm::machine_compare(
                        format,
                        CompareRelation::Equal,
                        left,
                        right,
                    ),
                    value,
                    None,
                );
            }
            // A narrowing already bounded inside its range also files the
            // conversion's identity with its carrier.
            if value {
                for side in [left, right] {
                    if matches!(
                        side,
                        OldMachineTerm::Cast {
                            spelling: MachineCastSpelling::Generic,
                            ..
                        }
                    ) && let Some(carrier) = self.narrowed_cast_carrier(side)
                    {
                        let identity = StoredConditionTerm::int32_equal(side.clone(), carrier);
                        if !matches_written(&identity) {
                            self = self.assume_stored_condition(identity, true, None);
                        }
                    }
                }
            }
        }
        // A fact that reads a stored cell also files its form over the value
        // stored there (the read-over-write authority,
        // `eval::read_over_write_value`), as a narrowing above files its
        // carrier: one bounded rewrite of this fact, nothing else visited.
        if let Some(Proposition::ConditionIs(resolved, resolved_value)) =
            crate::kernel::eval::comparison_form(&proposition)
            && !matches_written(&resolved)
        {
            self = self.assume_stored_condition(resolved, resolved_value, None);
        }
        // The graph derives a same-block comparison's offset view. Do not
        // publish it as an independent premise: it holds only in contexts that
        // hold the original pointer comparison.
        // An unsigned upper bound below the sign bit, the `uint32` order
        // `x <u c` with `c <= 2^31`, holds exactly when the signed pair
        // `0 <= x` and `x < c` does, so the pair is filed beside it, with the
        // source's strictness: every reader of signed order facts on `x`
        // (interval, index range, and element-membership rules) then sees
        // the range the unsigned test established, through the same indexes
        // it reads for a signed test. Two facts per bound, both on the
        // bounded term itself.
        //
        // A sixty-four-bit `x <u c` with `c <= 2^31` files the same pair on
        // the low word `(uint32)x`, which is `x` itself, and the sign-bit
        // bound `x <=u INT_MAX` that checked range projection asks for by key.
        if let Some((format, relation, operands)) = comparison
            && let Some((term, bound, strict)) =
                condition_reasoning::unsigned_upper_bound_below_sign_bit(
                    format, relation, operands, value,
                )
        {
            let term = term.clone();
            if format == MachineIntegerType::UInt64 {
                let sign_bit_clear = StoredConditionTerm::uint64_less_equal(
                    term.clone(),
                    OldMachineTerm::uint64_constant(i32::MAX as u64),
                );
                if !matches_written(&sign_bit_clear) {
                    self = self.assume_stored_condition(sign_bit_clear, true, None);
                }
                self = self.assume_unsigned_word_range(
                    OldMachineTerm::uint32_from_64(term),
                    bound,
                    strict,
                );
            } else {
                self = self.assume_unsigned_word_range(term, bound, strict);
            }
        }
        // Arithmetic domains stay as ordinary bounds. Overflow queries read
        // those bounds directly; do not publish a second opaque fact here.
        // Filing derived facts above can itself establish this condition.
        // Apply the same monotone rule before committing the original entry.
        if self.restates_condition(condition, value) {
            return self;
        }
        let stored = self.file_condition_source(&proposition);
        self.adjust_signed_order_bound(stored, value);
        self.adjust_null_pointer_offset(stored, value);
        self.index_pointer_alignment(stored, value);
        self.adjust_address_base_alias(stored, value);
        self.adjust_pointer_offset_alias(stored, value);
        self.adjust_int32_graph_equality(stored, value);
        self.adjust_uint64_graph_equality(stored.producer_view(), value);
        self.adjust_algebraic_graph_equality(&proposition);
        if value
            && (condition.pointer_addresses().is_some() || condition.pointer_values().is_some())
        {
            self.composition_object_resources
                .advance_memory_equalities(&self);
        }
        self.adjust_scalar_evidence_input(stored, value, Some(&proposition));
        self.adjust_bitvector64_equality(stored, value, &proposition);
        self.adjust_exact_constant_equality(stored, value);

        self.adjust_condition_match_indexes(condition, value, &proposition);
        self.equality_graph.add_condition(stored, value);
        self.content_fingerprint ^= Self::fingerprint(1, &(stored, value));
        self.admit_shared_exact_propagation(proposition);
        self
    }

    fn file_condition_source<'a>(
        &mut self,
        proposition: &'a std::sync::Arc<Proposition>,
    ) -> &'a StoredConditionTerm {
        self.execution_variable_ceiling
            .file_proposition(proposition);
        let Proposition::ConditionIs(stored, value) = proposition.as_ref() else {
            unreachable!("condition fact source");
        };
        self.condition_facts = self.condition_facts.with_inserted(stored.clone(), *value);
        self.execution_fact_projection.insert(
            ContextFactKey::for_proposition(proposition),
            std::sync::Arc::new(ExecutionPureFact::from_shared(proposition.clone())),
        );
        self.adjust_pointer_class_fact(proposition);
        self.adjust_memory_load_condition_index(stored);
        self.adjust_stated_proposition_index(proposition);
        stored
    }

    /// Admit, for each binder directly under a `Bool` value's conditionals
    /// and equalities, its own filed truth into the e-graph, where an L-Eq
    /// merge can carry it. One indexed lookup per binder of the value.
    fn admit_bool_binder_truths(&mut self, view: crate::kernel::BooleanOperandView<'_>) {
        view.for_each_dependency_leaf(|leaf| {
            if leaf.variable().is_some()
                && let Some(truth) = self.condition_facts.stored_value(&leaf.stored_field())
            {
                self.equality_graph.add_bool_connective(leaf, truth);
            }
        });
    }

    /// Files the range of the typed signed reading established by an unsigned
    /// bound below the sign bit: `0 <= signed(term)`, and
    /// `signed(term) < bound + 1` (strict source) or `signed(term) <= bound`.
    fn assume_unsigned_word_range(
        mut self,
        term: OldMachineTerm,
        bound: u32,
        strict: bool,
    ) -> Self {
        let term = condition_reasoning::signed_uint32_term(term);
        self = self.assume_stored_condition(
            StoredConditionTerm::signed_less_equal(OldMachineTerm::constant(0), term.clone()),
            true,
            None,
        );
        // A bound of `INT_MAX` says nothing every signed word does not.
        if bound == i32::MAX as u32 {
            self
        } else if strict {
            self.assume_stored_condition(
                StoredConditionTerm::signed_less_than(term, OldMachineTerm::constant(bound + 1)),
                true,
                None,
            )
        } else {
            self.assume_stored_condition(
                StoredConditionTerm::signed_less_equal(term, OldMachineTerm::constant(bound)),
                true,
                None,
            )
        }
    }

    /// This context extended by `proposition`, charged one unit of
    /// deterministic work (see [`Self::assume_condition`]).
    /// At least the greatest execution-range variable any of these facts
    /// mentions; see `ExecutionVariableCeiling`.
    pub(in crate::kernel) fn execution_variable_ceiling(&self) -> Option<Variable> {
        self.execution_variable_ceiling.get()
    }

    /// Share the admitted syntax with the store and with execution publication.
    pub(crate) fn assume_shared_proposition(
        mut self,
        proposition: std::sync::Arc<Proposition>,
    ) -> Self {
        crate::instrumentation::record_deterministic_work(1);
        if let Proposition::ConditionIs(condition, value) = proposition.as_ref() {
            return self.assume_stored_condition(condition.clone(), *value, Some(proposition));
        }
        if let Proposition::Not(body) = proposition.as_ref() {
            if let Proposition::ConditionIs(condition, value) = body.as_ref() {
                return self.assume_stored_condition(condition.clone(), !*value, None);
            }
            self.insert_shared_proposition_fact(proposition);
            return self;
        }
        if matches!(proposition.as_ref(), Proposition::And(..)) {
            return self.assume_proposition_uncharged(
                crate::kernel::clone_proposition_iteratively(&proposition),
            );
        }
        let decided = decided_algebraic_if(&proposition);
        let reduced = self.reduce_by_decided_conditions(&proposition);
        let native = self.shared_antecedent_reading(&proposition);
        self.insert_shared_proposition_fact(proposition);
        if let Some(native) = native {
            self.insert_proposition_fact(native);
        }
        if let Some((condition, value, selected)) = decided {
            self = self.assume_decided_algebraic_if(condition, value, selected);
        }
        if let Some(reduced) = reduced {
            self = self.assume_proposition_uncharged(reduced);
        }
        self
    }

    /// Indexed retrieval of an already retained exact syntax object. This is
    /// interning, not a proof query; opposite condition occurrences stay distinct.
    pub(crate) fn shared_assumed_proposition(
        &self,
        proposition: &Proposition,
    ) -> Option<std::sync::Arc<Proposition>> {
        let key = ContextFactKey::for_proposition(proposition);
        self.execution_fact_projection
            .get(&key)
            .filter(|fact| fact.proposition() == proposition)
            .map(|fact| fact.shared_proposition())
    }

    pub fn assume_proposition(self, proposition: Proposition) -> Self {
        crate::instrumentation::record_deterministic_work(1);
        self.assume_proposition_uncharged(proposition)
    }

    /// [`Self::assume_proposition`] without its charge, for a context build
    /// that is a known violation of the complexity contract
    /// (`docs/internals/verification-efficiency.md`) and whose charge would
    /// fail a scaling regression until its representation changes. Every
    /// caller names the violation it carries.
    pub(crate) fn assume_proposition_uncharged(mut self, proposition: Proposition) -> Self {
        match proposition {
            Proposition::ConditionIs(condition, value) => {
                self = self.assume_stored_condition(condition, value, None);
            }
            Proposition::And(left, right) => {
                self = self.assume_proposition_uncharged(*left);
                self = self.assume_proposition_uncharged(*right);
            }
            Proposition::Not(body) => match *body {
                Proposition::ConditionIs(condition, value) => {
                    self = self.assume_stored_condition(condition, !value, None);
                }
                body => {
                    self.insert_proposition_fact(Proposition::Not(Box::new(body)));
                }
            },
            proposition => {
                let decided = decided_algebraic_if(&proposition);
                let reduced = self.reduce_by_decided_conditions(&proposition);
                let native = self.shared_antecedent_reading(&proposition);
                self.insert_proposition_fact(proposition);
                if let Some(native) = native {
                    self.insert_proposition_fact(native);
                }
                if let Some((condition, value, selected)) = decided {
                    self = self.assume_decided_algebraic_if(condition, value, selected);
                }
                if let Some(reduced) = reduced {
                    self = self.assume_proposition_uncharged(reduced);
                }
            }
        }
        self
    }

    /// A quantified fact `forall k { A(k) implies B(k) }` whose antecedent
    /// compares the Integer value of an in-range machine `+` or `-`, such as
    /// `to_integer(k) < to_integer(len) + 1`, filed again with that
    /// comparison read through a shared machine operation. The two
    /// antecedents agree once each operation's result lies in its type, so a
    /// range bound the operand types do not imply must already be a fact, and
    /// it may not name the bound variable. Built-in checks that match a
    /// definition's quantified body fact exactly, such as assembling
    /// `cstr_at(p, len)`, then see what a specification stated with Integer
    /// arithmetic. The work is the antecedent's conjuncts, each one shape
    /// match and at most a few exact lookups.
    fn shared_antecedent_reading(&self, proposition: &Proposition) -> Option<Proposition> {
        let Proposition::ForAll {
            var,
            sort,
            body,
            name,
        } = proposition
        else {
            return None;
        };
        let Proposition::Implies(antecedent, consequent) = body.as_ref() else {
            return None;
        };
        let native = self.shared_conjunct_reading(antecedent, **var)?;
        Some(Proposition::ForAll {
            var: *var,
            sort: sort.clone(),
            body: Box::new(Proposition::Implies(Box::new(native), consequent.clone())),
            name: name.clone(),
        })
    }

    /// The native reading of each conjunct of `antecedent` that has one, or
    /// `None` when no conjunct changes.
    fn shared_conjunct_reading(
        &self,
        antecedent: &Proposition,
        var: Variable,
    ) -> Option<Proposition> {
        match antecedent {
            Proposition::And(left, right) => {
                let (native_left, native_right) = (
                    self.shared_conjunct_reading(left, var),
                    self.shared_conjunct_reading(right, var),
                );
                if native_left.is_none() && native_right.is_none() {
                    return None;
                }
                Some(Proposition::And(
                    Box::new(native_left.unwrap_or_else(|| left.as_ref().clone())),
                    Box::new(native_right.unwrap_or_else(|| right.as_ref().clone())),
                ))
            }
            Proposition::ConditionIs(condition, value) => {
                crate::instrumentation::record_deterministic_work(1);
                let (view, bounds) =
                    super::machine_integer::comparison::comparison_view_through_integer_operations(
                        condition.operand_view(),
                        *value,
                    )?;
                (bounds.iter().all(|bound| {
                        let facts = bound.stating_facts();
                        let mut variables = std::collections::BTreeSet::new();
                        for fact in &facts {
                            crate::kernel::reasoning::variable_collection::collect_proposition_capture_variables(
                                fact,
                                &mut variables,
                            );
                        }
                        !variables.contains(&var) && self.knows_operation_range_bound(bound)
                    }))
                .then(|| view.integer_proposition())
            }
            _ => None,
        }
    }

    /// What [`decided_algebraic_if`] found: the condition at its value and
    /// the remaining branch's equality, with that equality's field equalities
    /// when both sides apply one constructor, as constructor injectivity
    /// gives them.
    fn assume_decided_algebraic_if(
        mut self,
        condition: StoredConditionTerm,
        value: bool,
        selected: Proposition,
    ) -> Self {
        self.decided_algebraic_ifs = true;
        self = self.assume_stored_condition(condition, value, None);
        let fields = algebraic_constructor_field_equalities(&selected);
        self = self.assume_proposition_uncharged(selected);
        for field in fields.into_iter().flatten() {
            self = self.assume_proposition_uncharged(field);
        }
        self
    }

    /// `proposition` with each conditional whose condition an algebraic
    /// `if` equation decided here replaced by the branch it selects; `None`
    /// when no such equation was assumed or nothing changes. Only the
    /// proposition's own conditions are looked up.
    fn reduce_by_decided_conditions(&self, proposition: &Proposition) -> Option<Proposition> {
        if !self.decided_algebraic_ifs {
            return None;
        }
        let mut native = std::collections::HashMap::new();
        let mut logical = std::collections::HashMap::new();
        let mut machine_citations = ConditionFacts::default();
        for guard in
            crate::kernel::proof::term_rewrite::TermRewrite::conditional_guards(proposition)
        {
            if guard.producer_view().overflow().is_some() {
                if let Some(value) = self.exact_overflow_as_written(&guard) {
                    logical.insert(guard, value);
                }
            } else if guard.producer_view().comparison().is_some() {
                if let Some(value) = self.exact_written_condition_value(&guard) {
                    machine_citations = machine_citations.with_inserted(guard.clone(), value);
                    logical.insert(guard, value);
                }
            } else if let Some(written) = guard.is_pointer_equality().then_some(&guard) {
                if let Some(value) = self.exact_condition_value(written) {
                    native.insert(written.clone(), value);
                }
            } else if guard.producer_view().is_integer_comparison() {
                if let Some(value) = self.selected_stored_comparison_value(&guard) {
                    logical.insert(guard, value);
                }
            } else if let Some(value) = self.condition_facts.stored_value(&guard) {
                record_implicit_consulted_premises(
                    self,
                    &Proposition::condition_is(guard.clone(), value),
                );
                logical.insert(guard, value);
            }
        }
        if native.is_empty() && logical.is_empty() {
            return None;
        }
        let reduced =
            crate::kernel::proof::term_rewrite::TermRewrite::for_decided_guards(&native, &logical)
                .with_machine_citations(&machine_citations)
                .proposition(proposition);
        (&reduced != proposition).then_some(reduced)
    }

    pub fn pure_facts(&self) -> Vec<Proposition> {
        let mut facts = self
            .condition_facts
            .scan_stored_for_upkeep()
            .map(|(condition, value)| Proposition::condition_is(condition.clone(), *value))
            .collect::<Vec<_>>();
        facts.extend(self.prop_facts.scan_for_upkeep().cloned());
        facts
    }

    fn adjust_atomic_connection_fact(&mut self, proposition: &Proposition) {
        self.fact_admission.admit(proposition);
        // These scalar dependencies already live in the shared syntax index;
        // this fragment has no state, block, or algebraic dependencies.
        if let Proposition::ConditionIs(condition, _) = proposition
            && self.shared_condition_variables.contains(condition)
        {
            return;
        }
        let _timing =
            crate::instrumentation::OperationTiming::new("", "", "atomic dependency indexing");
        let all_keys =
            crate::kernel::reasoning::variable_collection::collect_atomic_connection_keys(
                proposition,
            );
        let mut keys = all_keys.clone();
        let mut covered_variables = 0;
        if let Proposition::ConditionIs(condition, _) = proposition
            && !condition
                .root()
                .is_some_and(|root| matches!(root.node(), KernelTermNode::Call { .. }))
        {
            let has_variables = all_keys
                .iter()
                .any(|key| matches!(key, AtomicConnectionKey::Variable(_)));
            let mut indexed_variables = BTreeSet::new();
            let deferred =
                super::reasoning::variable_collection::collect_stored_condition_index_variables(
                    condition,
                    &mut indexed_variables,
                );
            let covered = all_keys
                .iter()
                .filter_map(|key| match key {
                    AtomicConnectionKey::Variable(variable)
                        if !deferred && indexed_variables.contains(variable) =>
                    {
                        Some(*variable)
                    }
                    _ => None,
                })
                .collect::<BTreeSet<_>>();
            covered_variables = covered.len();
            keys.retain(|key| match key {
                AtomicConnectionKey::Variable(variable) => !covered.contains(variable),
                // SymbolicMemory state equations can define a load named by its address,
                // so retain their reverse address-block adjacency as well.
                // Scalar facts reuse their existing value-variable index.
                AtomicConnectionKey::Block(_) => !has_variables || covered.is_empty(),
            });
        }
        // Filing already charges the first entry. Existing scalar adjacency
        // covers its variables; charge only genuinely additional syntax keys.
        let extra_work = if covered_variables > 0 {
            keys.len()
        } else {
            keys.len().saturating_sub(1)
        };
        crate::instrumentation::record_deterministic_work(extra_work);
        let shared = SharedIndexFact::new(proposition.clone());
        if all_keys.is_empty() {
            self.atomic_ground_facts = self.atomic_ground_facts.with_value(shared.clone());
        }
        for key in keys {
            let mut bucket = self
                .atomic_connection_facts
                .get(&key)
                .cloned()
                .unwrap_or_default();
            let facts = if matches!(proposition, Proposition::ConditionIs(..)) {
                &mut bucket.conditions
            } else {
                &mut bucket.propositions
            };
            *facts = facts.with_value(shared.clone());
            if matches!(proposition, Proposition::Or(..)) {
                bucket.disjunctions = bucket.disjunctions.with_value(shared.clone());
            }
            self.atomic_connection_facts =
                if bucket.conditions.is_empty() && bucket.propositions.is_empty() {
                    self.atomic_connection_facts.without_key(&key)
                } else {
                    self.atomic_connection_facts.with_inserted(key, bucket)
                };
        }
        if matches!(proposition, Proposition::ForAll { .. }) {
            self.atomic_quantified_facts = self.atomic_quantified_facts.with_value(shared.clone());
            self.index_universal_equality(proposition);
            for key in UniversalConclusionKey::of(proposition) {
                crate::instrumentation::record_deterministic_work(1);
                let bucket = self
                    .universals_by_conclusion
                    .get(&key)
                    .cloned()
                    .unwrap_or_default();
                let bucket = bucket.with_value(shared.clone());
                self.universals_by_conclusion = if bucket.is_empty() {
                    self.universals_by_conclusion.without_key(&key)
                } else {
                    self.universals_by_conclusion.with_inserted(key, bucket)
                };
            }
        }
    }

    /// The universal facts whose conclusion takes the shape `key`, in
    /// `atomic_quantified_facts` order, so a `find` picks the fact a scan
    /// of every universal would.
    pub(in crate::kernel) fn universals_concluding(
        &self,
        key: UniversalConclusionKey,
    ) -> impl Iterator<Item = &Proposition> {
        crate::instrumentation::record_deterministic_work(1);
        self.universals_by_conclusion
            .get(&key)
            .into_iter()
            .flat_map(crate::persistent::PersistentSet::iter)
            .map(|fact| {
                crate::instrumentation::record_deterministic_work(1);
                fact.as_ref()
            })
    }

    /// The order `fact` was admitted in, when it is one of this context's
    /// facts. Planning orders its selections by it.
    pub(in crate::kernel) fn admission_ordinal(&self, fact: &Proposition) -> Option<u64> {
        self.fact_admission.ordinal(fact)
    }

    fn rebuild_atomic_connection_facts(&mut self) {
        self.atomic_connection_facts = crate::persistent::PersistentMap::default();
        self.atomic_ground_facts = crate::kernel::fact_collections::ScanSet::default();
        self.atomic_quantified_facts = crate::kernel::fact_collections::ScanSet::default();
        self.universals_by_conclusion = crate::persistent::PersistentMap::default();
        self.universal_equality_sources = Default::default();
        let conditions = self.condition_facts.clone();
        for (condition, value) in conditions.scan_stored_for_upkeep() {
            self.adjust_atomic_connection_fact(&Proposition::condition_is(
                condition.clone(),
                *value,
            ));
        }
        let propositions = self.prop_facts.clone();
        for proposition in propositions.scan_for_upkeep() {
            self.adjust_atomic_connection_fact(proposition);
        }
    }

    fn condition_variable_facts(
        &self,
        variable: Variable,
    ) -> impl Iterator<Item = (&StoredConditionTerm, bool)> {
        let mut shared = self
            .shared_condition_variables
            .facts(variable)
            .into_iter()
            .peekable();
        let mut native = self
            .condition_facts_by_variable
            .get(&variable)
            .into_iter()
            .flat_map(|facts| facts.iter())
            .map(|(fact, value)| (fact, *value))
            .peekable();
        // Preserve source order without materializing the ordinary native bucket.
        std::iter::from_fn(
            move || match (native.peek().copied(), shared.peek().copied()) {
                (Some((a, _)), Some((b, _))) if a <= b => {
                    if a == b {
                        shared.next();
                    }
                    native.next()
                }
                (Some(_), Some(_)) | (None, Some(_)) => shared.next(),
                (Some(_), None) => native.next(),
                (None, None) => None,
            },
        )
        .map(|(fact, value)| (&fact.0, value))
    }

    pub(in crate::kernel) fn has_condition_variable(&self, variable: Variable) -> bool {
        self.condition_facts_by_variable
            .get(&variable)
            .is_some_and(|facts| !facts.is_empty())
            || self
                .shared_condition_variables
                .witnesses(variable)
                .next()
                .is_some()
    }

    fn singleton_condition_variable(
        &self,
        variable: Variable,
    ) -> Option<(&StoredConditionTerm, bool)> {
        let mut witnesses = self
            .condition_facts_by_variable
            .get(&variable)
            .into_iter()
            .flat_map(|facts| facts.iter().take(2))
            .map(|(fact, value)| (fact, *value))
            .chain(self.shared_condition_variables.witnesses(variable));
        let (fact, value) = witnesses.next()?;
        witnesses
            .all(|next| next == (fact, value))
            .then_some((&fact.0, value))
    }

    pub(crate) fn atomic_facts_connected_to(
        &self,
        key: &AtomicConnectionKey,
        include_propositions: bool,
    ) -> (impl Iterator<Item = AtomicConnectedFact<'_>>, bool) {
        let variable = match key {
            AtomicConnectionKey::Variable(variable) => Some(*variable),
            AtomicConnectionKey::Block(_) => None,
        };
        let scalar = variable
            .into_iter()
            .flat_map(|variable| self.condition_variable_facts(variable))
            .map(|(condition, value)| AtomicConnectedFact::Condition(condition, value));
        let bucket = self.atomic_connection_facts.get(key);
        let has_propositions = bucket.is_some_and(|bucket| !bucket.propositions.is_empty());
        let conditions = bucket.map(|bucket| &bucket.conditions);
        let propositions = include_propositions
            .then(|| bucket.map(|bucket| &bucket.propositions))
            .flatten();
        (
            scalar.chain(
                conditions
                    .into_iter()
                    .chain(propositions)
                    .flat_map(crate::persistent::PersistentSet::iter)
                    .map(|fact| AtomicConnectedFact::Proposition(fact.as_ref())),
            ),
            has_propositions,
        )
    }

    /// Only stated disjunctions in this operand's existing dependency bucket.
    /// Logical projection does not visit unrelated scalar or predicate facts.
    pub(crate) fn disjunctions_connected_to(
        &self,
        key: &AtomicConnectionKey,
    ) -> impl Iterator<Item = &Proposition> {
        self.atomic_connection_facts
            .get(key)
            .into_iter()
            .flat_map(|bucket| bucket.disjunctions.iter())
            .map(SharedIndexFact::as_ref)
    }

    /// Constant-time cardinalities for a selection drawn from these fact sets.
    pub(crate) fn fact_counts(&self) -> (usize, usize) {
        (self.condition_facts.len(), self.prop_facts.len())
    }

    /// The atomic ground and universal facts, for the planner's premise
    /// search.
    pub(crate) fn atomic_general_facts(
        &self,
        permission: crate::SearchPermission,
    ) -> impl Iterator<Item = &Proposition> {
        self.atomic_ground_facts
            .scan_for_search(&permission)
            .chain(self.atomic_quantified_facts.scan_for_search(&permission))
            .map(SharedIndexFact::as_ref)
    }

    /// The condition facts of this context, in the index's own order.
    ///
    /// This is a read-only view for a planner outside the kernel: it names
    /// what is available without exposing the index that stores it.
    #[cfg(test)]
    pub(crate) fn condition_fact_pairs(
        &self,
        permission: crate::SearchPermission,
    ) -> impl Iterator<Item = (&StoredConditionTerm, bool)> {
        self.condition_facts
            .scan_stored_for_search(&permission)
            .map(|(condition, value)| (condition, *value))
    }

    /// Positive 32-bit word equations reachable through the variable, including
    /// state dependencies. Each premise retains its admitted producer.
    pub(crate) fn word32_equality_premises_mentioning_variable(
        &self,
        variable: Variable,
    ) -> Option<impl Iterator<Item = Proposition>> {
        Some(
            self.condition_facts_mentioning_variable(variable)?
                .filter(|(fact, value)| {
                    *value
                        && crate::kernel::machine_integer::comparison::structural_boolean_comparison_view(fact.producer_view()).is_some_and(|view| {
                            !view.negated && view.relation == CompareRelation::Equal && view.format.format().bits() == 32
                        })
                })
                .map(|(fact, _)| Proposition::condition_is(fact.clone(), true)),
        )
    }

    /// Read-only variable adjacency for smart premise planning. MemoryState
    /// facts are indexed once on demand; this is necessary because a fact
    /// can connect to the goal through a variable stored in its state,
    /// even when their written syntax shares no variable. The kernel still
    /// checks every retained premise and the resulting atomic evidence.
    pub fn condition_facts_mentioning_variable(
        &self,
        variable: Variable,
    ) -> Option<impl Iterator<Item = (&StoredConditionTerm, bool)>> {
        let state_index = if let Some(index) = self.state_condition_variables.get() {
            index
        } else {
            let _timing = crate::instrumentation::OperationTiming::new(
                "",
                "",
                "state condition premise indexing",
            );
            let mut index = self.state_condition_variable_base.clone();
            for (condition, value) in self.state_condition_variable_changes.iter() {
                if reasoning_interrupted() {
                    return None;
                }
                let mut variables = BTreeSet::new();
                super::reasoning::variable_collection::collect_boolean_bitvector_variables(
                    condition.0.producer_view(),
                    &mut variables,
                );
                for variable in variables {
                    crate::instrumentation::record_deterministic_work(1);
                    let facts = index.get(&variable).cloned().unwrap_or_default();
                    index = index
                        .with_inserted(variable, facts.with_inserted(condition.clone(), *value));
                }
            }
            if reasoning_interrupted() {
                return None;
            }
            let _ = self.state_condition_variables.set(index);
            self.state_condition_variables.get()?
        };
        Some(
            self.condition_variable_facts(variable).chain(
                state_index
                    .get(&variable)
                    .into_iter()
                    .flat_map(|facts| facts.iter())
                    .map(|(condition, value)| (&condition.0, *value)),
            ),
        )
    }

    /// The proposition facts of this context, in the index's own order.
    pub(crate) fn proposition_facts(
        &self,
        permission: crate::SearchPermission,
    ) -> impl Iterator<Item = &Proposition> {
        self.prop_facts.scan_for_search(&permission)
    }

    /// A bounded sample and the total cardinality, in condition-then-proposition
    /// index order. At most 32 facts are visited or cloned, regardless of the
    /// requested sizes. Entries shared by the prefix and suffix appear once.
    pub(crate) fn diagnostic_fact_sample(
        &self,
        first: usize,
        last: usize,
    ) -> (Vec<Proposition>, usize) {
        let facts = crate::kernel::fact_collections::diagnostic_sample(
            self.execution_fact_projection.values(),
            first,
            last,
        )
        .into_iter()
        .map(|fact| fact.proposition().clone())
        .collect();
        (facts, self.execution_fact_projection.len())
    }

    /// Answers whether a requirement is already stated in this context.
    /// Accepts explicit facts, conjunctions of them, and implications whose
    /// consequent is already stated. This query never selects a disjunction arm, instantiates a
    /// universal, or invents an existential witness.
    pub(crate) fn states_required_goal(&self, goal: &Proposition) -> bool {
        if let Proposition::And(left, right) = goal {
            return self.states_required_goal(left) && self.states_required_goal(right);
        }
        if let Proposition::Implies(_, consequent) = goal
            && self.states_required_goal(consequent)
        {
            // A proved conclusion also proves any guarded version of it.
            // This is needed when lowering has already discharged a generated
            // arithmetic guard in the surface spelling of a call requirement.
            return true;
        }
        // An exact stated fact can be checked by its existing membership key.
        // Only a miss needs the deferred identity index.
        if self.contains_assumed_exact(goal) {
            return true;
        }
        // Loads emitted from a callee contract may retain its entry state
        // while the caller's retained fact uses the registered load variable.
        // Canonicalize a condition leaf through the kernel's load naming law
        // before consulting the exact stated-fact index; this is not logical
        // search and does not apply to memory-loadable/resource predicates.
        let canonical = crate::kernel::canonical_condition_fact(goal);
        if canonical != *goal {
            return self.states_required_goal(&canonical);
        }
        if let Some(key) = crate::kernel::proof::proposition_identity_key(goal)
            && let Some(bucket) = self
                .stated_proposition_index()
                .and_then(|index| index.get(&key))
            && let Some(candidate) = bucket.iter().next()
        {
            // The key narrows the lookup to one identity bucket; retain the
            // relation as the final authority so future key representations
            // cannot silently broaden this query.
            return crate::kernel::proof::propositions_are_alpha_equal(candidate, goal);
        }
        false
    }

    /// One checked restriction: a context carrying exactly the named
    /// condition facts and proposition facts, with every derived index
    /// rebuilt from them.
    ///
    /// This is the only operation by which a planner outside the kernel
    /// narrows a context to a premise selection, so no caller reaches the
    /// private fact indexes or their rebuild hooks. The non-fact settings of
    /// `self` (transport and deferral flags) are preserved, because a
    /// restricted context must answer under the same regime as the context
    /// it was cut from.
    pub fn restricted_to_facts(
        &self,
        conditions: &[(StoredConditionTerm, bool)],
        propositions: &[Proposition],
    ) -> Self {
        self.restricted_to_stored_facts(conditions, propositions)
    }

    pub(crate) fn restricted_to_stored_facts(
        &self,
        conditions: &[(StoredConditionTerm, bool)],
        propositions: &[Proposition],
    ) -> Self {
        let _checking = crate::instrumentation::CheckingWorkScope::new(
            "restrict to selected facts",
            conditions.len().saturating_add(propositions.len()),
        );
        // Start from selected input, never withdraw inherited pointer sources.
        // Only retained typing metadata is consulted by selected load-variable key.
        let mut restricted = Self::new();
        restricted.reasoning_policy = self.reasoning_policy;
        restricted.fact_admission = self.fact_admission.clone();
        restricted.execution_variable_ceiling = self.execution_variable_ceiling.clone();
        restricted.variable_widths = self.variable_widths.clone();
        restricted
            .equality_graph
            .admitted
            .typed_pointer_read_definitions = self
            .equality_graph
            .admitted
            .typed_pointer_read_definitions
            .clone();
        for (stored, value) in conditions {
            let proposition =
                std::sync::Arc::new(Proposition::condition_is(stored.clone(), *value));
            restricted
                .execution_variable_ceiling
                .file_proposition(&proposition);
            restricted.condition_facts = restricted
                .condition_facts
                .with_inserted(stored.clone(), *value);
            restricted.execution_fact_projection.insert(
                ContextFactKey::for_proposition(&proposition),
                std::sync::Arc::new(ExecutionPureFact::from_shared(proposition)),
            );
        }
        // Condition support is replaced next. Reconstructing the inherited
        // graph here would reconstruct unselected ambient edges, then discard it.
        restricted.clear_proposition_facts();
        restricted.rebuild_signed_order_bounds();
        restricted.rebuild_null_pointer_offsets();
        restricted.rebuild_memory_load_condition_facts();
        restricted.rebuild_condition_match_indexes();
        for (condition, value) in conditions {
            restricted
                .admit_exact_propagation(Proposition::condition_is(condition.clone(), *value));
        }
        // File proposition edges and resource indexes only after their
        // condition graph is the selected one, never the inherited graph.
        for proposition in propositions {
            restricted.insert_proposition_fact(proposition.clone());
        }
        restricted.recompute_content_fingerprint();
        restricted
    }

    /// Ambient loadability facts for planner witness selection, charged per visit.
    /// Diagnostics use the block-keyed candidate view instead.
    pub(crate) fn memory_loadable_fact_propositions(
        &self,
        _permission: crate::SearchPermission,
    ) -> impl Iterator<Item = &Proposition> {
        self.memory_loadable_facts
            .values()
            .flat_map(|facts| facts.iter())
            .inspect(|_| crate::instrumentation::record_deterministic_work(1))
    }

    /// The disjunction facts of this context, in the index's own order, for
    /// a planner's case search.
    pub(crate) fn disjunction_fact_propositions(
        &self,
        permission: crate::SearchPermission,
    ) -> impl Iterator<Item = &Proposition> {
        self.disjunction_facts.scan_for_search(&permission)
    }

    /// Whether this context holds a disjunction fact.
    pub fn has_disjunction_facts(&self) -> bool {
        !self.disjunction_facts.is_empty()
    }

    /// Whether `proposition` is an exact proposition fact of this context.
    pub fn contains_proposition_fact(&self, proposition: &Proposition) -> bool {
        self.prop_facts.contains(proposition)
            || (!self.comparison_views.is_empty()
                && self
                    .comparison_views
                    .get(&observation_comparisons::PropositionKey::new(proposition))
                    .is_some())
            || matches!(proposition, Proposition::ConditionIs(field, truth)
                if self.observation_comparisons.stored_machine_source(field, *truth).is_some())
    }

    pub(super) fn includes(&self, required: &Self) -> bool {
        required
            .condition_facts
            .stored_explicit_input()
            .all(|(condition, value)| {
                self.contains_assumed_exact(&Proposition::condition_is(condition.clone(), *value))
            })
            && required
                .equality_graph
                .admitted
                .typed_pointer_read_definitions
                .iter()
                .all(|(variable, definitions)| {
                    self.equality_graph
                        .admitted
                        .typed_pointer_read_definitions
                        .get(variable)
                        .is_some_and(|held| {
                            definitions
                                .iter()
                                .all(|(key, value)| held.get(key) == Some(value))
                        })
                })
            && required
                .prop_facts
                .scan_explicit_input()
                .all(|proposition| self.contains_assumed_exact(proposition))
            && required
                .resource_compositions
                .scan_explicit_input()
                .all(|resources| self.resource_compositions.contains(resources))
    }
}

pub(crate) fn proposition_derivation(
    conclusion: &Proposition,
    rule: PropositionDerivationRule,
) -> PropositionDerivation {
    PropositionDerivation {
        conclusion: conclusion.clone(),
        rule,
    }
}

impl PropositionDerivation {
    /// Check this proof tree against an available context without searching for
    /// alternate proofs.
    #[inline(never)]
    pub fn check(&self, available: &PureFactContext) -> bool {
        let id_scope = PureFactContextIdScope::enter(available);
        match &self.rule {
            PropositionDerivationRule::ContextFree => solve_builtin_prop(&self.conclusion),
            PropositionDerivationRule::ContextualAtomic {
                premises,
                premises_id,
                extended_rules,
                evidence,
            } => {
                let premises = premises.context();
                (id_scope.id == *premises_id || available.includes(&premises))
                    && premises.checks_atomic_derivation(
                        &self.conclusion,
                        *extended_rules,
                        *premises_id,
                        evidence,
                    )
            }
            PropositionDerivationRule::Explosion { premises } => {
                let premises = premises.context();
                available.includes(&premises) && premises.is_inconsistent()
            }
            PropositionDerivationRule::And { left, right } => {
                let Proposition::And(expected_left, expected_right) = &self.conclusion else {
                    return false;
                };
                left.conclusion == **expected_left
                    && right.conclusion == **expected_right
                    && left.check(available)
                    && right.check(available)
            }
            PropositionDerivationRule::AlgebraicConstructorCongruence { fields } => {
                let Some(expected) = algebraic_constructor_field_equalities(&self.conclusion)
                else {
                    return false;
                };
                !expected.is_empty()
                    && derivations_match_propositions(fields, &expected)
                    && fields.iter().all(|proof| proof.check(available))
            }
            PropositionDerivationRule::AlgebraicConstructorInjectivity {
                source,
                field_index,
            } => {
                let Some(expected) = algebraic_constructor_field_equalities(source)
                    .and_then(|fields| fields.get(*field_index).cloned())
                else {
                    return false;
                };
                expected == self.conclusion && available.prop_facts.contains(source.as_ref())
            }
            PropositionDerivationRule::OrLeft(proof) => {
                let Proposition::Or(expected, _) = &self.conclusion else {
                    return false;
                };
                proof.conclusion == **expected && proof.check(available)
            }
            PropositionDerivationRule::OrRight(proof) => {
                let Proposition::Or(_, expected) = &self.conclusion else {
                    return false;
                };
                proof.conclusion == **expected && proof.check(available)
            }
            PropositionDerivationRule::DoubleNegation(proof) => {
                let Proposition::Not(body) = &self.conclusion else {
                    return false;
                };
                let Proposition::Not(expected) = body.as_ref() else {
                    return false;
                };
                proof.conclusion == **expected && proof.check(available)
            }
            PropositionDerivationRule::Implies { antecedent, body } => {
                let Proposition::Implies(expected_antecedent, expected_body) = &self.conclusion
                else {
                    return false;
                };
                antecedent.as_ref() == expected_antecedent.as_ref()
                    && body.conclusion == **expected_body
                    && body.check(
                        &available
                            .clone()
                            .assume_proposition(antecedent.as_ref().clone()),
                    )
            }
            PropositionDerivationRule::ImpliesFalseAntecedent(proof) => {
                let Proposition::Implies(expected_antecedent, _) = &self.conclusion else {
                    return false;
                };
                proof.conclusion == Proposition::Not(Box::new(expected_antecedent.as_ref().clone()))
                    && proof.check(available)
            }
            PropositionDerivationRule::ForAllBody { witness, proof } => {
                let Proposition::ForAll {
                    var, sort, body, ..
                } = &self.conclusion
                else {
                    return false;
                };
                !witness.is_bound()
                    && crate::kernel::quantifiers::rename_quantified_variable(
                        body, **var, *witness, sort,
                    )
                    .is_some_and(|opened| proof.conclusion == opened)
                    && proof
                        .context_premises()
                        .iter()
                        .all(|premise| !proposition_has_free_bitvector_variable(premise, *witness))
                    && proof.check(available)
            }
            PropositionDerivationRule::ExistsFromFact {
                source,
                witness,
                body,
            } => {
                let Proposition::Exists {
                    var,
                    sort,
                    body: expected_body,
                    ..
                } = &self.conclusion
                else {
                    return false;
                };
                let Proposition::Exists {
                    var: source_var,
                    sort: source_sort,
                    body: source_body,
                    ..
                } = source.as_ref()
                else {
                    return false;
                };
                if sort != source_sort
                    || !available.proves_exact(source)
                    || witness.is_bound()
                    || !crate::kernel::quantifiers::rename_quantified_variable(
                        expected_body,
                        **var,
                        *witness,
                        sort,
                    )
                    .is_some_and(|opened| body.conclusion == opened)
                {
                    return false;
                }
                let Some(renamed_source_body) =
                    crate::kernel::quantifiers::rename_quantified_variable(
                        source_body,
                        **source_var,
                        *witness,
                        sort,
                    )
                else {
                    return false;
                };
                let mut witness_available = available.clone();
                let mut conjuncts = Vec::new();
                collect_proposition_conjuncts(&renamed_source_body, &mut conjuncts);
                for conjunct in conjuncts {
                    witness_available = witness_available.assume_proposition(conjunct);
                }
                body.check(&witness_available)
            }
            PropositionDerivationRule::ExistsFromWitness { witness, body } => {
                let Proposition::Exists {
                    var,
                    body: expected_body,
                    ..
                } = &self.conclusion
                else {
                    return false;
                };
                let mut witness_variables = BTreeSet::new();
                collect_bitvector_variables(witness, &mut witness_variables);
                if witness_variables.contains(var) {
                    return false;
                }
                let instantiated =
                    substitute_bitvector_variable_in_proposition(expected_body, **var, witness);
                body.conclusion == instantiated && body.check(available)
            }
            PropositionDerivationRule::ForAllLoadableRange { source } => {
                available.proves_exact(source)
                    && available.checks_forall_loadable_range(&self.conclusion, source)
            }
            PropositionDerivationRule::FiniteForAll { instances } => {
                let mut expected = available.finite_forall_instantiations(&self.conclusion);
                !instances.is_empty()
                    && instances.iter().all(|proof| {
                        expected
                            .next()
                            .is_some_and(|conclusion| proof.conclusion == conclusion)
                            && proof.check(available)
                    })
                    && expected.next().is_none()
            }
            PropositionDerivationRule::SingletonSubstitution {
                variable,
                value,
                equality,
                body,
            } => {
                let variable_term = OldMachineTerm::var(*variable);
                let constant = signed_i64_bitvector_constant(*value);
                let Ok(expected) =
                    crate::kernel::reasoning::substitute_machine_constant_in_pure_proposition(
                        &self.conclusion,
                        *variable,
                        *value,
                    )
                else {
                    return false;
                };
                expected != self.conclusion
                    && body.conclusion == expected
                    && equality.checks(&variable_term, &constant, available)
                    && body.check(available)
            }
            PropositionDerivationRule::RefutedDisjunction { disjunction } => {
                let mut cases = Vec::new();
                collect_or_cases(disjunction, &mut cases);
                cases.len() >= 2
                    && available.contains_assumed_exact(disjunction)
                    && cases.iter().all(|case| {
                        available.contains_assumed_exact(&Proposition::Not(Box::new(case.clone())))
                    })
            }
            PropositionDerivationRule::DisjunctionCases { disjunction, cases } => {
                if !available.prop_facts.contains(disjunction.as_ref()) {
                    return false;
                }
                let mut expected_cases = Vec::new();
                collect_or_cases(disjunction, &mut expected_cases);
                if expected_cases.len() < 2 || cases.len() != expected_cases.len() {
                    return false;
                }
                cases.iter().zip(expected_cases).all(|(proof, case)| {
                    proof.conclusion == self.conclusion
                        && proof.check(&available.clone().assume_proposition(case))
                })
            }
        }
    }
}

/// Whether `term`'s arithmetic names a pointer address, the shape the
/// integer-to-pointer cast recovers a pointer from.
fn mentions_pointer_address(term: MachineOperandView<'_>) -> bool {
    let mut pending = vec![term];
    let mut seen = std::collections::HashSet::new();
    while let Some(term) = pending.pop() {
        match term {
            MachineOperandView::Old(term) => {
                if matches!(term, OldMachineTerm::IntegerAddress(..)) {
                    return true;
                }
                if let Some((_, left, right)) = term.as_binary() {
                    pending.extend([left, right].map(MachineOperandView::Old));
                } else if let Some((_, value)) = term.as_unary() {
                    pending.push(MachineOperandView::Old(value));
                }
            }
            MachineOperandView::Shared(root) => {
                if !seen.insert(root.id()) {
                    continue;
                }
                match root.node() {
                    KernelTermNode::IntegerAddress { .. } => return true,
                    KernelTermNode::MachineBinary { arguments, .. } => {
                        pending.extend(arguments.each_ref().map(MachineOperandView::Shared));
                    }
                    KernelTermNode::MachineUnary { operand, .. }
                    | KernelTermNode::MachineCast { operand, .. } => {
                        pending.push(MachineOperandView::Shared(operand))
                    }
                    _ => {
                        if let Some(term) = root.retained_machine_input() {
                            pending.push(MachineOperandView::Old(term));
                        }
                    }
                }
            }
        }
    }
    false
}

pub(crate) fn collect_proposition_conjuncts(
    proposition: &Proposition,
    into: &mut Vec<Proposition>,
) {
    match proposition {
        Proposition::And(left, right) => {
            collect_proposition_conjuncts(left, into);
            collect_proposition_conjuncts(right, into);
        }
        other => into.push(other.clone()),
    }
}

fn derivations_match_propositions(
    derivations: &[PropositionDerivation],
    propositions: &[Proposition],
) -> bool {
    derivations.len() == propositions.len()
        && derivations
            .iter()
            .zip(propositions)
            .all(|(derivation, proposition)| derivation.conclusion == *proposition)
}

fn relative_range_offset(value: &OldMachineTerm, origin: &OldMachineTerm) -> OldMachineTerm {
    match (value, origin) {
        (
            binary_term!(Int32, Subtract, value, value_origin),
            binary_term!(Int32, Subtract, origin, origin_origin),
        ) if value_origin == origin_origin => {
            OldMachineTerm::subtract(value.as_ref().clone(), origin.as_ref().clone())
        }
        _ => OldMachineTerm::subtract(value.clone(), origin.clone()),
    }
}

fn signed_int_min_term() -> OldMachineTerm {
    OldMachineTerm::constant(i32::MIN as u32)
}

fn signed_int_max_term() -> OldMachineTerm {
    OldMachineTerm::constant(i32::MAX as u32)
}

fn range_intervals_cover_target(target: &MemoryRange, mut intervals: Vec<(i64, i64)>) -> bool {
    let Some(target_start) = target.signed_constant_start() else {
        return false;
    };
    let Some(target_end) = target.signed_constant_end() else {
        return false;
    };
    if target_end <= target_start {
        return true;
    }

    intervals.sort_unstable();
    let mut covered_until = target_start;
    for (start, end) in intervals {
        let start = start.max(target_start);
        let end = end.min(target_end);
        if end <= covered_until {
            continue;
        }
        if start > covered_until {
            return false;
        }
        covered_until = end;
        if covered_until >= target_end {
            return true;
        }
    }
    false
}

// Called only by memory_ranges_proven_equal after its wide-range branch.
fn memory_range_length_term(range: &MemoryRange) -> OldMachineTerm {
    match range.end() {
        binary_term!(Int32, Add, base, length) if base.as_ref() == range.start() => {
            length.as_ref().clone()
        }
        binary_term!(Int32, Add, length, base) if base.as_ref() == range.start() => {
            length.as_ref().clone()
        }
        end => OldMachineTerm::subtract(end.clone(), range.start().clone()),
    }
}

/// Whether every cell of `range` is a cell of `parent`, for a caller with no
/// fact context. See [`memory_range_shallowly_contained_with_facts`].
pub(in crate::kernel) fn memory_range_shallowly_contained(
    range: &MemoryRange,
    parent: &MemoryRange,
) -> bool {
    memory_range_contained_by_exact_arithmetic(range, parent, None)
}

/// [`memory_range_shallowly_contained`] for a caller that holds a fact context.
///
/// This is `memory_range_covers`'s structural arm, so it gates every `owns` and
/// `views` entailment, contract-effect coverage and `free` span. It concluded
/// containment from two affine differences of modular terms read as signed
/// orders, and that is the same misreading `bitvector_index_outside_range_shallow`
/// carried, in the direction where it is unsound: a difference of `2^32` is not
/// "at or after", it is "the same element".
///
/// What containment means is an `i64` statement about addresses. `parent` holds
/// `parent_count` elements from the address of its element `parent.start`;
/// `range` holds `range_count` from the address of its own element
/// `range.start`, which sits `offset` elements into the parent. So containment
/// is `0 <= offset` and `offset + range_count <= parent_count`, and each of the
/// three is computed exactly or not at all:
///
/// * `offset` is the base delta plus `sext(range.start) - sext(parent.start)`.
///   The delta comes from [`Address::exact_element_delta_from_base`] as an
///   exact `i64` constant beside at most one symbolic index; the subtraction
///   comes from [`exact_affine_index_difference_views`]. Because only one symbolic
///   index may appear, whichever of the two ranges is rebased must carry a
///   constant start — which is what the shapes that reach here do: a child at
///   the parent's own base, or a child `[0..k]` at a pointer into the parent.
/// * both counts come from [`affine_range_element_count`], which is the count
///   and not a bound on it.
///
/// Ranges with different element widths have a narrower route: all endpoints
/// and the byte delta between their bases must be constant. Checked `i64`
/// multiplication and addition then compare their exact byte intervals. This
/// connects raw construction storage with typed field footprints without
/// treating symbolic or modular endpoint arithmetic as byte arithmetic.
///
/// A parent whose endpoints have no constant difference has no count, and then
/// the only route left compares the two ranges' *ends* — `p[3..n]` inside
/// `p[0..n]`. That reads `end` as `start + count`, so it additionally asks
/// [`range_count_is_nonnegative`] of the parent, which a stated span guard
/// supplies and a context-free caller cannot.
pub(in crate::kernel) fn memory_range_shallowly_contained_with_facts(
    range: &MemoryRange,
    parent: &MemoryRange,
    assumptions: &PureFactContext,
) -> bool {
    memory_range_contained_by_exact_arithmetic(range, parent, Some(assumptions))
}

fn memory_range_contained_by_exact_arithmetic(
    range: &MemoryRange,
    parent: &MemoryRange,
    assumptions: Option<&PureFactContext>,
) -> bool {
    // A range with holes holds only its other fields, by the field rules.
    // A field lies inside its symbolic object, by the layout's rule.
    if crate::kernel::primitives::symbolic_object_covers_field(parent, range) {
        return true;
    }
    if parent.has_holes() {
        return false;
    }
    if range.wide_bounds().is_some() || parent.wide_bounds().is_some() {
        return assumptions.is_some_and(|assumptions| {
            crate::kernel::primitives::wide_memory_range_covers(parent, range, assumptions)
        });
    }
    if range.element_width() != parent.element_width() {
        // Construction owns raw bytes while a constructor's write footprint
        // names typed fields. Constant bounds can be compared in exact byte
        // coordinates without modular arithmetic or changing either range.
        let Some(delta) = range
            .base()
            .exact_element_delta_from_base(parent.base(), 1, assumptions)
        else {
            return false;
        };
        if !delta.is_constant() {
            return false;
        }
        let byte_endpoint = |endpoint: &OldMachineTerm, width: u32, offset: i64| {
            signed_bitvector_constant(endpoint)?
                .checked_mul(i64::from(width))?
                .checked_add(offset)
        };
        let (Some(start), Some(end), Some(parent_start), Some(parent_end)) = (
            byte_endpoint(range.start(), range.element_width(), delta.constant),
            byte_endpoint(range.end(), range.element_width(), delta.constant),
            byte_endpoint(parent.start(), parent.element_width(), 0),
            byte_endpoint(parent.end(), parent.element_width(), 0),
        ) else {
            return false;
        };
        return parent_start <= start && start <= end && end <= parent_end;
    }
    let Some(base_delta) = range.base().exact_element_delta_from_base(
        parent.base(),
        parent.element_width(),
        assumptions,
    ) else {
        return false;
    };
    // `range`'s endpoints are in its own base's coordinates and `parent`'s are
    // in the parent's, so the base delta joins them. Only one symbolic index
    // may cross that join, since adding two would need the modular add this
    // whole rule exists to stop trusting.
    let translate = |endpoint: &OldMachineTerm| {
        if base_delta.is_constant() {
            Some((
                MachineOperandView::Old(endpoint).retain(MachineIntegerType::Int32),
                base_delta.constant,
            ))
        } else {
            signed_bitvector_constant(endpoint)
                .and_then(|endpoint| base_delta.constant.checked_add(endpoint))
                .map(|constant| (base_delta.index.clone(), constant))
        }
    };
    let Some((start_term, start_constant)) = translate(range.start()) else {
        return false;
    };
    let Some(offset) = exact_affine_index_difference_views(
        start_term.operand_view(),
        MachineOperandView::Old(parent.start()),
        assumptions,
    )
    .and_then(|difference| difference.checked_add(start_constant)) else {
        return false;
    };
    if offset < 0 {
        return false;
    }
    if let (Some(range_count), Some(parent_count)) = (
        affine_range_element_count(range.start(), range.end()),
        affine_range_element_count(parent.start(), parent.end()),
    ) && offset
        .checked_add(range_count)
        .is_some_and(|end| end <= parent_count)
    {
        return true;
    }
    let Some((end_term, end_constant)) = translate(range.end()) else {
        return false;
    };
    let Some(slack) = exact_affine_index_difference_views(
        MachineOperandView::Old(parent.end()),
        end_term.operand_view(),
        assumptions,
    )
    .and_then(|difference| difference.checked_sub(end_constant)) else {
        return false;
    };
    let Some(reach) = offset.checked_add(slack) else {
        return false;
    };
    slack >= 0
        && reach < (1i64 << 31)
        && (reach == 0 || range_count_is_nonnegative(parent, assumptions))
}

pub(super) fn memory_range_contained_for_memory_resolution(
    range: &MemoryRange,
    parent: &MemoryRange,
    assumptions: &PureFactContext,
) -> bool {
    // A range with holes holds only its other fields, by the field rules.
    // A field lies inside its symbolic object, by the layout's rule.
    if crate::kernel::primitives::symbolic_object_covers_field(parent, range) {
        return true;
    }
    if parent.has_holes() {
        return false;
    }
    // Exact constant byte intervals cover typed accesses even when one side
    // uses raw bytes or int32 words. Symbolic cross-width containment remains
    // refused; the recursive element-index rules below require equal widths.
    if memory_range_shallowly_contained_with_facts(range, parent, assumptions) {
        return true;
    }
    if range.wide_bounds().is_some() || parent.wide_bounds().is_some() {
        return false;
    }
    if range.element_width() != parent.element_width() {
        return false;
    }
    if super::reasoning::resolution_interrupted() {
        return false;
    }
    let Some(_query) = super::reasoning::ResolutionQueryGuard::enter(
        super::reasoning::ResolutionQuery::RangeContained(range.clone(), parent.clone()),
    ) else {
        return false;
    };

    if super::reasoning::pointers_proven_equal_for_memory_resolution(
        range.base(),
        parent.base(),
        assumptions,
    ) {
        return exact_less_equal_for_memory_resolution(parent.start(), range.start(), assumptions)
            && exact_less_equal_for_memory_resolution(range.end(), parent.end(), assumptions);
    }

    if affine_bitvector_difference_constant(range.end(), range.start()) == Some(1) {
        let pointer = range.base().offset_by_int32_elements(range.start().clone());
        if pointer_in_memory_range_for_memory_resolution(&pointer, parent, assumptions) {
            return true;
        }
    }

    false
}

fn exact_less_equal_for_memory_resolution(
    left: &OldMachineTerm,
    right: &OldMachineTerm,
    assumptions: &PureFactContext,
) -> bool {
    if let (Some(left), Some(right)) = (
        signed_bitvector_constant(left),
        signed_bitvector_constant(right),
    ) {
        return left <= right;
    }
    if left == right
        // These are signed int32 endpoint *values*, not exact byte offsets.
        // Equal bitpatterns therefore satisfy `<=` in this same-base check.
        || assumptions.int32_values_known_equal(left, right)
        || assumptions.exact_written_condition_value(&StoredConditionTerm::signed_less_equal(
            left.clone(),
            right.clone(),
        )) == Some(true)
        || assumptions.has_exact_order_path(left, right, false)
    {
        return true;
    }
    let left_constant = signed_bitvector_constant(left);
    if recorded_less_equal_candidates(left, right, assumptions).any(
        |(fact_lower, _fact_upper, strict)| {
            // The written fact states `fact_lower <= fact_upper` (or `<`, which
            // is stronger). It proves the query when its lower endpoint is the
            // query's lower endpoint, or — for a constant query endpoint — when
            // it is a constant at least as large.
            if crate::kernel::reasoning::int32_operand_values_equal_for_memory_resolution(
                fact_lower,
                MachineOperandView::Old(left),
                assumptions,
            ) {
                return true;
            }
            let Some(left_constant) = left_constant else {
                return false;
            };
            fact_lower
                .word32_constant()
                .map(|bits| i64::from(bits as i32))
                .is_some_and(|bound| left_constant <= if strict { bound + 1 } else { bound })
        },
    ) {
        return true;
    }
    // Keep broader scalar-resolution rules for forms outside graph closure or
    // the indexed order facts, without building their fact index first.
    bitvector_terms_proven_equal_for_memory_resolution(left, right, assumptions)
}

#[cfg(test)]
mod contained_range_endpoint_graph_tests {
    use super::*;

    fn variable(id: u64) -> OldMachineTerm {
        OldMachineTerm::var(Variable(id))
    }

    fn endpoint(id: u64) -> OldMachineTerm {
        OldMachineTerm::add(variable(id), OldMachineTerm::constant(1))
    }

    #[test]
    fn signed_containment_order_uses_graph_value_equality() {
        let premise = StoredConditionTerm::int32_equal(variable(9_330_001), variable(9_330_002));
        let parent = PureFactContext::new();
        let branch = parent.clone().assume_condition_field(premise.clone(), true);
        let _scope = branch.enter_id_scope();
        PureFactContext::reset_bitvector_equality_index_fact_visits();
        assert!(exact_less_equal_for_memory_resolution(
            &endpoint(9_330_001),
            &endpoint(9_330_002),
            &branch,
        ));
        assert_eq!(PureFactContext::bitvector_equality_index_fact_visits(), 0);
        assert!(!exact_less_equal_for_memory_resolution(
            &endpoint(9_330_001),
            &endpoint(9_330_002),
            &parent,
        ));
    }

    #[test]
    fn same_base_range_containment_uses_graph_equal_endpoints() {
        let base = Address::symbolic(Variable(9_330_003));
        let parent = MemoryRange::new(
            base.clone(),
            OldMachineTerm::constant(0),
            endpoint(9_330_001),
        );
        let child = MemoryRange::new(
            base.clone(),
            OldMachineTerm::constant(0),
            endpoint(9_330_002),
        );
        let premise = StoredConditionTerm::int32_equal(variable(9_330_001), variable(9_330_002));
        let bare = PureFactContext::new();
        let branch = bare.clone().assume_condition_field(premise.clone(), true);
        let _scope = branch.enter_id_scope();

        assert!(!memory_range_shallowly_contained_with_facts(
            &child, &parent, &branch,
        ));
        assert!(memory_range_contained_for_memory_resolution(
            &child, &parent, &branch,
        ));
        assert!(!memory_range_contained_for_memory_resolution(
            &child, &parent, &bare,
        ));
        let other_base = child.with_bounds(
            Address::symbolic(Variable(9_330_004)),
            child.start().clone(),
            child.end().clone(),
        );
        assert!(!memory_range_contained_for_memory_resolution(
            &other_base,
            &parent,
            &branch,
        ));
    }

    #[test]
    fn recorded_order_fact_matches_graph_equal_lower_or_upper_endpoint() {
        let lower = variable(9_330_010);
        let upper = variable(9_330_011);
        let premise = StoredConditionTerm::int32_equal(variable(9_330_001), variable(9_330_002));
        let lower_fact = StoredConditionTerm::signed_less_equal(endpoint(9_330_001), upper.clone());
        let upper_fact = StoredConditionTerm::signed_less_than(lower.clone(), endpoint(9_330_001));
        let bare = PureFactContext::new()
            .assume_condition_field(lower_fact, true)
            .assume_condition_field(upper_fact, true);
        let branch = bare.clone().assume_condition_field(premise.clone(), true);
        let _scope = branch.enter_id_scope();

        PureFactContext::reset_bitvector_equality_index_fact_visits();
        assert!(exact_less_equal_for_memory_resolution(
            &endpoint(9_330_002),
            &upper,
            &branch,
        ));
        assert!(exact_less_equal_for_memory_resolution(
            &lower,
            &endpoint(9_330_002),
            &branch,
        ));
        assert_eq!(PureFactContext::bitvector_equality_index_fact_visits(), 0);
        assert!(!exact_less_equal_for_memory_resolution(
            &endpoint(9_330_002),
            &upper,
            &bare,
        ));
        assert!(!exact_less_equal_for_memory_resolution(
            &lower,
            &endpoint(9_330_002),
            &bare,
        ));
    }

    #[cfg(test)]
    mod scaling_tests {
        include!("../scaling_tests/kernel/assumptions/contained_range_endpoint_graph_tests.rs");
    }
}

/// The recorded `a <= b` and `a < b` facts whose upper endpoint is the named
/// `right`, or whose lower endpoint is the named `left`, as `(a, b)` pairs.
///
/// This replaces two scans of the whole ambient condition-fact set. Every
/// signed-order fact is already indexed at both of its endpoints — under the
/// term the fact wrote and under that term's canonical form — by
/// `PureFactContext::signed_order_bounds`, so the candidates a containment
/// query could use are reachable in work proportional to the bounds recorded
/// at the two endpoints the query itself names. Each candidate is then
/// confirmed against `condition_facts` by exact lookup, so the index's
/// normalization of `>`, `>=`, and negated forms cannot widen the rule: only
/// a written true `<=` or `<` is yielded, exactly as the scans required.
///
/// Narrowing, deliberate and measured: a fact whose relevant endpoint is
/// neither syntactically nor canonically the query's endpoint, and is only
/// *provably* equal to it, is no longer found. Reaching it needed a
/// proof-aware comparison against every ambient condition fact, which is the
/// scan this removes. `satisfies_fact_miss_ignores_unrelated_facts` is the
/// scaling regression.
fn recorded_less_equal_candidates<'a>(
    left: &'a OldMachineTerm,
    right: &'a OldMachineTerm,
    assumptions: &'a PureFactContext,
) -> impl Iterator<Item = (MachineOperandView<'a>, MachineOperandView<'a>, bool)> + 'a {
    let endpoint_keys = |term: &OldMachineTerm| {
        let canonical = crate::kernel::eval::canonical_term(term);
        if canonical == *term {
            vec![term.clone()]
        } else {
            vec![term.clone(), canonical]
        }
    };
    let endpoints = endpoint_keys(right)
        .into_iter()
        .map(|key| (key, false))
        .chain(endpoint_keys(left).into_iter().map(|key| (key, true)));
    endpoints
        .flat_map(move |(key, forward)| {
            assumptions
                .signed_order_bounds
                .get(&key)
                .into_iter()
                .flat_map(|bounds| bounds.written_signed_operands())
                .filter(move |(_, _, _, own_is_lower)| *own_is_lower == forward)
                .map(move |(own, other, strict, _)| {
                    if forward {
                        (own, other, strict)
                    } else {
                        (other, own, strict)
                    }
                })
        })
        .filter(move |(_, upper, _)| {
            crate::kernel::reasoning::int32_operand_values_equal_for_memory_resolution(
                *upper,
                MachineOperandView::Old(right),
                assumptions,
            )
        })
}

/// [`pointer_in_range_shallow`] over a range, for a caller with no fact
/// context: a structural or memoized walk that cannot consult one. It answers
/// only what arithmetic settles on its own — a pointer at the range's own start
/// term, or wholly constant endpoints and delta — and refuses the rest rather
/// than reading a residue as an offset.
/// Whether `pointer` is the address of a field of the symbolic object
/// `range` holds whole, the field not a hole of it.
fn symbolic_field_address_in_object(pointer: &Address, range: &MemoryRange) -> bool {
    let Some(layout) = range.symbolic_object() else {
        return false;
    };
    let Some((rest, field_layout, field)) =
        crate::kernel::SymbolicLayoutName::field_displacement(&pointer.offset)
    else {
        return false;
    };
    field_layout == layout
        && pointer.base == range.base().base
        && rest.map_or(range.base().offset.as_const() == Some(0), |rest| {
            *rest == range.base().offset
        })
        && !range.holes().contains(&field)
}

pub(in crate::kernel) fn pointer_in_memory_range_shallow(
    pointer: &Address,
    range: &MemoryRange,
) -> bool {
    // A range with holes holds only its other fields, by the field rules.
    // A field's address lies in its symbolic object, by the layout's rule.
    if symbolic_field_address_in_object(pointer, range) {
        return true;
    }
    if range.has_holes() {
        return false;
    }
    // A wide range's bounds are 64-bit terms, which nothing decides without
    // a fact context.
    if range.wide_bounds().is_some() {
        return false;
    }
    pointer_in_range_shallow(
        pointer,
        range.base(),
        range.start(),
        range.end(),
        range.element_width(),
        None,
    )
}

/// [`pointer_in_memory_range_shallow`] for a caller that does hold a fact
/// context, so a range whose start is only provably nonnegative still answers.
pub(in crate::kernel) fn pointer_in_memory_range_shallow_with_facts(
    pointer: &Address,
    range: &MemoryRange,
    assumptions: &PureFactContext,
) -> bool {
    // A range with holes holds only its other fields, by the field rules.
    // A field's address lies in its symbolic object, by the layout's rule.
    if symbolic_field_address_in_object(pointer, range) {
        return true;
    }
    if range.has_holes() {
        return false;
    }
    // A wide range has one membership rule: the pointer addresses a whole
    // element at an unsigned 64-bit index inside the bounds.
    if range.wide_bounds().is_some() {
        return assumptions.pointer_access_in_wide_range(pointer, range.element_width(), range);
    }
    pointer_in_range_shallow(
        pointer,
        range.base(),
        range.start(),
        range.end(),
        range.element_width(),
        Some(assumptions),
    )
}

fn pointer_offsets_match_by_shallow_fact_graph(
    left: &AddressOffset,
    right: &AddressOffset,
    assumptions: &PureFactContext,
) -> bool {
    if left == right {
        return true;
    }
    match (left.view(), right.view()) {
        (OffsetView::Add(left_a, left_b), OffsetView::Add(right_a, right_b)) => {
            pointer_offsets_match_by_shallow_fact_graph(left_a, right_a, assumptions)
                && pointer_offsets_match_by_shallow_fact_graph(left_b, right_b, assumptions)
        }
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
                && assumptions
                    .int32_values_known_equal_views(left.operand_view(), right.operand_view())
        }
        _ => false,
    }
}

fn pointer_in_memory_range_for_memory_resolution(
    pointer: &Address,
    range: &MemoryRange,
    assumptions: &PureFactContext,
) -> bool {
    // A wide range has its one membership rule.
    if range.wide_bounds().is_some() {
        return assumptions.pointer_access_in_wide_range(pointer, range.element_width(), range);
    }
    pointer_in_range_for_memory_resolution(
        pointer,
        range.base(),
        range.start(),
        range.end(),
        range.element_width(),
        assumptions,
    )
}

fn pointer_in_range_for_memory_resolution(
    pointer: &Address,
    base: &Address,
    start: &OldMachineTerm,
    end: &OldMachineTerm,
    element_width: u32,
    assumptions: &PureFactContext,
) -> bool {
    if super::reasoning::resolution_interrupted() {
        return false;
    }
    let Some(pointer) =
        super::reasoning::pointer_in_block_for_memory_resolution(pointer, &base.base, assumptions)
    else {
        return false;
    };
    let pointer = &pointer;
    let Some(_query) = super::reasoning::ResolutionQueryGuard::enter(
        super::reasoning::ResolutionQuery::PointerInRange(
            pointer.clone(),
            base.clone(),
            [start, end].map(NumericWordKey::written),
            element_width,
        ),
    ) else {
        return false;
    };
    // Every index collected here ends in a membership conclusion, so each is
    // the pointer's element delta exactly or not at all: `element_index_from_offset`
    // folds an exact `i64` byte offset into a wrapping 32-bit add, and a
    // residue read as an index is the wrap this rule cannot see.
    let mut indexes = pointer
        .exact_element_delta_from_base(base, element_width, Some(assumptions))
        .and_then(|delta| delta.as_index_term())
        .into_iter()
        .collect::<Vec<_>>();
    if let OffsetView::Add(left, right) = pointer.offset.view() {
        crate::instrumentation::measure_operation(
            "kernel",
            "explicit range arms",
            "range membership: offset equality",
            || {
                if super::reasoning::pointer_offsets_proven_equal_for_memory_resolution(
                    left,
                    &base.offset,
                    assumptions,
                ) && let Some(index) = exact_element_delta_from_offset(right, element_width)
                    .and_then(|delta| delta.as_index_term())
                    && !indexes.contains(&index)
                {
                    indexes.push(index);
                }
                if super::reasoning::pointer_offsets_proven_equal_for_memory_resolution(
                    right,
                    &base.offset,
                    assumptions,
                ) && let Some(index) = exact_element_delta_from_offset(left, element_width)
                    .and_then(|delta| delta.as_index_term())
                    && !indexes.contains(&index)
                {
                    indexes.push(index);
                }
            },
        );
    }
    crate::instrumentation::measure_operation(
        "kernel",
        "explicit range arms",
        "range membership: index in range",
        || {
            indexes.iter().any(|index| {
                bitvector_index_in_range_shallow_views(
                    index.operand_view(),
                    MachineOperandView::Old(start),
                    MachineOperandView::Old(end),
                    assumptions,
                )
            })
        },
    )
}

/// Pins a term to a signed constant using EXACT facts only: either the term
/// is itself constant, or one recorded exact equality names its value. Exact
/// condition facts are pinned verbatim into certificates, so both smart
/// execution and check see the same set and the answer is deterministic.
/// One hop, no recursion: a value-dependent range endpoint like
/// `owner->len` is separated from its constant by exactly the recorded
/// resource fact, never by a rewrite chain.
pub(in crate::kernel) fn exact_signed_constant(
    term: &OldMachineTerm,
    assumptions: &PureFactContext,
) -> Option<i64> {
    exact_signed_constant_view(MachineOperandView::Old(term), assumptions)
}

pub(in crate::kernel) fn exact_signed_constant_view(
    term: MachineOperandView<'_>,
    assumptions: &PureFactContext,
) -> Option<i64> {
    if let Some(value) = signed_index_constant(term) {
        return Some(value);
    }
    // The first true equality, in fact order, that pins `term` to a
    // constant: one keyed lookup instead of a scan of every condition fact.
    crate::instrumentation::record_deterministic_work(1);
    let (_, constant) = assumptions
        .equality_graph
        .exact_literal_sources(term)?
        .iter()
        .next()?;
    #[cfg(test)]
    EXACT_CONSTANT_FACT_VISITS.with(|visits| visits.set(visits.get() + 1));
    Some(*constant)
}

/// The constant an exact equality's other side names, read the way
/// [`exact_signed_constant`] reads it: signed 32-bit, then 64-bit signed,
/// then 64-bit unsigned when it fits.
fn exact_equality_constant(candidate: MachineOperandView<'_>) -> Option<i64> {
    candidate
        .word32_constant()
        .map(|value| i64::from(value as i32))
        .or_else(|| candidate.int64_constant())
        .or_else(|| {
            candidate
                .uint64_constant()
                .and_then(|value| i64::try_from(value).ok())
        })
}

/// [`exact_signed_constant`] for a term whose *sixty-four-bit* value is the
/// question — the value an `Int64Scaled` displacement scales.
///
/// A thirty-two-bit fact names a thirty-two-bit value and says nothing about
/// the other word, so it may not answer here: a low word of `0xFFFFFFFF` is
/// `-1`, and is equally `4294967295`, and is equally `2^32 + 4294967295`.
/// `exact_signed_constant` accepts one, which is right for the thirty-two-bit
/// quantities it was written for and wrong for this one. Only a sixty-four-bit
/// constant term, or arithmetic established through recorded exact
/// sixty-four-bit equalities, pins a value here.
///
/// `unsigned` says how the scaling reads it, and the two readings are
/// different numbers: `size_t` `4294967295` displaces forwards by that many
/// elements, while the same word read signed is the element below the base.
#[cfg(test)]
pub(in crate::kernel) fn exact_sixty_four_bit_constant(
    term: &OldMachineTerm,
    unsigned: bool,
    assumptions: &PureFactContext,
) -> Option<i64> {
    exact_sixty_four_bit_constant_view(MachineOperandView::Old(term), unsigned, assumptions)
}

pub(in crate::kernel) fn exact_sixty_four_bit_constant_view(
    term: MachineOperandView<'_>,
    unsigned: bool,
    assumptions: &PureFactContext,
) -> Option<i64> {
    let literal = if unsigned {
        term.uint64_constant()
            .and_then(|value| i64::try_from(value).ok())
    } else {
        term.int64_constant()
    };
    if let Some(value) = literal {
        return Some(value);
    }
    let bits = assumptions.wide_constant_from_equalities_view(term)?;
    if unsigned {
        i64::try_from(bits).ok()
    } else {
        Some(bits as i64)
    }
}

/// Exact constants for the two offset forms admitted by wide constant
/// congruence. Scaling must fit the offset's signed 64-bit representation.
pub(in crate::kernel) fn exact_wide_scaled_offset_constant(
    offset: &AddressOffset,
    assumptions: &PureFactContext,
) -> Option<i64> {
    match offset.view() {
        OffsetView::Constant(value) => Some(value),
        OffsetView::Int64Scaled {
            index,
            byte_width,
            unsigned,
        } => {
            let view = index.operand_view();
            let literal = if unsigned {
                view.uint64_constant().and_then(|n| i64::try_from(n).ok())
            } else {
                view.int64_constant()
            };
            let number = literal.or_else(|| {
                let bits = assumptions.wide_constant_from_equalities_view(view)?;
                if unsigned {
                    i64::try_from(bits).ok()
                } else {
                    Some(bits as i64)
                }
            })?;
            number.checked_mul(byte_width)
        }
        _ => None,
    }
}

#[cfg(test)]
pub(in crate::kernel) fn bitvector_index_in_range_shallow(
    index: &OldMachineTerm,
    start: &OldMachineTerm,
    end: &OldMachineTerm,
    assumptions: &PureFactContext,
) -> bool {
    bitvector_index_in_range_shallow_views(
        MachineOperandView::Old(index),
        MachineOperandView::Old(start),
        MachineOperandView::Old(end),
        assumptions,
    )
}

pub(in crate::kernel) fn bitvector_index_in_range_shallow_views(
    index: MachineOperandView<'_>,
    start: MachineOperandView<'_>,
    end: MachineOperandView<'_>,
    assumptions: &PureFactContext,
) -> bool {
    let recorded_exact_order_path =
        |left: MachineOperandView<'_>, right: MachineOperandView<'_>, strict: bool| {
            let Some(path) = assumptions.exact_signed_order_source_path(left, right, strict) else {
                return false;
            };
            for step in path {
                record_implicit_consulted_premises(assumptions, &step.premise);
            }
            true
        };
    if let (Some(index), Some(start), Some(end)) = (
        signed_index_constant(index),
        signed_index_constant(start),
        signed_index_constant(end),
    ) {
        return start <= index && index < end;
    }
    // Value-dependent endpoints pinned by exact facts (e.g. a range end of
    // `owner->len` with the recorded exact fact `owner->len == 1`) resolve
    // to constants without any non-exact condition reasoning. Success only:
    // an unresolved or unsatisfied triple falls through to the other arms.
    if let (Some(index), Some(start), Some(end)) = (
        exact_signed_constant_view(index, assumptions),
        exact_signed_constant_view(start, assumptions),
        exact_signed_constant_view(end, assumptions),
    ) && start <= index
        && index < end
    {
        return true;
    }
    let lower_bound_is_exact = assumptions.selected_stored_comparison_value(
        &index_comparison(CompareRelation::LessEqual, start, index),
    ) == Some(true)
        // Canonical-keyed bound lookup before any searching arm: indexed
        // and deterministic, so check sees the same answer.
        || assumptions.canonical_bound_holds_views(start, index, false)
        || recorded_exact_order_path(start, index, false)
        || assumptions.should_defer_non_exact_condition_reasoning()
            && assumptions.difference_graph_proves_order_views(start, index, false)
        || start.word32_constant() == Some(0)
            && index.int32_add_const_parts().is_some_and(|(base, increment)| {
                (increment as i32) > 0
                    && (recorded_exact_order_path(start, base, false)
                        || assumptions.should_defer_non_exact_condition_reasoning()
                            && assumptions
                                .difference_graph_proves_order_views(start, base, false))
                    && (held_index_add_nonoverflow(assumptions, base, MachineOperandView::Old(&OldMachineTerm::constant(increment)))
                        || held_index_add_nonoverflow(assumptions, MachineOperandView::Old(&OldMachineTerm::constant(increment)), base)
                        // A recorded strict signed upper bound (`base < y`)
                        // pins `base < INT_MAX`, so `base + 1` cannot
                        // overflow. Exact facts only; extended-bridging
                        // scope only, to keep every other phase's range
                        // answers byte-identical to the pre-arc path.
                        || increment == 1
                            && super::api::extended_dag_bridging_active()
                            && assumptions.has_exact_strict_upper_bound_view(base))
            });
    let upper_bound_is_exact = assumptions.selected_stored_comparison_value(&index_comparison(
        CompareRelation::LessThan,
        index,
        end,
    )) == Some(true)
        || assumptions.canonical_bound_holds_views(index, end, true)
        || recorded_exact_order_path(index, end, true)
        || assumptions.should_defer_non_exact_condition_reasoning()
            && assumptions.difference_graph_proves_order_views(index, end, true);
    if lower_bound_is_exact && upper_bound_is_exact {
        // The bounds were read off exact facts along some indexed path; a
        // consulted-premise collection wants the facts behind them, whichever arm
        // found them.
        record_implicit_consulted_premises(
            assumptions,
            &Proposition::condition_is(
                index_comparison(CompareRelation::LessEqual, start, index),
                true,
            ),
        );
        record_implicit_consulted_premises(
            assumptions,
            &Proposition::condition_is(
                index_comparison(CompareRelation::LessThan, index, end),
                true,
            ),
        );
        return true;
    }

    element_delta_in_range_by_affine_arithmetic_views(
        &ExactElementDelta {
            index: index.retain(MachineIntegerType::Int32),
            constant: 0,
        },
        start,
        end,
        assumptions,
    )
}

/// Whether an exact element delta lands inside `[start, end)`, by affine
/// arithmetic over the range's own endpoints.
///
/// This is the tail of [`bitvector_index_in_range_shallow`], over a delta
/// rather than one index term, because a pointer's delta is an `i64` constant
/// beside a symbolic index and joining the two would need the modular add this
/// rule must not trust. The arms above that tail state the index as a term, so
/// they answer only for a delta that *is* one term
/// ([`ExactElementDelta::as_index_term`]); this one answers for both.
///
/// The affine routes read a constant difference as a signed order, and a
/// difference of modular terms is the true one only modulo `2^32`. An
/// "outside" conclusion survives that reduction — a residue past the count is
/// outside whichever way the terms wrapped — and "inside" does not, so the
/// offset here is the real one ([`exact_affine_index_difference_views`]) and the
/// length is the real element count ([`affine_range_element_count`]), or this
/// concludes nothing. The remaining arm compares the offset against the
/// range's length as a *term*, which is a signed order over that term's value
/// and needs no count.
pub(in crate::kernel) fn element_delta_in_range_by_affine_arithmetic(
    delta: &ExactElementDelta,
    start: &OldMachineTerm,
    end: &OldMachineTerm,
    assumptions: &PureFactContext,
) -> bool {
    element_delta_in_range_by_affine_arithmetic_views(
        delta,
        MachineOperandView::Old(start),
        MachineOperandView::Old(end),
        assumptions,
    )
}

pub(in crate::kernel) fn element_delta_in_range_by_affine_arithmetic_views(
    delta: &ExactElementDelta,
    start: MachineOperandView<'_>,
    end: MachineOperandView<'_>,
    assumptions: &PureFactContext,
) -> bool {
    let recorded_exact_order_path =
        |left: MachineOperandView<'_>, right: MachineOperandView<'_>, strict: bool| {
            let Some(path) = assumptions.exact_signed_order_source_path(left, right, strict) else {
                return false;
            };
            for step in path {
                record_implicit_consulted_premises(assumptions, &step.premise);
            }
            true
        };
    let Some(offset) =
        exact_affine_index_difference_views(delta.index.operand_view(), start, Some(assumptions))
            .and_then(|difference| difference.checked_add(delta.constant))
    else {
        return false;
    };
    if offset < 0 {
        return false;
    }
    if let Some(count) = affine_range_element_count_views(start, end) {
        return offset < count;
    }
    i32::try_from(offset).is_ok_and(|offset| {
        affine_bitvector_difference_atom_views(end, start).is_some_and(|length| {
            recorded_exact_order_path(
                MachineOperandView::Old(&OldMachineTerm::constant(offset as u32)),
                length.operand_view(),
                true,
            ) || assumptions.should_defer_non_exact_condition_reasoning()
                && assumptions.difference_graph_proves_order_views(
                    MachineOperandView::Old(&OldMachineTerm::constant(offset as u32)),
                    length.operand_view(),
                    true,
                )
        })
    })
}

/// An upper bound on the number of elements `start..end` can really span, for
/// a rule about to read an affine constant difference as an order.
///
/// [`affine_bitvector_difference_constant`] computes in `i64` while its
/// arguments are modular 32-bit terms, so what it returns is the true
/// difference only *modulo* `2^32`. That is enough for a disequality — the
/// residue is nonzero — and not enough for an order: `i + 1` is one above `i`
/// only while the 32-bit add does not wrap. What an order conclusion can still
/// get from a residue is membership, because an index whose residue from the
/// range's start is at least the range's element count is outside the range
/// whichever way the terms wrapped. That needs the count bounded, and this is
/// the bound.
///
/// Two sources, in order of cost. A constant affine element count *is* the
/// count when it sits in `0..=i32::MAX`, so the ordinary shapes — `p[i..i + 1]`,
/// `p[0..3]` — carry their own bound and consult nothing. Otherwise the range's
/// own valid-byte-span facts supply it, which is the condition a stated
/// `owns`/`views` range already brings. A range with neither is refused:
/// default-deny, since an unbounded span admits a residue that wrapped all the
/// way around.
pub(in crate::kernel) fn affine_range_element_count_bound(
    start: &OldMachineTerm,
    end: &OldMachineTerm,
    element_width: u32,
    assumptions: &PureFactContext,
) -> Option<i64> {
    if let Some(count) = affine_bitvector_difference_constant(end, start)
        && (0..=i64::from(i32::MAX)).contains(&count)
    {
        return Some(count);
    }
    assumptions.established_range_element_count_bound(start, end, element_width)
}

/// The number of elements a range spans, when its endpoints' affine difference
/// determines it. This is the count itself, not a bound.
///
/// A range `p[start..end)` denotes `memory_range_byte_count` bytes from the
/// address of element `start`, and that byte count is the modular term
/// `(end - start) * width`. So the element count is the *signed* value of the
/// 32-bit term `end - start`, which is the residue of an affine constant
/// difference read as `int32` — exactly, with nothing assumed: the affine walk
/// is faithful modulo `2^32`, and modulo `2^32` is all the count is. A residue
/// in the upper half is a negative count, a reversed range that holds no cells
/// and fails its own valid-span guard, and this answers `None` for it rather
/// than a count no conclusion should use.
///
/// Contrast [`affine_range_element_count_bound`], which answers for a range
/// whose endpoints have *no* constant difference by consulting its span
/// facts. A bound is all an "outside" conclusion needs; a membership
/// conclusion needs the count.
pub(in crate::kernel) fn affine_range_element_count(
    start: &OldMachineTerm,
    end: &OldMachineTerm,
) -> Option<i64> {
    let residue = affine_bitvector_difference_constant(end, start)?.rem_euclid(1i64 << 32);
    (residue < (1i64 << 31)).then_some(residue)
}

/// Whether a range's element count is a real count and not a residue standing
/// for a negative span — `0 <= end - start`, the forward half of the one
/// valid-byte-span condition, which is all this needs and the width limit is
/// not part of.
///
/// This is the premise for comparing two ranges' *ends* rather than their
/// counts. Write `offset` for how far the child starts into the parent and
/// `slack` for how far the parent's end reaches past the child's; both are
/// exact `i64`, and whatever the endpoints did,
/// `parent_count - child_count ≡ offset + slack (mod 2^32)`. Both counts are
/// residues read as `int32`, so they lie in `[-2^31, 2^31)`; a *nonnegative*
/// parent count puts their difference in `(-2^31, 2^32)`, and `offset + slack`
/// in `[0, 2^31)` is then the only value in that window congruent to it. So
/// the difference *is* `offset + slack`, and `slack >= 0` is exactly
/// `offset + child_count <= parent_count`.
///
/// Without it a range may be forward and valid with its endpoints nowhere near
/// each other: `p[i32::MAX..i32::MIN]` holds exactly one element, and reading
/// its `end` as `start + count` would place that element `2^32` away.
///
/// A reach of zero needs nothing at all: the two ranges then start at one
/// address and end at one address, so their counts are residues of the same
/// value and are equal.
// Exact-arithmetic containment handles wide ranges before calling this helper.
fn range_count_is_nonnegative(range: &MemoryRange, assumptions: Option<&PureFactContext>) -> bool {
    if affine_range_element_count(range.start(), range.end()).is_some() {
        return true;
    }
    assumptions.is_some_and(|assumptions| {
        assumptions.proves_element_endpoint_order(
            &OldMachineTerm::constant(0),
            &crate::kernel::memory_range_element_count(range),
        )
    })
}

/// Whether an affine constant difference from a range's start places the index
/// outside a range spanning at most `count_bound` elements.
///
/// The difference is the true one modulo `2^32`; taking its residue, the index
/// sits `residue` elements above the start or `residue - 2^32` below it. The
/// second is negative, so below the start either way; the first is outside once
/// it reaches the element count. A residue above any bound on that count is
/// therefore outside the range under both readings, with no no-overflow fact
/// needed.
fn affine_offset_from_start_is_outside(difference: i64, count_bound: i64) -> bool {
    difference.rem_euclid(1i64 << 32) > count_bound
}

/// Whether an affine constant difference from a range's *end* places the index
/// at or above the range, for a range spanning at most `count_bound` elements.
///
/// The index sits `residue` elements above the end, so its offset from the
/// start is `residue + count`. That stays at or above the count — outside —
/// unless it wraps, which it cannot while `residue + count` is below `2^32`.
fn affine_offset_from_end_is_outside(difference: i64, count_bound: i64) -> bool {
    difference.rem_euclid(1i64 << 32) < (1i64 << 32) - count_bound
}

fn bitvector_index_outside_range_shallow_view(
    index: MachineOperandView<'_>,
    start: &OldMachineTerm,
    end: &OldMachineTerm,
    element_width: u32,
    assumptions: &PureFactContext,
) -> bool {
    if let (Some(index), Some(start), Some(end)) = (
        signed_index_constant(index),
        signed_bitvector_constant(start),
        signed_bitvector_constant(end),
    ) {
        return index < start || end <= index;
    }
    if assumptions.selected_stored_comparison_value(&index_comparison(
        CompareRelation::LessThan,
        index,
        MachineOperandView::Old(start),
    )) == Some(true)
        || assumptions.has_exact_order_path_views(index, MachineOperandView::Old(start), true)
        || assumptions.selected_stored_comparison_value(&index_comparison(
            CompareRelation::LessEqual,
            MachineOperandView::Old(end),
            index,
        )) == Some(true)
        || assumptions.has_exact_order_path_views(MachineOperandView::Old(end), index, false)
    {
        return true;
    }
    // The affine routes read a constant difference as a signed order, which it
    // is not: the terms are modular, so the difference is the true one only
    // modulo 2^32. What survives is membership, against a bound on how far the
    // range reaches; without such a bound this concludes nothing.
    let Some(count_bound) =
        affine_range_element_count_bound(start, end, element_width, assumptions)
    else {
        return false;
    };
    affine_bitvector_difference_constant_views(index, MachineOperandView::Old(start))
        .is_some_and(|offset| affine_offset_from_start_is_outside(offset, count_bound))
        || affine_bitvector_difference_constant_views(index, MachineOperandView::Old(end))
            .is_some_and(|offset| affine_offset_from_end_is_outside(offset, count_bound))
}

/// Whether a pointer addresses one of the cells of `base[start..end)`, from
/// arithmetic alone, plus `assumptions` when the caller holds a context.
///
/// This is a membership conclusion, so every quantity it compares has to be the
/// real one. A range denotes `count` elements from the address of element
/// `start`, and the pointer names the address `base + delta * width`, so what
/// membership means is the `i64` statement `0 <= delta - sext(start) < count`.
/// Each of the three pieces is read exactly:
/// [`Address::exact_element_delta_from_base`] for `delta`, so a folded sum of
/// byte offsets cannot pass off a residue as one;
/// [`exact_affine_index_difference_views`] for the subtraction, which is where the
/// wrap that `p[i..i + 1]` hides at `i == i32::MAX` would be; and
/// [`affine_range_element_count`] for the count.
fn pointer_in_range_shallow(
    pointer: &Address,
    base: &Address,
    start: &OldMachineTerm,
    end: &OldMachineTerm,
    element_width: u32,
    assumptions: Option<&PureFactContext>,
) -> bool {
    let Some(delta) = pointer.exact_element_delta_from_base(base, element_width, assumptions)
    else {
        return false;
    };
    // A zero-based symbolic range needs no affine constant count: its
    // signed endpoint is its count. Exact bounds put the unshifted index
    // inside it, and the span guard prevents byte scaling from wrapping.
    // Keep nonzero starts and displacements on the exact-affine route below;
    // turning their modular sums into signed offsets would need more evidence.
    if start == &OldMachineTerm::constant(0)
        && delta.constant == 0
        && let Some(assumptions) = assumptions
        && assumptions
            .established_range_element_count_bound(start, end, element_width)
            .is_some()
        && let Some(lower) = assumptions.exact_direct_order_source_step(
            MachineOperandView::Old(start),
            delta.index.operand_view(),
            false,
        )
        && let Some(upper) = assumptions.exact_direct_order_source_step(
            delta.index.operand_view(),
            MachineOperandView::Old(end),
            true,
        )
    {
        record_implicit_consulted_premises(assumptions, &lower.premise);
        record_implicit_consulted_premises(assumptions, &upper.premise);
        return true;
    }
    let Some(count) = affine_range_element_count(start, end) else {
        return false;
    };
    let Some(offset) = exact_affine_index_difference_views(
        delta.index.operand_view(),
        MachineOperandView::Old(start),
        assumptions,
    )
    .and_then(|difference| difference.checked_add(delta.constant)) else {
        return false;
    };
    0 <= offset && offset < count
}

pub(in crate::kernel) fn affine_bitvector_difference_constant(
    left: &OldMachineTerm,
    right: &OldMachineTerm,
) -> Option<i64> {
    let mut terms = BTreeMap::new();
    let mut constant = 0i64;
    collect_affine_bitvector_terms(left, 1, &mut terms, &mut constant)?;
    collect_affine_bitvector_terms(right, -1, &mut terms, &mut constant)?;
    terms.retain(|_, coefficient| *coefficient != 0);
    terms.is_empty().then_some(constant)
}

fn collect_affine_bitvector_terms(
    term: &OldMachineTerm,
    coefficient: i64,
    terms: &mut BTreeMap<crate::kernel::execution_value::storage_keys::ScalarStorageKey, i64>,
    constant: &mut i64,
) -> Option<()> {
    match term {
        literal_word if let Some(value) = &literal_word.written_word32_bits() => {
            *constant = constant
                .checked_add(coefficient.checked_mul(i64::from(constant_u32(*value) as i32))?)?;
        }
        binary_term!(Int32, Add, left, right) => {
            collect_affine_bitvector_terms(left, coefficient, terms, constant)?;
            collect_affine_bitvector_terms(right, coefficient, terms, constant)?;
        }
        binary_term!(Int32, Subtract, left, right) => {
            collect_affine_bitvector_terms(left, coefficient, terms, constant)?;
            collect_affine_bitvector_terms(right, coefficient.checked_neg()?, terms, constant)?;
        }
        binary_term!(Int32, Multiply, left, right) => {
            if let Some(value) = left.as_const() {
                collect_affine_bitvector_terms(
                    right,
                    coefficient.checked_mul(i64::from(value as i32))?,
                    terms,
                    constant,
                )?;
            } else {
                let value = right.as_const()?;
                collect_affine_bitvector_terms(
                    left,
                    coefficient.checked_mul(i64::from(value as i32))?,
                    terms,
                    constant,
                )?;
            }
        }
        atom => {
            // Atoms are keyed by their canonical form, so a load term and
            // its load variable cancel affinely; the verdict
            // stays assumption-free and check-identical because the
            // canonical form is deterministic.
            let current = terms
                .entry(
                    crate::kernel::execution_value::storage_keys::ScalarStorageKey::native(
                        &crate::kernel::eval::canonical_term(atom),
                    ),
                )
                .or_default();
            *current = current.checked_add(coefficient)?;
        }
    }
    Some(())
}

impl ProofObligation {
    /// The ordinary indexed check for an evaluation requirement. Scoped
    /// quantifiers are discharged by proof operations, never by searching
    /// ambient quantified premises here.
    pub(crate) fn evaluation_requirement_is_established(
        assumptions: &PureFactContext,
        goal: &Proposition,
    ) -> bool {
        // Lowering can guard a native int32 universal's partial operation
        // with its own domain. Preserve only that existing reflexive route:
        // other binder sorts have distinct obligations, and logical
        // reflexivity must not erase a partial free expression's domain.
        fn reflexive_guard(goal: &Proposition) -> bool {
            let mut pending = vec![goal];
            while let Some(goal) = pending.pop() {
                crate::instrumentation::record_deterministic_work(1);
                match goal {
                    Proposition::ForAll {
                        sort: Sort::ProgramInt32,
                        body,
                        ..
                    } => pending.push(body),
                    Proposition::And(left, right) => {
                        pending.extend([left.as_ref(), right.as_ref()])
                    }
                    Proposition::Implies(left, right) if left == right => {}
                    _ => return false,
                }
            }
            true
        }
        fn established(assumptions: &PureFactContext, goal: &Proposition) -> bool {
            // Arithmetic domains are two ordinary bounds. Keep checking
            // them independently, using direct fact membership and the same
            // atomic query as the generic conjunction route below. No bound
            // needs the ambient alpha-equivalence index to be built first.
            if crate::kernel::machine_integer::definedness::ordinary_arithmetic_guard_view(goal)
                .is_some()
            {
                let Proposition::And(first, second) = goal else {
                    unreachable!("ordinary arithmetic domains are pairs of bounds");
                };
                let established_bound = |bound: &Proposition| {
                    assumptions
                        .contains_assumed_exact(&crate::kernel::canonical_condition_fact(bound))
                        || assumptions.proves_atomic_without_search(bound)
                };
                return established_bound(first) && established_bound(second);
            }
            if assumptions.states_required_goal(goal) || reflexive_guard(goal) {
                return true;
            }
            match goal {
                Proposition::And(left, right) => {
                    established(assumptions, left) && established(assumptions, right)
                }
                // A guarded requirement, owed only where its guard holds (the
                // right side of `and`, `or` or `implies`), is established
                // where the guard establishes it: check the requirement in
                // the persistent extension that assumes the guard.
                Proposition::Implies(guard, requirement) => established(
                    &assumptions
                        .clone()
                        .assume_proposition(guard.as_ref().clone()),
                    requirement,
                ),
                Proposition::Or(left, right) => {
                    established(assumptions, left) || established(assumptions, right)
                }
                Proposition::ForAll { .. } | Proposition::Exists { .. } => false,
                _ => assumptions.proves_atomic_without_search(goal),
            }
        }
        established(assumptions, goal)
    }

    pub fn new(proposition: Proposition) -> Self {
        Self {
            proposition,
            context: None,
            assumable: true,
            evaluation_domain: false,
            assertion_failure: false,
            invalid_mutex_held_observation: false,
            unsigned_divisor: false,
            float_to_integer_bound: false,
            signed_arithmetic_bound: false,
            statement_entry_required: false,
            live_view_write: false,
            call_requirement_site: None,
            introductions: None,
        }
    }

    pub fn verification_condition(proposition: Proposition) -> Self {
        Self {
            // A condition the kernel builds, such as a ranking decrease over
            // an Integer measure, is stated in the same one form as written
            // ones.
            proposition: canonical_observation_form(&proposition),
            context: None,
            assumable: false,
            evaluation_domain: false,
            assertion_failure: false,
            invalid_mutex_held_observation: false,
            unsigned_divisor: false,
            float_to_integer_bound: false,
            signed_arithmetic_bound: false,
            statement_entry_required: false,
            live_view_write: false,
            call_requirement_site: None,
            introductions: None,
        }
    }

    pub(in crate::kernel) fn evaluation_domain(proposition: Proposition) -> Self {
        let mut obligation = Self::verification_condition(proposition);
        obligation.evaluation_domain = true;
        obligation
    }

    pub(in crate::kernel) fn with_assertion_failure(mut self) -> Self {
        self.assertion_failure = true;
        self
    }

    pub(crate) fn is_invalid_mutex_held_observation(&self) -> bool {
        self.invalid_mutex_held_observation
    }

    pub(crate) fn is_assertion_failure(&self) -> bool {
        self.assertion_failure
    }

    pub(in crate::kernel) fn nonzero_unsigned_divisor(zero_divisor: StoredConditionTerm) -> Self {
        let mut obligation =
            Self::verification_condition(Proposition::condition_is(zero_divisor, false))
                .with_context("unsigned division requires a nonzero divisor");
        obligation.unsigned_divisor = true;
        obligation
    }

    pub(crate) fn is_signed_arithmetic_bound(&self) -> bool {
        self.signed_arithmetic_bound
    }

    fn bound_under_exact_guards<'a>(&'a self, facts: &PureFactContext) -> Option<&'a Proposition> {
        let mut goal = &self.proposition;
        while let Proposition::Implies(guard, bound) = goal {
            crate::instrumentation::record_deterministic_work(1);
            if !facts.contains_assumed_exact(guard) {
                return None;
            }
            goal = bound;
        }
        Some(goal)
    }

    /// Use the retained comparison as the key for the same indexed and
    /// intrinsic checks as other execution conditions. An open comparison
    /// stays available to the proof driver as a verification condition.
    pub(crate) fn has_known_zero_divisor(&self, facts: &PureFactContext) -> bool {
        if !self.unsigned_divisor {
            return false;
        }
        let Some(Proposition::ConditionIs(field, required)) = self.bound_under_exact_guards(facts)
        else {
            return false;
        };
        if let Some(truth) = field.producer_view().constant() {
            return truth != *required;
        }
        if let Some(truth) = PureFactContext::decide_intrinsic_operand(field.producer_view())
            .or_else(|| facts.known_stored_condition_value(field))
        {
            return truth != *required;
        }
        // An unsigned divisor is also zero if its written upper bound is
        // strictly below one. Ask only for the two equivalent endpoint keys.
        let Some((format, CompareRelation::Equal, [left, right])) =
            field.written_comparison_operands()
        else {
            return false;
        };
        let (width, zero, one) = match format {
            MachineIntegerType::Int32 | MachineIntegerType::UInt32 => (
                MachineIntegerType::UInt32,
                OldMachineTerm::constant(0),
                OldMachineTerm::constant(1),
            ),
            MachineIntegerType::Int64 | MachineIntegerType::UInt64 => (
                MachineIntegerType::UInt64,
                OldMachineTerm::uint64_constant(0),
                OldMachineTerm::uint64_constant(1),
            ),
            _ => return false,
        };
        let divisor = if *right == zero {
            left
        } else if *left == zero {
            right
        } else {
            return false;
        };
        [
            (CompareRelation::LessEqual, zero),
            (CompareRelation::LessThan, one),
        ]
        .into_iter()
        .any(|(relation, endpoint)| {
            facts.known_stored_condition_value(&StoredConditionTerm::machine_compare(
                width,
                relation,
                divisor.clone(),
                endpoint,
            )) == Some(true)
        })
    }

    pub(crate) fn known_undefined_behavior(
        &self,
        facts: &PureFactContext,
    ) -> Option<UndefinedBehavior> {
        if self.has_known_zero_divisor(facts) {
            return Some(UndefinedBehavior::DivisionByZero);
        }
        if !self.float_to_integer_bound {
            return None;
        }
        let Proposition::ConditionIs(field, true) = self.bound_under_exact_guards(facts)? else {
            return None;
        };
        if let Some(truth) = field.producer_view().constant() {
            return (!truth).then_some(UndefinedBehavior::FloatToIntegerOutOfRange);
        }
        if let Some(truth) = facts.known_stored_condition_value(field) {
            return (!truth).then_some(UndefinedBehavior::FloatToIntegerOutOfRange);
        }
        let (_, operator, [left, right]) = field.producer_view().float_comparison()?;
        use ComparisonOperator as Op;
        let (opposite, strict) = match operator {
            Op::LessThan => (Op::GreaterEqual, true),
            Op::GreaterThan => (Op::LessEqual, true),
            Op::LessEqual => (Op::GreaterThan, false),
            Op::GreaterEqual => (Op::LessThan, false),
            _ => return None,
        };
        let known = |root| {
            let condition = StoredConditionTerm::from_root(root).expect("float predicate");
            facts.known_stored_condition_value(&condition)
        };
        let holds = |op| left.evaluated_comparison(op, right).and_then(known) == Some(true);
        let classification = |kind| known(left.evaluated_classification(kind));
        // Positive evidence of the opposite order refutes the bound. Its
        // absence says nothing about an unordered operand.
        (holds(opposite)
            || strict && holds(Op::Equal)
            || classification(FloatClassification::Finite) == Some(false)
            || classification(FloatClassification::Nan) == Some(true)
            || classification(FloatClassification::Infinite) == Some(true))
        .then_some(UndefinedBehavior::FloatToIntegerOutOfRange)
    }

    pub(in crate::kernel) fn with_statement_entry_required(mut self, required: bool) -> Self {
        self.statement_entry_required = required;
        self
    }

    pub(crate) fn requires_statement_entry(&self) -> bool {
        self.statement_entry_required || self.call_requirement_site.is_some()
    }

    pub fn with_context(mut self, context: impl Into<String>) -> Self {
        self.context = Some(context.into());
        self
    }

    /// Attaches the head chain the lowering that produced this obligation's
    /// proposition recorded for it. One `Arc` clone per obligation copy; the
    /// chain itself is never rebuilt or scanned here.
    pub(super) fn with_introductions(
        mut self,
        introductions: crate::kernel::LoweringIntroductions,
    ) -> Self {
        self.introductions = Some(std::sync::Arc::new(introductions));
        self
    }

    /// The same chain, shared. Used when one obligation's record is carried
    /// onto the copy another collector keeps.
    pub(super) fn with_shared_introductions(
        mut self,
        introductions: Option<&std::sync::Arc<crate::kernel::LoweringIntroductions>>,
    ) -> Self {
        self.introductions = introductions.cloned();
        self
    }

    /// What lowering recorded about this obligation's outermost nodes, when
    /// a lowering built it. Indexed access by the consumer; no scan here.
    pub fn introductions(&self) -> Option<&crate::kernel::LoweringIntroductions> {
        self.introductions.as_deref()
    }

    /// The exact source-side identity for a required call precondition, when
    /// this obligation came from a selected callee contract.
    pub(crate) fn call_requirement_site(&self) -> Option<&std::sync::Arc<CallRequirementSource>> {
        self.call_requirement_site.as_ref()
    }

    /// Attach source-side call identity without changing the checked
    /// proposition identity used by obligation indexes.
    pub(crate) fn with_call_requirement_site(
        mut self,
        site: std::sync::Arc<CallRequirementSource>,
    ) -> Self {
        self.call_requirement_site = Some(site);
        self
    }

    pub(super) fn shared_introductions(
        &self,
    ) -> Option<&std::sync::Arc<crate::kernel::LoweringIntroductions>> {
        self.introductions.as_ref()
    }

    /// Whether this obligation is the impossible goal `false = true` the
    /// kernel owes where something is already refused. Its context is then
    /// the whole reason, and a caller whose proof of it failed reports that
    /// context instead of the attempt.
    pub fn is_impossible_goal(&self) -> bool {
        self.proposition == crate::kernel::loops::false_equals_true_proposition()
    }

    pub fn is_assumable(&self) -> bool {
        self.assumable
    }

    pub fn condition(condition: impl Into<StoredConditionTerm>, value: bool) -> Self {
        Self::new(Proposition::condition_is(condition, value))
    }

    pub fn proposition(&self) -> &Proposition {
        &self.proposition
    }

    pub fn context(&self) -> Option<&str> {
        self.context.as_deref()
    }

    pub(in crate::kernel) fn with_live_view_write(mut self) -> Self {
        self.live_view_write = true;
        self
    }

    /// For a write diagnostic, distinguish known concrete overlap from an
    /// unresolved separation. Only inspect the proposition's two exact ranges.
    pub(crate) fn live_view_write_overlap(&self) -> Option<bool> {
        let Proposition::ResourceSeparate { left, right } = &self.proposition else {
            return None;
        };
        self.live_view_write.then(|| {
            matches!((left.as_ref(), right.as_ref()), (Resource::Memory(write), Resource::Memory(protected))
                if super::borrows::protected_ranges_constant_overlap(write, protected) == Some(true))
        })
    }

    pub(super) fn map_proposition(self, f: impl FnOnce(Proposition) -> Proposition) -> Self {
        Self {
            proposition: f(self.proposition),
            context: self.context,
            assumable: self.assumable,
            evaluation_domain: self.evaluation_domain,
            assertion_failure: self.assertion_failure,
            invalid_mutex_held_observation: self.invalid_mutex_held_observation,
            unsigned_divisor: self.unsigned_divisor,
            float_to_integer_bound: self.float_to_integer_bound,
            signed_arithmetic_bound: self.signed_arithmetic_bound,
            statement_entry_required: self.statement_entry_required,
            live_view_write: self.live_view_write,
            call_requirement_site: None,
            // The chain describes the head nodes of the proposition it was
            // recorded for. A rewrite adds or removes head nodes, so the
            // record is dropped rather than left describing another shape.
            introductions: None,
        }
    }
}

impl ExecutionPureFact {
    /// The value observed by this producer's completed volatile read.
    #[cfg(test)]
    pub(crate) fn volatile_read_result(&self) -> Option<&ProgramValue> {
        crate::instrumentation::record_deterministic_work(1);
        if !self.is_certified() {
            return None;
        }
        let Proposition::VolatileAccess(event) = self.proposition() else {
            return None;
        };
        (event.kind == VolatileAccessKind::Read).then(|| event.value.old_form())
    }

    pub(crate) fn volatile_read_retained_result(&self) -> Option<&crate::kernel::ExecutionValue> {
        crate::instrumentation::record_deterministic_work(1);
        if !self.is_certified() {
            return None;
        }
        let Proposition::VolatileAccess(event) = self.proposition() else {
            return None;
        };
        (event.kind == VolatileAccessKind::Read).then(|| event.value.value())
    }

    /// Retain the exact typed producer's definition and checked cached value.
    /// Used when a checked expression's value outlives its temporary fact
    /// stream (for example, an owned recursive child index). Definitions are
    /// unconditional; a cached value reached through an alias stays local to
    /// this proof context. Neither grants permission to read the cell.
    pub(in crate::kernel) fn retain_pointer_read_definition(&self, context: &PureFactContext) {
        if !self.is_certified() {
            return;
        }
        if let Some((value, point, address)) = self.checked_pointer_read.as_deref() {
            context.register_checked_pointer_read_at(value, point, address);
        }
        if self.is_logical_read_equation()
            && let Proposition::ConditionIs(condition, true) = self.proposition()
        {
            let view = condition.producer_view();
            if let Some([left, right]) = view.written_pointer_values() {
                context
                    .equality_graph
                    .add_checked_pointer_equality(&left, &right);
                return;
            }
            // A complete value equation can reduce to address equality.
            if let Some([left, right]) = view.written_address_operands() {
                context
                    .equality_graph
                    .add_checked_read_equality(left, right);
                return;
            }
        }
        let Some(
            binding @ GeneratedLoadBinding::Exact {
                variable,
                pointer: address,
                load: OldMachineTerm::MemoryLoad(memory, _, _),
                typed_pointer_value: Some(value),
                observed_pointer_read,
                ..
            },
        ) = self.generated_load_binding()
        else {
            return;
        };
        if generated_load_binding_matches_proposition(binding, self.proposition())
            && crate::kernel::eval::typed_pointer_read_variable(value) == Some(*variable)
        {
            context.register_checked_pointer_read_at(value, memory, address);
            if let Some((observed_point, observed_address)) = observed_pointer_read {
                context.equality_graph.add_checked_read_equality(
                    value,
                    &Address::loaded_value_at(observed_point, observed_address),
                );
            }
        }
    }

    pub fn new(proposition: Proposition) -> Self {
        Self::from_shared(std::sync::Arc::new(proposition))
    }

    pub(crate) fn from_shared(proposition: std::sync::Arc<Proposition>) -> Self {
        Self {
            proposition,
            public: true,
            certified: false,
            logical_read_equation: false,
            certified_store: None,
            transport: None,
            generated_load_binding: None,
            checked_pointer_read: None,
            compared_addresses: None,
            generated_load_source_events: Default::default(),
            reference_observation: Default::default(),
        }
    }

    pub(super) fn internal(proposition: Proposition) -> Self {
        Self {
            proposition: std::sync::Arc::new(proposition),
            public: false,
            certified: false,
            logical_read_equation: false,
            certified_store: None,
            transport: None,
            generated_load_binding: None,
            checked_pointer_read: None,
            compared_addresses: None,
            generated_load_source_events: Default::default(),
            reference_observation: Default::default(),
        }
    }

    #[cfg(test)]
    pub(crate) fn certified_for_tests(proposition: Proposition) -> Self {
        Self::certified(proposition)
    }

    pub(super) fn certified(proposition: Proposition) -> Self {
        Self {
            proposition: std::sync::Arc::new(proposition),
            public: true,
            certified: true,
            logical_read_equation: false,
            certified_store: None,
            transport: None,
            generated_load_binding: None,
            checked_pointer_read: None,
            compared_addresses: None,
            generated_load_source_events: Default::default(),
            reference_observation: Default::default(),
        }
    }

    pub(in crate::kernel) fn logical_read_equation(value: Pointer, read: Address) -> Self {
        let read = Pointer::new(read, value.program_type());
        Self::logical_pointer_value_equation(value, read)
    }

    pub(in crate::kernel) fn checked_pointer_read_equation(
        value: Pointer,
        observed: Address,
    ) -> Self {
        let evidence = value
            .address()
            .as_loaded_value()
            .map(|read| Box::new((value.address().clone(), read.point, read.defining_address)));
        Self {
            checked_pointer_read: evidence,
            ..Self::logical_read_equation(value, observed)
        }
    }

    /// A C read kept at its written address equals the cell the facts
    /// selected for it. The written read is the checked producer, so the
    /// equation carries its evidence, which shares the two values' origin
    /// and bounds as well as their addresses.
    pub(in crate::kernel) fn checked_pointer_value_equation(
        written: Pointer,
        selected: Pointer,
    ) -> Self {
        let evidence = written
            .address()
            .as_loaded_value()
            .map(|read| Box::new((written.address().clone(), read.point, read.defining_address)));
        Self {
            checked_pointer_read: evidence,
            ..Self::logical_pointer_value_equation(written, selected)
        }
    }

    /// Records the two addresses this address case compared.
    pub(in crate::kernel) fn with_compared_addresses(mut self, addresses: [Address; 2]) -> Self {
        self.compared_addresses = Some(Box::new(addresses));
        self
    }

    /// The two addresses an address case compared, when its producer kept them.
    pub(crate) fn compared_addresses(&self) -> Option<&[Address; 2]> {
        self.compared_addresses.as_deref()
    }

    pub(crate) fn has_checked_pointer_read(&self) -> bool {
        self.checked_pointer_read.is_some()
    }

    pub(in crate::kernel) fn logical_pointer_value_equation(left: Pointer, right: Pointer) -> Self {
        Self {
            logical_read_equation: true,
            ..Self::certified(Proposition::condition_is(
                StoredConditionTerm::reduced_pointer_equal(&left, &right),
                true,
            ))
        }
    }

    pub(in crate::kernel) fn is_logical_read_equation(&self) -> bool {
        self.certified && self.logical_read_equation
    }

    pub(super) fn certified_store(
        before: SymbolicMemory,
        after: crate::kernel::ProgramPoint,
        pointer: Address,
        value: ProgramValue,
        authorized_range: Option<MemoryRange>,
    ) -> Self {
        let value_equation =
            super::memory_history::store_value_equation_at(&after, &pointer, &value)
                .map(std::sync::Arc::new);
        let after_point = after.clone();
        let after = after.seen_memory().memory().clone();
        // A store's fact claims nothing: the store payload is the record.
        // Its value equation stays in the payload, which the readers that
        // need it register; assuming it with every path context would walk
        // the stored value at each publication.
        let proposition = std::sync::Arc::new(Proposition::condition_is(
            crate::kernel::StoredConditionTerm::constant(true),
            true,
        ));
        Self {
            proposition,
            public: false,
            certified: true,
            logical_read_equation: false,
            certified_store: Some(Box::new(CertifiedMemoryStore {
                value_equation,
                before,
                after,
                after_point,
                pointer,
                value,
                authorized_range,
                source: Default::default(),
                source_address: None,
            })),
            transport: None,
            generated_load_binding: None,
            checked_pointer_read: None,
            compared_addresses: None,
            generated_load_source_events: Default::default(),
            reference_observation: Default::default(),
        }
    }

    pub(super) fn into_certified(mut self) -> Self {
        self.certified = true;
        self
    }

    pub(crate) fn with_proposition(mut self, proposition: Proposition) -> Self {
        if self.proposition.as_ref() != &proposition
            || self.generated_load_binding.as_ref().is_some_and(|binding| {
                !generated_load_binding_matches_proposition(binding, &proposition)
            })
            || !self.reference_observation.matches_proposition(&proposition)
        {
            // A transported or rewritten fact no longer denotes the exact
            // producer equation.  Retaining its binding would let a later
            // surface consumer infer an epoch or pointer from a different
            // proposition.
            self.logical_read_equation = false;
            self.generated_load_binding = None;
            self.checked_pointer_read = None;
            self.compared_addresses = None;
            self.generated_load_source_events = Default::default();
            self.reference_observation = Default::default();
            if let Some(store) = &mut self.certified_store {
                store.source = Default::default();
                store.source_address = None;
            }
        }
        self.proposition = std::sync::Arc::new(proposition);
        self
    }

    pub(crate) fn with_generated_load_binding(mut self, binding: GeneratedLoadBinding) -> Self {
        self.generated_load_binding = Some(Box::new(binding));
        self
    }

    pub(crate) fn with_generated_load_source_event(
        mut self,
        event: GeneratedLoadSourceEvent,
    ) -> Self {
        self.generated_load_source_events.push(event);
        self
    }

    pub(crate) fn generated_load_source_events(&self) -> &[GeneratedLoadSourceEvent] {
        self.generated_load_source_events.as_slice()
    }

    pub(crate) fn certified_transport(
        source: Proposition,
        target: Proposition,
        theorem: Theorem,
    ) -> Self {
        Self {
            proposition: std::sync::Arc::new(target),
            public: false,
            certified: true,
            logical_read_equation: false,
            certified_store: None,
            transport: Some(Box::new(CertifiedExecutionFactTransport {
                source,
                theorem,
            })),
            generated_load_binding: None,
            checked_pointer_read: None,
            compared_addresses: None,
            generated_load_source_events: Default::default(),
            reference_observation: Default::default(),
        }
    }

    pub(crate) fn transport_source(&self) -> Option<&Proposition> {
        self.transport.as_ref().map(|transport| &transport.source)
    }

    pub(crate) fn transport_theorem(&self) -> Option<&Theorem> {
        self.transport.as_ref().map(|transport| &transport.theorem)
    }

    pub(crate) fn generated_load_binding(&self) -> Option<&GeneratedLoadBinding> {
        self.generated_load_binding.as_deref()
    }

    pub fn condition(condition: impl Into<StoredConditionTerm>, value: bool) -> Self {
        Self::new(Proposition::condition_is(condition, value))
    }

    pub(crate) fn shared_proposition(&self) -> std::sync::Arc<Proposition> {
        self.proposition.clone()
    }

    pub fn proposition(&self) -> &Proposition {
        &self.proposition
    }

    pub(crate) fn is_public(&self) -> bool {
        self.public
    }

    pub(crate) fn is_certified(&self) -> bool {
        self.certified
    }

    pub(crate) fn certified_store_equation(&self) -> Option<&std::sync::Arc<Proposition>> {
        self.certified_store_data()?.value_equation.as_ref()
    }

    pub(crate) fn certified_store_source_address(&self) -> Option<&Address> {
        self.certified_store_data()?.source_address.as_ref()
    }

    pub(super) fn certified_store_data(&self) -> Option<&CertifiedMemoryStore> {
        self.certified_store.as_deref()
    }
}

/// A generated-load binding is valid only while its exact defining equation
/// names the producer's memory state, pointer, and kind, either through
/// its registered read handle or an exact raw descriptor. Structural equality
/// alone does not retain the memory epoch, so it cannot retain the binding.
fn generated_load_binding_matches_proposition(
    binding: &GeneratedLoadBinding,
    proposition: &Proposition,
) -> bool {
    let GeneratedLoadBinding::Exact {
        variable,
        retained_state,
        pointer,
        load,
        ..
    } = binding
    else {
        return true;
    };
    let Some(
        [
            OldMachineTerm::RetainedVariable(proposition_variable),
            right,
        ],
    ) = proposition.written_machine_equality()
    else {
        return false;
    };
    if proposition_variable.variable() != variable {
        return false;
    }
    match right {
        OldMachineTerm::MemoryLoad(memory, proposition_pointer, _) => {
            retained_state == &MemoryStateIdentity::of(memory.seen_memory().memory())
                && proposition_pointer.as_ref() == pointer
                && load == right
        }
        OldMachineTerm::RetainedVariable(read) => {
            let read = read.variable();
            // The source-level read uses its registered handle. Compare its
            // descriptor by indexed lookup, retaining exact epoch and width;
            // no equality facts can authorize this producer metadata.
            let Some(OldMachineTerm::MemoryLoad(memory, address, kind)) =
                crate::kernel::registered_load_term_for_variable(read)
            else {
                return false;
            };
            retained_state == &MemoryStateIdentity::of(memory.seen_memory().memory())
                && address.as_ref() == pointer
                && matches!(load, OldMachineTerm::MemoryLoad(expected_point, _, expected)
                    if *expected == kind
                        && ((expected_point.read_version_id().is_none() && memory.read_version_id().is_none())
                            || expected_point.point() == memory.point()))
        }
        _ => false,
    }
}

impl SymbolicExecution {
    pub fn paths(&self) -> &[SymbolicExecutionPath] {
        &self.paths
    }

    pub fn limit(&self) -> Option<ExecutionLimit> {
        self.limit
    }
}

impl SymbolicExecutionPath {
    pub(crate) fn finishes_loop_guard(&self) -> bool {
        self.finishes_loop_guard
    }

    pub(crate) fn call_result(&self) -> Option<&StoredExecutionValue> {
        self.call_result.as_ref()
    }

    /// The entry premises this path was checked under.
    pub fn assumptions(&self) -> &PureFactContext {
        &self.assumptions
    }

    pub fn facts(&self) -> &ExecutionFacts {
        &self.facts
    }

    pub fn execution_facts(&self) -> ExecutionFacts {
        let mut facts = self.facts.clone();
        let effects = self.effect_facts.filtered(|fact| !facts.contains(fact));
        facts.extend_shared(&effects);
        facts
    }

    pub fn obligations(&self) -> &[ProofObligation] {
        &self.obligations
    }

    pub(crate) fn borrow_evidence(
        &self,
    ) -> &crate::kernel::borrows::CheckedBorrowCallEvidenceSequence {
        &self.borrow_evidence
    }

    pub fn theorem(&self) -> &Theorem {
        &self.theorem
    }
}

impl FunctionExecutionCandidates {
    pub fn state(&self) -> &ExecutionState {
        &self.data.state
    }

    pub fn function(&self) -> &ProgramFunction {
        &self.data.function
    }

    pub fn arguments(&self) -> &[ProgramExpression] {
        &self.data.arguments
    }

    pub(crate) fn candidate_at(&self, index: usize) -> Option<&FunctionExecutionCandidate> {
        self.data.paths.get(index)
    }
    pub(crate) fn path_count(&self) -> usize {
        self.data.paths.len()
    }
    pub(crate) fn common_facts_contain(&self, fact: &ExecutionPureFact) -> bool {
        self.data
            .common_facts
            .as_ref()
            .is_some_and(|facts| facts.contains(fact))
    }

    pub fn paths(&self) -> &[FunctionExecutionCandidate] {
        self.data.paths.as_slice_with(|paths| {
            #[cfg(test)]
            ExecutionFacts::record_published_storage(
                false,
                paths.len(),
                paths
                    .iter()
                    .flat_map(|path| [path.facts(), path.effect_facts()]),
            );
            #[cfg(not(test))]
            let _ = paths;
        })
    }
}

#[cfg(test)]
thread_local! {
    static MATERIALIZED_EXECUTION_FACTS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// How many facts [`FunctionExecutionCandidate::execution_facts`] has
/// merged into fresh streams on this thread.
#[cfg(test)]
pub(crate) fn materialized_execution_facts() -> usize {
    MATERIALIZED_EXECUTION_FACTS.with(std::cell::Cell::get)
}

#[cfg(test)]
pub(crate) fn count_materialized_execution_facts(count: usize) {
    MATERIALIZED_EXECUTION_FACTS.with(|counter| counter.set(counter.get() + count));
}

impl FunctionExecutionCandidate {
    pub(crate) fn shares_record_with(&self, other: &Self) -> bool {
        std::sync::Arc::ptr_eq(&self.data, &other.data)
    }
    pub fn outcome(&self) -> &FunctionOutcome {
        &self.data.outcome
    }

    pub fn facts(&self) -> &ExecutionFacts {
        &self.data.facts
    }

    pub fn effect_facts(&self) -> &ExecutionFacts {
        &self.data.effect_facts
    }

    pub fn execution_facts(&self) -> ExecutionFacts {
        #[cfg(test)]
        count_materialized_execution_facts(self.data.facts.len() + self.data.effect_facts.len());
        let mut facts = self.data.facts.clone();
        let effects = self
            .data
            .effect_facts
            .filtered(|fact| !facts.contains(fact));
        facts.extend_shared(&effects);
        facts
    }

    pub fn obligations(&self) -> &[ProofObligation] {
        &self.data.obligations
    }

    pub(crate) fn borrow_evidence(
        &self,
    ) -> &crate::kernel::borrows::CheckedBorrowCallEvidenceSequence {
        &self.data.borrow_evidence
    }
}

impl SymbolicConditionEvaluation {
    pub fn paths(&self) -> &[SymbolicConditionEvaluationPath] {
        &self.paths
    }

    pub fn limit(&self) -> Option<ExecutionLimit> {
        self.limit
    }
}

impl SymbolicConditionEvaluationPath {
    /// What the condition evaluates to on this path.
    pub fn outcome(&self) -> &ConditionOutcome {
        &self.outcome
    }

    pub fn facts(&self) -> &ExecutionFacts {
        &self.facts
    }

    pub fn obligations(&self) -> &[ProofObligation] {
        &self.obligations
    }

    pub fn theorem(&self) -> &Theorem {
        &self.theorem
    }
}

#[cfg(test)]
mod stated_requirement_tests {
    use super::*;

    /// An existential requirement no other `id` gives: its body compares
    /// with `id` itself. Facts that differ only in their binder are one fact,
    /// so unrelated facts differ in content.
    fn distinct_requirement(id: u64, name: &str) -> Proposition {
        crate::kernel::quantifiers::test_exists(
            name.into(),
            Variable(id),
            Sort::Bitvector32,
            Proposition::condition_is(
                crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                    MachineIntegerType::Int32,
                    CompareRelation::Equal,
                    [
                        &OldMachineTerm::var(Variable(id)),
                        &OldMachineTerm::constant(id as u32),
                    ],
                ),
                true,
            ),
        )
    }

    fn requirement(var: u64, name: &str) -> Proposition {
        crate::kernel::quantifiers::test_exists(
            name.into(),
            Variable(var),
            Sort::Bitvector32,
            Proposition::condition_is(
                crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                    MachineIntegerType::Int32,
                    CompareRelation::Equal,
                    [
                        &OldMachineTerm::var(Variable(var)),
                        &OldMachineTerm::constant(4),
                    ],
                ),
                true,
            ),
        )
    }

    #[test]
    fn stated_quantified_requirement_survives_alpha_renaming_and_restriction() {
        let fact = requirement(100, "fact");
        let renamed = requirement(200, "goal");
        let context = PureFactContext::new().assume_proposition(fact);
        assert!(context.states_required_goal(&renamed));
        assert!(
            !context
                .restricted_to_facts(&[], &[])
                .states_required_goal(&renamed)
        );

        let sibling = PureFactContext::new();
        assert!(!sibling.states_required_goal(&renamed));
        assert!(context.states_required_goal(&renamed));
    }

    #[test]
    fn stated_query_assembles_conjunction_but_not_disjunction() {
        let left =
            Proposition::condition_is(crate::kernel::StoredConditionTerm::constant(true), true);
        let right =
            Proposition::condition_is(crate::kernel::StoredConditionTerm::constant(false), false);
        let context = PureFactContext::new()
            .assume_proposition(left.clone())
            .assume_proposition(right.clone());
        let conjunction = Proposition::And(Box::new(left.clone()), Box::new(right.clone()));
        let disjunction = Proposition::Or(Box::new(left.clone()), Box::new(right.clone()));
        assert!(context.states_required_goal(&conjunction));
        assert!(!context.states_required_goal(&disjunction));
        let guarded = Proposition::Implies(Box::new(disjunction), Box::new(conjunction));
        assert!(context.states_required_goal(&guarded));
        assert!(!PureFactContext::new().states_required_goal(&guarded));
    }

    #[cfg(test)]
    mod scaling_tests {
        include!("../scaling_tests/kernel/assumptions/stated_requirement_tests.rs");
    }
}

#[cfg(test)]
mod dynamic_current_load_tests {
    use super::*;

    fn pointer() -> Address {
        Address::new(AddressBase::ExternalArgument, AddressOffset::constant(0))
    }

    #[test]
    fn records_unmaterialized_loads_and_integer_machine_carriers() {
        let pointer = pointer();
        let memory = SymbolicMemory::new();
        let retained_state = crate::kernel::intern_memory_ref(&memory);
        let load = crate::kernel::OldMachineTerm::read_named(
            ProgramPoint::at(&retained_state),
            pointer.clone(),
            crate::kernel::LoadKind::Int32,
        );
        let value = Term::ProgramValue(ProgramValue::Int64(load.clone()).into());
        // A read named at a point reads its own kind's bytes: the wider
        // carrier around it reads no more memory.
        assert_eq!(
            current_memory_loads_in_term(&value, &memory).unwrap(),
            vec![(pointer.clone(), 4)]
        );

        let integer = SharedIntegerTerm::intern(IntegerTerm::Machine(
            SharedMachineIntegerTerm::intern(MachineIntegerType::Int64, load),
        ));
        let condition = Term::Condition(crate::kernel::IntegerComparisonOperator::Equal.written(
            integer,
            SharedIntegerTerm::intern(IntegerTerm::constant_i64(0)),
        ));
        assert_eq!(
            current_memory_loads_in_term(&condition, &memory).unwrap(),
            vec![(pointer, 4)]
        );
    }

    fn conversion_root(
        payload: SharedIntegerTerm,
        format: MachineIntegerType,
    ) -> crate::kernel::KernelTerm {
        let payload = crate::kernel::KernelTermImport::default().integer(&payload);
        crate::kernel::KernelTerm::integer_to_machine(format, payload).unwrap()
    }

    fn observed(root: crate::kernel::KernelTerm, format: MachineIntegerType) -> Term {
        let value = SharedMachineIntegerTerm::from_shared(format, root).unwrap();
        assert!(!value.has_boxed_operand());
        Term::Integer(IntegerTerm::Machine(value).into())
    }

    fn load_payload(memory: &SymbolicMemory, format: MachineIntegerType) -> SharedIntegerTerm {
        let load = IntegerTerm::Machine(SharedMachineIntegerTerm::intern(
            format,
            crate::kernel::OldMachineTerm::read_named(
                ProgramPoint::at(&(crate::kernel::intern_memory_ref(memory))),
                pointer(),
                crate::kernel::LoadKind::Int32,
            ),
        ))
        .into();
        // An Integer conditional has a retained Integer identity. A bare raw
        // machine load still has producer-local identity and correctly stays
        // outside the shared arithmetic storage fragment.
        IntegerTerm::If {
            condition: crate::kernel::StoredConditionTerm::constant(true),
            then_term: load,
            else_term: IntegerTerm::constant_i64(0).into(),
        }
        .into()
    }

    #[test]
    fn shared_conversion_loads_keep_their_read_width_and_state_without_exports() {
        use crate::kernel::{KernelTerm, KernelTermExport, MachineBinaryOp, VerificationSession};
        for format in [
            MachineIntegerType::Int8,
            MachineIntegerType::Int16,
            MachineIntegerType::Int32,
            MachineIntegerType::UInt64,
            MachineIntegerType::Int128,
        ] {
            let _session = VerificationSession::enter();
            let memory = SymbolicMemory::new();
            let other = memory
                .clone()
                .store(pointer(), ProgramValue::Int32(1u32.into()));
            let root = conversion_root(load_payload(&memory, format), MachineIntegerType::Int32);
            let root = KernelTerm::machine_binary_shared(
                MachineIntegerType::Int32,
                MachineBinaryOp::Add,
                [root.clone(), root],
            );
            let term = observed(root, MachineIntegerType::Int32);
            let exports = KernelTermExport::machine_export_count();
            assert_eq!(
                current_memory_loads_in_term(&term, &memory).unwrap(),
                vec![(pointer(), crate::kernel::LoadKind::Int32.byte_width())]
            );
            assert!(
                current_memory_loads_in_term(&term, &other)
                    .unwrap()
                    .is_empty()
            );
            // The intervening query must not cache the historical result.
            assert_eq!(
                current_memory_loads_in_term(&term, &memory).unwrap().len(),
                1
            );
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }

    #[test]
    fn shared_conversion_keeps_opaque_memory_refusal() {
        use crate::kernel::{KernelTermExport, SharedPureApplication, VerificationSession};
        let _session = VerificationSession::enter();
        let payload = IntegerTerm::PureFunctionApplication(SharedPureApplication::intern(
            "opaque".into(),
            vec![],
        ))
        .into();
        let term = observed(
            conversion_root(payload, MachineIntegerType::Int32),
            MachineIntegerType::Int32,
        );
        let exports = KernelTermExport::machine_export_count();
        assert_eq!(
            current_memory_loads_in_term(&term, &SymbolicMemory::new()).unwrap_err(),
            "opaque integer function may hide a current memory load"
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn opaque_boolean_call_refuses_current_loads_in_guard_and_cast() {
        use crate::kernel::{KernelTerm, KernelType, StoredConditionTerm, VerificationSession};
        let _session = VerificationSession::enter();
        let call = KernelTerm::checked_call(KernelType::Bool, "hidden_read".into(), vec![]);
        let root =
            KernelTerm::boolean_equal_raw([KernelTerm::boolean_literal(false), call.clone()]);
        let stored = StoredConditionTerm::from_root(root.clone()).unwrap();
        let cast = OldMachineTerm::BoolCast {
            to: MachineIntegerType::UInt8,
            value: stored.clone(),
        };
        let memory = SymbolicMemory::new();
        let refusal = "opaque Click function may hide a current memory load";
        for guard in [
            Term::Condition(StoredConditionTerm::from_root(call).unwrap()),
            Term::Condition(stored),
        ] {
            assert_eq!(
                current_memory_loads_in_term(&guard, &memory).unwrap_err(),
                refusal
            );
        }
        assert_eq!(
            collect_bitvector_memory_loads(
                &cast,
                &memory,
                &mut vec![],
                Some(1),
                &mut BTreeSet::new()
            )
            .unwrap_err(),
            refusal
        );
    }

    #[test]
    fn shared_fold_endpoints_keep_memory_dependencies() {
        use crate::kernel::{KernelTermExport, VerificationSession};
        let _session = VerificationSession::enter();
        let memory = SymbolicMemory::new();
        let root = conversion_root(
            load_payload(&memory, MachineIntegerType::UInt64),
            MachineIntegerType::UInt64,
        );
        let endpoint = SharedIntegerRangeEndpoint::intern(OldMachineTerm::var(Variable(995001)))
            .with_shared_operand(root.with_machine_observation_type(MachineIntegerType::Int32))
            .unwrap();
        assert!(!endpoint.machine_operand().has_boxed_operand());
        let exports = KernelTermExport::machine_export_count();
        let fold = Term::Integer(
            IntegerTerm::RangeFold {
                index: IntegerRangeFoldIndex::UInt64 {
                    start: endpoint.clone(),
                    end: endpoint,
                },
                initial: IntegerTerm::constant_i64(0).into(),
                accumulator: Variable(995002),
                item: Variable(995003),
                body: IntegerTerm::constant_i64(0).into(),
            }
            .into(),
        );
        assert_eq!(
            current_memory_loads_in_term(&fold, &memory).unwrap(),
            vec![(pointer(), 4)]
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    mod scaling_tests {
        use super::*;
        include!("../scaling_tests/kernel/assumptions/dynamic_current_load_tests.rs");
    }

    #[test]
    fn opaque_click_function_carrier_is_rejected() {
        let memory = SymbolicMemory::new();
        let term = Term::Bitvector32(
            OldMachineTerm::ClickFunctionApplication {
                name: "opaque".into(),
                arguments: Vec::new(),
            }
            .into(),
        );
        assert!(current_memory_loads_in_term(&term, &memory).is_err());
    }
}

/// An arithmetic overflow question whose two operands are load variables
/// reading one cell, as `a -= a` reads `this->size` and `other.size` when
/// `other` is `*this`: the operands are one value, so the question is asked
/// of that value with itself. Two registry lookups, one pointer decision in
/// the graph, and exact cell lookups; nothing is searched.
fn aliased_overflow_operands(
    graph: &super::difference_graph::DifferenceGraph,
    ty: MachineIntegerType,
    operation: OverflowOperation,
    [a, b]: [MachineOperandView<'_>; 2],
) -> Option<bool> {
    use super::machine_integer::{Operation, representation};
    let operation = Operation::from_overflow(operation)?;
    if !representation::has_overflow_test(ty) {
        return None;
    }
    let (left, right) = (a.variable()?, b.variable()?);
    if left == right
        || !crate::kernel::eval::is_load_variable(left)
        || !crate::kernel::eval::is_load_variable(right)
        || crate::kernel::registered_load_kind_for_variable(left)?
            != crate::kernel::registered_load_kind_for_variable(right)?
    {
        return None;
    }
    let (left_memory, left_pointer) = crate::kernel::registered_load_for_variable(left)?;
    let (right_memory, right_pointer) = crate::kernel::registered_load_for_variable(right)?;
    let same_cell = graph.decide_address_equality(&left_pointer, &right_pointer) == Some(true)
        || (left_pointer.base == right_pointer.base
            && graph.decide_offset_equality(&left_pointer.offset, &right_pointer.offset)
                == Some(true));
    // The two states agree at the cell when they are one state, or
    // when one materialized the other's read there (`this->size` read
    // first, then `other.size` from a state that records it): an exact
    // cell lookup each way.
    let holds = |memory: &SharedMemory, pointer: &Address, variable: &Variable| {
        matches!(
            memory.known_value(pointer),
            Some(ProgramValue::Int32(OldMachineTerm::RetainedVariable(held))
                | ProgramValue::Int64(OldMachineTerm::RetainedVariable(held))
                | ProgramValue::UInt64(OldMachineTerm::RetainedVariable(held))) if *held.variable() == *variable
        )
    };
    if !same_cell
        || !(left_memory == right_memory
            || holds(&right_memory, &left_pointer, left)
            || holds(&left_memory, &right_pointer, right))
    {
        return None;
    }
    let itself = StoredConditionTerm::written_overflow(ty, operation.overflow_kind(), [a, a]);
    graph.decide_stored(&itself)
}

/// `proposition` with exact machine observations read in their native carrier.
/// Shared operands remain retained comparisons; this does not export their
/// arithmetic prefixes. A comparison whose native form folds to a constant,
/// such as a type-range bound, keeps its Integer form. The walk visits each
/// connective once and never consults facts.
pub(crate) fn canonical_observation_form(proposition: &Proposition) -> Proposition {
    observation_comparison_form(proposition)
}

fn observation_comparison_form(proposition: &Proposition) -> Proposition {
    crate::instrumentation::record_deterministic_work(1);
    match proposition {
        Proposition::ConditionIs(condition, value) => {
            if let Some(KernelTermNode::IntegerCompare { arguments, .. }) =
                condition.root().map(KernelTerm::node)
                && arguments.iter().any(|argument| {
                    matches!(
                        argument.node(),
                        KernelTermNode::IntegerOperation { .. } | KernelTermNode::Variable(_)
                    )
                })
            {
                // A structural machine comparison needs observations or
                // literals. Arithmetic and variables keep their Integer form.
                return proposition.clone();
            }
            let Some((operator, operands)) =
                super::machine_integer::comparison::written_integer_comparison(
                    condition.producer_view(),
                )
            else {
                return proposition.clone();
            };
            match super::machine_integer::comparison::structural_comparison_from_integer_operands(
                operator,
                operands.each_ref(),
                *value,
            )
            .map(|view| view.retained_condition())
            {
                Some((condition, truth)) if condition.producer_view().constant().is_none() => {
                    Proposition::condition_is(condition, truth)
                }
                _ => proposition.clone(),
            }
        }
        Proposition::Not(inner) => Proposition::Not(Box::new(observation_comparison_form(inner))),
        Proposition::And(left, right) => Proposition::And(
            Box::new(observation_comparison_form(left)),
            Box::new(observation_comparison_form(right)),
        ),
        Proposition::Or(left, right) => Proposition::Or(
            Box::new(observation_comparison_form(left)),
            Box::new(observation_comparison_form(right)),
        ),
        Proposition::Implies(left, right) => Proposition::Implies(
            Box::new(observation_comparison_form(left)),
            Box::new(observation_comparison_form(right)),
        ),
        other => other.clone(),
    }
}

/// The native comparison fact that an Integer comparison fact of exact
/// observations of one machine type holds exactly when it does
/// (`native_comparison_from_integer_operands`), or `None` for any other fact.
pub(crate) fn native_reading_of_integer_observation_fact(
    proposition: &Proposition,
) -> Option<Proposition> {
    let (operator, operands, value) = proposition.written_integer_comparison()?;
    let (native, truth) =
        super::machine_integer::comparison::native_comparison_from_integer_operands(
            operator,
            operands.each_ref(),
            value,
        )?
        .boxed_condition()?;
    Some(Proposition::condition_is(native, truth))
}

/// The two spellings of one non-strict Integer order, `a <= b` and
/// `b >= a`; any other condition alone.
fn integer_order_spellings(
    condition: &StoredConditionTerm,
) -> impl Iterator<Item = StoredConditionTerm> + '_ {
    use crate::kernel::IntegerComparisonOperator::{GreaterEqual, LessEqual};
    let mirror = || {
        let (operator, [left, right]) =
            super::machine_integer::comparison::written_integer_comparison(
                condition.producer_view(),
            )?;
        let reversed = match operator {
            LessEqual => GreaterEqual,
            GreaterEqual => LessEqual,
            _ => return None,
        };
        Some(reversed.written_lookup(&right, &left))
    };
    std::iter::once(condition.clone()).chain(std::iter::once_with(mirror).flatten())
}

#[cfg(test)]
mod integer_observation_tests {
    use super::*;
    use crate::kernel::IntegerComparisonOperator as Op;
    use crate::kernel::machine_integer::comparison::integer_observations_of_native_comparison;
    use crate::kernel::primitives::IntegerTerm;
    use num_bigint::BigInt;

    #[test]
    fn fresh_known_observation_lookups_keep_arithmetic_shared() {
        use crate::kernel::machine_integer::{
            Relation,
            comparison::{ComparisonOperand, NativeComparisonView},
        };
        use crate::kernel::{
            KernelTerm, KernelTermExport, KernelType, MachineBinaryOp as Op,
            SharedMachineIntegerTerm,
        };
        for relation in [
            Relation::Equal,
            Relation::NotEqual,
            Relation::Less,
            Relation::LessEqual,
        ] {
            let _session = crate::kernel::VerificationSession::enter();
            let ty = MachineIntegerType::Int32;
            let variable =
                |id| KernelTerm::variable(KernelType::Program(ty.program_type()), Variable(id));
            let root = KernelTerm::machine_binary_shared(
                ty,
                Op::Multiply,
                [variable(974001), variable(974002)],
            );
            let other = variable(974003);
            let read = NativeComparisonView {
                format: ty,
                relation,
                operands: [root, other].map(|root| {
                    ComparisonOperand::Observation(
                        SharedMachineIntegerTerm::from_shared(ty, root).unwrap(),
                    )
                }),
            };
            let condition = read.integer_condition();
            let empty = PureFactContext::new();
            let exports = KernelTermExport::machine_export_count();
            for value in [false, true] {
                let fact = Proposition::condition_is(condition.clone(), value);
                assert!(!empty.contains_known(&fact));
                let held = empty.clone().assume_proposition(fact.clone());
                assert!(held.contains_known(&fact));
                assert!(
                    !held.contains_known(&Proposition::condition_is(condition.clone(), !value))
                );
                assert!(!empty.contains_known(&fact));
            }
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }

    /// A native comparison over a computed operand, `x * y < z`, reads over
    /// Integers as the comparison of its operands' observations, for either
    /// truth value: a native goal of computed operands is checked through that
    /// reading. A comparison of two atoms is its own reading.
    #[test]
    fn a_native_comparison_of_computed_operands_reads_as_its_observations() {
        use crate::kernel::machine_integer::comparison::{
            integer_readings_with_promotions, observation_reading,
        };
        use crate::kernel::{KernelTerm, KernelType, MachineBinaryOp, MachineOperandView as V};
        let _session = crate::kernel::VerificationSession::enter();
        let ty = MachineIntegerType::Int32;
        let variable =
            |id| KernelTerm::variable(KernelType::Program(ty.program_type()), Variable(id));
        let product = KernelTerm::machine_binary_shared(
            ty,
            MachineBinaryOp::Multiply,
            [variable(975001), variable(975002)],
        );
        let bound = variable(975003);
        for relation in [CompareRelation::LessThan, CompareRelation::Equal] {
            let operands = [V::Shared(&product), V::Shared(&bound)];
            let native = StoredConditionTerm::machine_compare_views(ty, relation, operands);
            assert!(native.producer_view().comparison().is_some());
            let reading = observation_reading(ty, relation, operands)
                .expect("a computed operand has an observation reading");
            assert!(reading.producer_view().comparison().is_none());
            for value in [true, false] {
                let readings = integer_readings_with_promotions(&Proposition::condition_is(
                    native.clone(),
                    value,
                ));
                assert!(
                    readings.contains(&Proposition::condition_is(reading.clone(), value)),
                    "{relation:?} {value}"
                );
                assert!(!readings.contains(&Proposition::condition_is(reading.clone(), !value)));
            }
        }
        let atoms = [V::Shared(&bound), V::Shared(&variable(975004))];
        assert!(observation_reading(ty, CompareRelation::LessThan, atoms).is_none());
    }

    fn observe(ty: MachineIntegerType, variable: u64) -> SharedIntegerTerm {
        IntegerTerm::from_machine(ty, OldMachineTerm::var(Variable(variable)))
            .expect("a machine variable has an exact observation")
            .into()
    }

    fn constant(value: i64) -> SharedIntegerTerm {
        IntegerTerm::Constant(BigInt::from(value)).into()
    }

    #[test]
    fn compound_numeric_comparison_views_match_their_sources() {
        let _session = crate::kernel::VerificationSession::enter();
        let make = |n: i64| {
            Proposition::Or(
                Box::new(Proposition::condition_is(
                    crate::kernel::IntegerComparisonOperator::NotEqual.written(
                        observe(MachineIntegerType::Int32, 850),
                        IntegerTerm::Subtract(constant(n), constant(n + 2147483648)).into(),
                    ),
                    true,
                )),
                Box::new(Proposition::condition_is(
                    StoredConditionTerm::int32_equal(
                        OldMachineTerm::var(Variable(851)),
                        OldMachineTerm::constant(u32::MAX),
                    ),
                    false,
                )),
            )
        };
        let first = make(0);
        let second = make(1);
        let view = Proposition::Or(
            Box::new(Proposition::condition_is(
                StoredConditionTerm::int32_equal(
                    OldMachineTerm::var(Variable(850)),
                    OldMachineTerm::constant(i32::MIN as u32),
                ),
                false,
            )),
            Box::new(Proposition::condition_is(
                StoredConditionTerm::int32_equal(
                    OldMachineTerm::var(Variable(851)),
                    OldMachineTerm::constant(u32::MAX),
                ),
                false,
            )),
        );
        assert_ne!(first, view);
        let mut context = PureFactContext::new();
        context.insert_proposition_fact(first.clone());
        context.insert_proposition_fact(second.clone());
        assert!(context.contains_proposition_fact(&view));
        assert!(context.prop_facts.contains(&first));
        assert!(!context.prop_facts.contains(&view));
    }

    #[test]
    fn native_facts_close_exact_integer_observation_queries_in_the_same_scope() {
        use crate::kernel::IntegerComparisonOperator as Op;
        let comparisons = [
            Op::Equal,
            Op::NotEqual,
            Op::LessThan,
            Op::LessEqual,
            Op::GreaterThan,
            Op::GreaterEqual,
        ];
        for ty in [
            MachineIntegerType::Int32,
            MachineIntegerType::UInt32,
            MachineIntegerType::Int64,
            MachineIntegerType::UInt64,
        ] {
            for comparison in comparisons {
                for truth in [false, true] {
                    let condition = comparison.written(observe(ty, 801), observe(ty, 803));
                    let goal = Proposition::condition_is(condition.clone(), truth);
                    let Some(Proposition::ConditionIs(native, native_truth)) =
                        native_reading_of_integer_observation_fact(&goal)
                    else {
                        panic!("expected native observation")
                    };
                    let parent = PureFactContext::new();
                    let child = parent.clone().assume_condition_field(native, native_truth);
                    assert!(child.contains_known(&goal));
                    assert!(child.contains_known(&Proposition::Not(Box::new(
                        Proposition::condition_is(condition.clone(), !truth),
                    ))));
                    assert!(!child.contains_assumed_exact(&goal));
                    assert!(!parent.contains_known(&goal));
                    assert!(!child.contains_known(&Proposition::condition_is(condition, !truth)));
                    assert!(!child.contains_known(&Proposition::condition_is(
                        comparison.written(observe(ty, 802), observe(ty, 803)),
                        truth,
                    )));
                }
            }
        }
    }

    #[test]
    fn observation_sources_support_native_queries_without_duplicate_facts() {
        use crate::kernel::IntegerComparisonOperator as Op;
        let comparisons = [
            Op::Equal,
            Op::NotEqual,
            Op::LessThan,
            Op::LessEqual,
            Op::GreaterThan,
            Op::GreaterEqual,
        ];
        for ty in [
            MachineIntegerType::Int8,
            MachineIntegerType::UInt8,
            MachineIntegerType::Int16,
            MachineIntegerType::UInt16,
            MachineIntegerType::Int32,
            MachineIntegerType::UInt32,
            MachineIntegerType::Int64,
            MachineIntegerType::UInt64,
        ] {
            for comparison in comparisons {
                for truth in [false, true] {
                    let condition = comparison.written(observe(ty, 1801), observe(ty, 1803));
                    let source = Proposition::condition_is(condition.clone(), truth);
                    let Some(Proposition::ConditionIs(native, value)) =
                        native_reading_of_integer_observation_fact(&source)
                    else {
                        panic!("expected native observation")
                    };
                    let goal = Proposition::condition_is(native.clone(), value);
                    let parent = PureFactContext::new();
                    let child = parent.clone().assume_proposition(source.clone());
                    assert!(child.contains_assumed_exact(&source));
                    assert!(!child.contains_assumed_exact(&goal));
                    assert!(child.contains_proposition_fact(&goal));
                    assert!(child.contains_known(&goal), "{ty:?} {condition:?} {truth}");
                    assert_eq!(
                        child.decide_boolean_operand(native.producer_view()),
                        Some(value)
                    );
                    assert!(child.contains_known(&Proposition::Not(Box::new(
                        Proposition::condition_is(native.clone(), !value)
                    ))));
                    assert!(!parent.contains_known(&goal));
                    assert!(!child.contains_known(&Proposition::condition_is(native, !value)));
                }
            }
        }
    }

    #[test]
    fn narrow_observation_orders_support_their_promoted_reading() {
        for ty in [
            MachineIntegerType::Int8,
            MachineIntegerType::UInt8,
            MachineIntegerType::Int16,
            MachineIntegerType::UInt16,
        ] {
            let source = Op::LessThan.written(observe(ty, 1840), observe(ty, 1841));
            let (native, truth) =
                native_comparison_of_integer_observation(source.producer_view(), true).unwrap();
            let promoted = crate::kernel::machine_integer::comparison::narrow_comparison_as_int32(
                native.producer_view(),
            )
            .unwrap();
            let source = Proposition::condition_is(source, true);
            let facts = PureFactContext::new().assume_proposition(source);
            let goal = Proposition::condition_is(promoted.clone(), truth);
            assert!(facts.contains_known(&goal), "{ty:?}");
            assert_eq!(
                facts.decide_boolean_operand(promoted.producer_view()),
                Some(truth)
            );
            assert!(!facts.contains_assumed_exact(&goal));
            assert!(!PureFactContext::new().contains_known(&goal));
        }
    }

    #[test]
    fn folded_signed_add_overflow_cites_the_observed_literal_source() {
        let _session = crate::kernel::VerificationSession::enter();
        let bound = crate::kernel::IntegerComparisonOperator::LessEqual
            .written(observe(MachineIntegerType::UInt64, 1852), uint64_max());
        for truth in [false, true] {
            let source = Proposition::condition_is(bound.clone(), truth);
            let parent = PureFactContext::new();
            let child = parent.clone().assume_proposition(source.clone());
            for (a, overflow) in [(0, false), (i32::MAX as u32, true)] {
                let a = OldMachineTerm::uint32_constant(a);
                let one = OldMachineTerm::constant(1);
                assert_eq!(parent.exact_signed_add_overflow(&a, &one), None);
                let (answer, sources) = collect_consulted_premises(|| {
                    capture_implicit_consulted_premises(|| {
                        child.exact_signed_add_overflow(&a, &one)
                    })
                });
                assert_eq!(answer, Some(truth == overflow));
                assert_eq!(sources, vec![source.clone()]);
            }
        }
    }

    #[test]
    fn observation_contradictions_preserve_native_interoperability() {
        for ty in [
            MachineIntegerType::Int32,
            MachineIntegerType::UInt32,
            MachineIntegerType::Int64,
            MachineIntegerType::UInt64,
        ] {
            let source = Op::Equal.written(observe(ty, 1850), observe(ty, 1851));
            let (native, truth) =
                native_comparison_of_integer_observation(source.producer_view(), true).unwrap();
            let source = Proposition::condition_is(source, true);
            let native_only = PureFactContext::new().assume_condition_field(native, !truth);
            let facts = native_only.clone().assume_proposition(source);
            assert!(facts.is_inconsistent(), "{ty:?}");
            assert!(!native_only.is_inconsistent());
        }
        let bound = crate::kernel::IntegerComparisonOperator::LessEqual
            .written(observe(MachineIntegerType::UInt64, 1852), uint64_max());
        assert!(
            PureFactContext::new()
                .assume_condition_field(bound, false)
                .is_inconsistent()
        );
    }

    #[test]
    fn observation_order_conflicts_keep_additive_rearrangement() {
        let ty = MachineIntegerType::Int32;
        let add =
            |a, b| OldMachineTerm::written_binary(ty, crate::kernel::MachineBinaryOp::Add, a, b);
        let left = add(add(word(1860), word(1861)), word(1862));
        let rearranged = add(word(1861), add(word(1862), word(1860)));
        let source = Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::LessEqual.written(
                IntegerTerm::from_machine(ty, left).unwrap().into(),
                observe(ty, 1863),
            ),
            true,
        );
        let order = PureFactContext::new().assume_condition_field(
            StoredConditionTerm::signed_less_than(word(1863), rearranged),
            true,
        );
        let facts = order.clone().assume_proposition(source);
        assert!(facts.is_inconsistent());
        assert!(!order.is_inconsistent());
    }

    #[test]
    fn observation_exclusion_at_signed_minimum_proves_negation_defined() {
        let x = word(1879);
        let source = Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::NotEqual.written(
                observe(MachineIntegerType::Int32, 1879),
                IntegerTerm::Subtract(constant(-2147483647), constant(1)).into(),
            ),
            true,
        );
        let facts = PureFactContext::new().assume_proposition(source.clone());
        assert_eq!(
            facts.signed_interval_past_exclusions(&x),
            Some((-2147483647, 2147483647))
        );
        let overflow =
            StoredConditionTerm::signed_subtract_overflows(OldMachineTerm::constant(0), x);
        assert_eq!(
            facts.decide_boolean_operand(overflow.producer_view()),
            Some(false)
        );
        for bound in crate::kernel::machine_integer::definedness::integer_bounds_of_definedness(
            &Proposition::condition_is(overflow, false),
        ) {
            let Proposition::ConditionIs(condition, truth) = bound else {
                unreachable!()
            };
            assert_eq!(
                facts.decide_boolean_operand(condition.producer_view()),
                Some(truth)
            );
        }
        assert_eq!(
            PureFactContext::new().signed_interval_past_exclusions(&word(1879)),
            Some((i64::from(i32::MIN), i64::from(i32::MAX)))
        );
    }

    #[test]
    fn observation_equalities_preserve_additive_cancellation() {
        let ty = MachineIntegerType::Int32;
        let sum = |variable| {
            IntegerTerm::from_machine(ty, OldMachineTerm::add(word(variable), word(1872)))
                .unwrap()
                .into()
        };
        let source = Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::Equal.written(sum(1870), sum(1871)),
            true,
        );
        let facts = PureFactContext::new().assume_proposition(source);
        let goal = Proposition::condition_is(
            StoredConditionTerm::int32_equal(word(1870), word(1871)),
            true,
        );
        assert!(facts.contains_known(&goal));
        assert!(!PureFactContext::new().contains_known(&goal));
    }

    #[test]
    fn cancelled_observation_equalities_keep_original_order_endpoints() {
        let ty = MachineIntegerType::Int32;
        let left = OldMachineTerm::add(word(1890), word(1892));
        let right = OldMachineTerm::add(word(1891), word(1892));
        let equality = Op::Equal.written(
            IntegerTerm::from_machine(ty, left.clone()).unwrap().into(),
            IntegerTerm::from_machine(ty, right.clone()).unwrap().into(),
        );
        let order = StoredConditionTerm::signed_less_than(left, right);
        let mut index = contradictions::ContextContradictions::default();
        index.adjust(&order, true);
        index.adjust(&equality, true);
        assert!(index.index(Vec::new).is_contradictory());
        let source = Proposition::condition_is(equality, true);
        let ordered = PureFactContext::new().assume_condition_field(order, true);
        let facts = ordered.clone().assume_proposition(source);
        assert!(facts.is_inconsistent());
        assert!(!ordered.is_inconsistent());
    }

    #[test]
    fn cancelled_observation_disequalities_keep_the_original_source() {
        let ty = MachineIntegerType::Int32;
        let observe_sum = |a, b| {
            IntegerTerm::from_machine(ty, OldMachineTerm::add(a, b))
                .unwrap()
                .into()
        };
        let source = Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::NotEqual.written(
                observe_sum(word(1880), word(1882)),
                observe_sum(word(1881), word(1882)),
            ),
            true,
        );
        let facts = PureFactContext::new().assume_proposition(source);
        let goal = Proposition::condition_is(
            StoredConditionTerm::int32_equal(word(1880), word(1881)),
            false,
        );
        assert!(facts.contains_known(&goal));
        assert!(!facts.contains_assumed_exact(&goal));
        assert!(!PureFactContext::new().contains_known(&goal));
        let impossible = Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::NotEqual.written(
                observe_sum(word(1880), word(1881)),
                observe_sum(word(1881), word(1880)),
            ),
            true,
        );
        let facts = PureFactContext::new().assume_proposition(impossible);
        assert!(facts.is_inconsistent());
    }

    #[test]
    fn shared_bound_premise_selects_written_source() {
        use crate::kernel::machine_integer::comparison::condition_for_operand_views;
        use crate::kernel::{KernelTermImport, MachineOperandView};
        let _session = crate::kernel::VerificationSession::enter();
        let term = OldMachineTerm::sign_cast32(
            MachineIntegerType::UInt32,
            MachineIntegerType::Int32,
            OldMachineTerm::add(word(189131), word(189132)),
        );
        let zero = OldMachineTerm::constant(0);
        let native = StoredConditionTerm::signed_less_equal(zero.clone(), term.clone());
        let source = Proposition::condition_is(native, true);
        let root = KernelTermImport::default()
            .machine_arithmetic(MachineIntegerType::Int32, &term)
            .unwrap();
        let goal = condition_for_operand_views(
            MachineIntegerType::Int32,
            CompareRelation::LessEqual,
            [
                MachineOperandView::Old(&zero),
                MachineOperandView::Shared(&root),
            ],
        );
        let parent = PureFactContext::new();
        let child = parent.clone().assume_proposition(source.clone());
        let select = |context: &PureFactContext| {
            context
                .checked_order_bounds
                .exact_observation_source(goal.producer_view(), true)
        };
        assert_eq!(select(&child), Some(source.clone()));
        assert_eq!(select(&parent), None);
        assert_eq!(select(&child), Some(source.clone()));
        for _ in 0..2 {
            let (_, used) = collect_consulted_premises(|| {
                record_consulted_premises(&child, &Proposition::condition_is(goal.clone(), true));
            });
            assert_eq!(used, vec![source.clone()]);
        }
    }

    #[test]
    fn observation_aliases_retain_each_supporting_source() {
        let x = observe(MachineIntegerType::UInt32, 1810);
        let first = Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::LessEqual.written(x.clone(), constant(100)),
            true,
        );
        let second = Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::GreaterEqual.written(constant(100), x),
            true,
        );
        let goal = Proposition::condition_is(
            StoredConditionTerm::unsigned_less_equal(word(1810), OldMachineTerm::constant(100)),
            true,
        );
        for source in [first, second] {
            let facts = PureFactContext::new().assume_proposition(source);
            assert!(facts.contains_known(&goal));
        }
    }

    #[test]
    fn signed_bound_selection_cites_a_stored_literal_equality() {
        use crate::kernel::proof::arithmetic_special::exact_signed_equality_constant;
        use crate::kernel::{KernelTerm, KernelTermImport};
        let _session = crate::kernel::VerificationSession::enter();
        for (format, width, other_width, constant) in [
            (
                MachineIntegerType::UInt32,
                SignedDefinedWidth::Int32,
                SignedDefinedWidth::Int64,
                OldMachineTerm::uint32_constant(u32::MAX),
            ),
            (
                MachineIntegerType::Int64,
                SignedDefinedWidth::Int64,
                SignedDefinedWidth::Int32,
                OldMachineTerm::int64_constant(-1),
            ),
        ] {
            let term = word(1816);
            let operands = [&constant, &term]
                .map(|operand| KernelTermImport::default().machine(format, operand));
            let condition = StoredConditionTerm::from_root(KernelTerm::boolean_comparison_raw(
                format,
                CompareRelation::Equal,
                operands,
            ))
            .unwrap();
            let source = Proposition::condition_is(condition.clone(), true);
            assert_eq!(
                exact_signed_equality_constant(width, &source, &term),
                Some(-1)
            );
            assert_eq!(
                exact_signed_equality_constant(other_width, &source, &term),
                None
            );

            let facts = PureFactContext::new().assume_proposition(source);
            let selected = facts.signed_constant_bound_facts(width, &term);
            assert!(selected.iter().any(|fact| matches!(fact,
                Proposition::ConditionIs(source, true) if source.root() == condition.root())));
        }
    }

    #[test]
    fn signed_bound_selection_preserves_sources_and_polarity() {
        for (ty, width) in [
            (MachineIntegerType::Int32, SignedDefinedWidth::Int32),
            (MachineIntegerType::Int64, SignedDefinedWidth::Int64),
        ] {
            let first = Proposition::condition_is(
                crate::kernel::IntegerComparisonOperator::GreaterThan
                    .written(observe(ty, 1815), constant(100)),
                false,
            );
            let second = Proposition::condition_is(
                crate::kernel::IntegerComparisonOperator::GreaterEqual
                    .written(constant(100), observe(ty, 1815)),
                true,
            );
            let parent = PureFactContext::new().assume_proposition(first.clone());
            let child = parent.clone().assume_proposition(second.clone());
            let selected = child.signed_constant_bound_facts(width, &word(1815));
            assert_eq!(selected.len(), 1);
            assert!(selected[0] == first || selected[0] == second);
            let second_only = PureFactContext::new().assume_proposition(second.clone());
            assert_eq!(
                second_only.signed_constant_bound_facts(width, &word(1815)),
                vec![second]
            );
            assert_eq!(
                parent.signed_constant_bound_facts(width, &word(1815)),
                vec![first]
            );
        }
    }

    #[test]
    fn observation_equalities_join_native_classes_and_transport_orders() {
        for ty in [
            MachineIntegerType::Int32,
            MachineIntegerType::UInt32,
            MachineIntegerType::Int64,
            MachineIntegerType::UInt64,
        ] {
            let original = Op::Equal.written(observe(ty, 1820), observe(ty, 1821));
            let native = |left, right| {
                native_comparison_of_integer_observation(
                    Op::Equal
                        .written(observe(ty, left), observe(ty, right))
                        .producer_view(),
                    true,
                )
                .unwrap()
                .0
            };
            let source = Proposition::condition_is(original, true);
            let weakened = PureFactContext::new()
                .assume_condition_field(native(1821, 1822), true)
                .assume_condition_field(
                    crate::kernel::IntegerComparisonOperator::LessThan
                        .written(observe(ty, 1820), observe(ty, 1823)),
                    true,
                );
            let facts = weakened.clone().assume_proposition(source);
            let goal = Proposition::condition_is(native(1820, 1822), true);
            assert!(facts.contains_known(&goal), "{ty:?}");
            let order = native_comparison_of_integer_observation(
                Op::LessThan
                    .written(observe(ty, 1822), observe(ty, 1823))
                    .producer_view(),
                true,
            )
            .unwrap()
            .0;
            assert!(
                facts.contains_known(&Proposition::condition_is(order.clone(), true)),
                "{ty:?}"
            );
            assert!(!weakened.contains_known(&goal));
            assert!(!weakened.contains_known(&Proposition::condition_is(order, true)));
        }
    }

    #[test]
    fn a_definedness_bound_over_a_promoted_byte_reads_back_to_its_fact() {
        // `total + (int32)byte`: the byte's `int32` observation is the
        // byte's own, and the bound still names the `int32` overflow fact.
        // The byte is a C narrowing, a value of 8 bits; its promotion is a
        // widening node of its own (rule K8, a relation), which the
        // overflow test reads.
        let byte = OldMachineTerm::Cast {
            spelling: MachineCastSpelling::Generic,
            value: Box::new(OldMachineTerm::var(Variable(821))),
            from: MachineIntegerType::Int32,
            to: MachineIntegerType::UInt8,
        };
        let promoted = OldMachineTerm::machine_integer_cast(
            MachineIntegerType::UInt8,
            MachineIntegerType::Int32,
            byte.clone(),
        );
        let condition = StoredConditionTerm::machine_overflows(
            MachineIntegerType::Int32,
            OverflowOperation::Add,
            OldMachineTerm::var(Variable(822)),
            promoted.clone(),
        );
        let (_, _, [_, right]) = condition.producer_view().overflow().unwrap();
        assert_eq!(right.written_predicate_operand().as_ref(), &promoted);
        let fact = Proposition::condition_is(condition, false);
        let bounds = integer_bounds_of_definedness(&fact);
        assert_eq!(bounds.len(), 2);
        for bound in &bounds {
            assert_eq!(definedness_of_integer_bound(bound).as_ref(), Some(&fact));
        }
    }

    #[test]
    fn a_narrow_observation_is_native_only_for_an_extended_word() {
        // A conversion into 8 bits is a native 8-bit value, so its
        // observation compares as a native 8-bit comparison and reads back
        // exactly.
        let byte = OldMachineTerm::Cast {
            spelling: MachineCastSpelling::Generic,
            value: Box::new(OldMachineTerm::var(Variable(811))),
            from: MachineIntegerType::Int32,
            to: MachineIntegerType::UInt8,
        };
        let observed: SharedIntegerTerm =
            IntegerTerm::from_machine(MachineIntegerType::UInt8, byte.clone())
                .unwrap()
                .into();
        let condition = Op::LessThan.written(observed, constant(255));
        let (native, truth) =
            native_comparison_of_integer_observation(condition.producer_view(), true).unwrap();
        assert_eq!(
            native,
            StoredConditionTerm::machine_compare(
                MachineIntegerType::UInt8,
                CompareRelation::LessThan,
                byte,
                OldMachineTerm::narrow_constant(MachineIntegerType::UInt8, 255)
            )
        );
        assert_eq!(
            integer_observations_of_native_comparison(&Proposition::condition_is(native, truth)),
            vec![Proposition::condition_is(condition, true)]
        );
        // An arbitrary word's byte is not the word: 256 is not below 255,
        // but its byte, 0, is.
        let sum = IntegerTerm::from_machine(
            MachineIntegerType::UInt8,
            binary_node!(
                Int32,
                Add,
                OldMachineTerm::var(Variable(812)),
                OldMachineTerm::constant(1),
            ),
        )
        .unwrap();
        let condition = Op::LessThan.written(sum.into(), constant(255));
        assert!(
            native_comparison_of_integer_observation(condition.producer_view(), true).is_none()
        );
    }

    fn uint32_difference_from(value: i64, variable: u64) -> SharedIntegerTerm {
        IntegerTerm::Subtract(
            constant(value),
            observe(MachineIntegerType::UInt32, variable),
        )
        .into()
    }

    fn uint32_guard(value: u32, left: u64, right: u64) -> StoredConditionTerm {
        StoredConditionTerm::unsigned_less_equal(
            word(left),
            OldMachineTerm::subtract(OldMachineTerm::constant(value), word(right)),
        )
    }

    fn uint64_max() -> SharedIntegerTerm {
        IntegerTerm::Constant(BigInt::from(u64::MAX)).into()
    }

    /// `forall (k: uint64) { antecedent implies word(832) == 0 }`.
    fn quantified_over_k(antecedent: Proposition) -> Proposition {
        crate::kernel::quantifiers::test_forall(
            BinderName::written("k"),
            Variable(830),
            Sort::ProgramInteger(MachineIntegerType::UInt64),
            Proposition::Implies(
                Box::new(antecedent),
                Box::new(Proposition::condition_is(
                    StoredConditionTerm::int32_equal(word(832), OldMachineTerm::constant(0)),
                    true,
                )),
            ),
        )
    }

    #[test]
    fn a_quantified_integer_antecedent_through_an_in_range_sum_files_its_native_reading() {
        // forall k { to_integer(k) < to_integer(len) + 1 implies ... } is
        // forall k { k < len + 1u64 implies ... } once len + 1 cannot wrap.
        let sum: SharedIntegerTerm =
            IntegerTerm::Add(observe(MachineIntegerType::UInt64, 831), constant(1)).into();
        let reading = crate::kernel::IntegerComparisonOperator::LessThan
            .written(observe(MachineIntegerType::UInt64, 830), sum.clone());
        let (native, truth, _) =
            native_comparison_through_integer_operations(reading.producer_view(), true)
                .expect("the sum has a native reading");
        let integer_fact = quantified_over_k(Proposition::condition_is(reading, true));
        let native_fact = quantified_over_k(Proposition::condition_is(native, truth));
        let unbounded = PureFactContext::new().assume_proposition(integer_fact.clone());
        assert!(!unbounded.contains_known(&native_fact));
        let bounded = PureFactContext::new()
            .assume_condition_field(
                crate::kernel::IntegerComparisonOperator::LessEqual.written(sum, uint64_max()),
                true,
            )
            .assume_proposition(integer_fact);
        assert!(bounded.contains_known(&native_fact));
    }

    #[test]
    fn a_quantified_antecedent_bound_that_names_the_binder_files_nothing() {
        // to_integer(k) + 1 <= to_integer(len) needs a bound on k + 1, which
        // differs for each k, so no fact about the context supplies it.
        let sum: SharedIntegerTerm =
            IntegerTerm::Add(observe(MachineIntegerType::UInt64, 830), constant(1)).into();
        let reading = crate::kernel::IntegerComparisonOperator::LessEqual
            .written(sum.clone(), observe(MachineIntegerType::UInt64, 831));
        let (native, truth, _) =
            native_comparison_through_integer_operations(reading.producer_view(), true)
                .expect("the sum has a native reading");
        let context = PureFactContext::new()
            .assume_condition_field(
                crate::kernel::IntegerComparisonOperator::LessEqual.written(sum, uint64_max()),
                true,
            )
            .assume_proposition(quantified_over_k(Proposition::condition_is(reading, true)));
        assert!(
            !context.contains_known(&quantified_over_k(Proposition::condition_is(native, truth)))
        );
    }

    #[test]
    fn an_integer_bound_through_an_in_range_difference_files_the_native_guard() {
        // to_integer(a) <= 4294967295 - to_integer(b) is a <= 4294967295u32 - b:
        // the difference cannot wrap, so no bound is needed.
        let reading = crate::kernel::IntegerComparisonOperator::LessEqual.written(
            observe(MachineIntegerType::UInt32, 1),
            uint32_difference_from(4_294_967_295, 2),
        );
        let (_, _, bounds) =
            native_comparison_through_integer_operations(reading.producer_view(), true).unwrap();
        assert!(bounds.is_empty());
        let context = PureFactContext::new().assume_condition_field(reading, true);
        assert_eq!(
            context.decide_boolean_operand(uint32_guard(u32::MAX, 1, 2).producer_view()),
            Some(true)
        );
    }

    #[test]
    fn a_difference_that_may_wrap_files_the_native_guard_only_with_its_bound() {
        // 4294967294 - to_integer(b) is below zero for b == 4294967295.
        let reading = crate::kernel::IntegerComparisonOperator::LessEqual.written(
            observe(MachineIntegerType::UInt32, 1),
            uint32_difference_from(4_294_967_294, 2),
        );
        let (_, _, bounds) =
            native_comparison_through_integer_operations(reading.producer_view(), true).unwrap();
        assert_eq!(bounds.len(), 1);
        assert!(bounds[0].lower);
        let unbounded = PureFactContext::new().assume_condition_field(reading.clone(), true);
        assert_ne!(
            unbounded.decide_boolean_operand(uint32_guard(u32::MAX - 1, 1, 2).producer_view()),
            Some(true)
        );
        // The bound itself, in either spelling, then supplies the reading.
        for bound in [
            crate::kernel::IntegerComparisonOperator::GreaterEqual
                .written(uint32_difference_from(4_294_967_294, 2), constant(0)),
            crate::kernel::IntegerComparisonOperator::LessEqual
                .written(constant(0), uint32_difference_from(4_294_967_294, 2)),
        ] {
            let bounded = PureFactContext::new()
                .assume_condition_field(bound, true)
                .assume_condition_field(reading.clone(), true);
            assert_eq!(
                bounded.decide_boolean_operand(uint32_guard(u32::MAX - 1, 1, 2).producer_view()),
                Some(true)
            );
        }
        // A guard with a different constant is not this reading.
        let context = PureFactContext::new().assume_condition_field(
            crate::kernel::IntegerComparisonOperator::LessEqual.written(
                observe(MachineIntegerType::UInt32, 1),
                uint32_difference_from(4_294_967_295, 2),
            ),
            true,
        );
        assert_ne!(
            context.decide_boolean_operand(uint32_guard(u32::MAX - 1, 1, 2).producer_view()),
            Some(true)
        );
    }

    #[test]
    fn a_sum_side_needs_its_upper_bound() {
        // to_integer(a) + to_integer(b) <= to_integer(c) reads as the native
        // a + b <= c only once the sum stays in uint32.
        let sum = || -> SharedIntegerTerm {
            IntegerTerm::Add(
                observe(MachineIntegerType::UInt32, 1),
                observe(MachineIntegerType::UInt32, 2),
            )
            .into()
        };
        let reading = crate::kernel::IntegerComparisonOperator::LessEqual
            .written(sum(), observe(MachineIntegerType::UInt32, 3));
        let native = StoredConditionTerm::unsigned_less_equal(
            OldMachineTerm::add(word(1), word(2)),
            word(3),
        );
        let unbounded = PureFactContext::new().assume_condition_field(reading.clone(), true);
        assert_ne!(
            unbounded.decide_boolean_operand(native.producer_view()),
            Some(true)
        );
        let bounded = PureFactContext::new()
            .assume_condition_field(
                crate::kernel::IntegerComparisonOperator::LessEqual
                    .written(sum(), constant(4_294_967_295)),
                true,
            )
            .assume_condition_field(reading, true);
        assert_eq!(
            bounded.decide_boolean_operand(native.producer_view()),
            Some(true)
        );
    }

    #[test]
    fn both_integer_bounds_of_a_signed_difference_file_its_definedness() {
        let overflow = StoredConditionTerm::signed_subtract_overflows(word(1), word(2));
        let upper = crate::kernel::IntegerComparisonOperator::LessEqual
            .written(difference(1, 2), constant(2_147_483_647));
        let lowers = [
            crate::kernel::IntegerComparisonOperator::GreaterEqual
                .written(difference(1, 2), constant(-2_147_483_648)),
            crate::kernel::IntegerComparisonOperator::LessEqual
                .written(constant(-2_147_483_648), difference(1, 2)),
        ];
        let one = PureFactContext::new().assume_condition_field(upper.clone(), true);
        assert_ne!(
            one.decide_boolean_operand(overflow.producer_view()),
            Some(false)
        );
        for lower in lowers {
            let one = PureFactContext::new().assume_condition_field(lower.clone(), true);
            assert_ne!(
                one.decide_boolean_operand(overflow.producer_view()),
                Some(false)
            );
            for (first, second) in [(&upper, &lower), (&lower, &upper)] {
                let both = PureFactContext::new()
                    .assume_condition_field(first.clone(), true)
                    .assume_condition_field(second.clone(), true);
                assert_eq!(
                    both.decide_boolean_operand(overflow.producer_view()),
                    Some(false)
                );
            }
        }
        // A bound one past the range is not the definedness bound.
        let wide = PureFactContext::new()
            .assume_condition_field(
                crate::kernel::IntegerComparisonOperator::LessEqual
                    .written(difference(1, 2), constant(2_147_483_648)),
                true,
            )
            .assume_condition_field(
                crate::kernel::IntegerComparisonOperator::GreaterEqual
                    .written(difference(1, 2), constant(-2_147_483_648)),
                true,
            );
        assert_ne!(
            wide.decide_boolean_operand(overflow.producer_view()),
            Some(false)
        );
    }

    mod scaling_tests {
        use super::*;
        include!("../scaling_tests/kernel/assumptions/integer_observation_tests.rs");
    }

    fn word(variable: u64) -> OldMachineTerm {
        OldMachineTerm::var(Variable(variable))
    }

    fn difference(left: u64, right: u64) -> SharedIntegerTerm {
        IntegerTerm::Subtract(
            observe(MachineIntegerType::Int32, left),
            observe(MachineIntegerType::Int32, right),
        )
        .into()
    }

    #[test]
    fn an_integer_equality_files_its_wrapped_word_equality() {
        // to_integer(a) - to_integer(b) == 0 implies the word a - b is 0.
        let context = PureFactContext::new().assume_condition_field(
            crate::kernel::IntegerComparisonOperator::Equal.written(difference(1, 2), constant(0)),
            true,
        );
        assert_eq!(
            context.decide_boolean_operand(
                StoredConditionTerm::int32_equal(
                    OldMachineTerm::subtract(word(1), word(2)),
                    OldMachineTerm::constant(0)
                )
                .producer_view()
            ),
            Some(true)
        );
    }

    #[test]
    fn a_wrapped_word_equality_does_not_decide_its_integer_equality() {
        // The word a - b can be 0 when the Integer difference is 2^32.
        let context = PureFactContext::new().assume_condition_field(
            StoredConditionTerm::int32_equal(
                OldMachineTerm::subtract(word(1), word(2)),
                OldMachineTerm::constant(0),
            ),
            true,
        );
        assert_ne!(
            context.decide_boolean_operand(
                Op::Equal
                    .written(difference(1, 2), constant(0))
                    .producer_view()
            ),
            Some(true)
        );
    }

    #[test]
    fn an_integer_order_over_arithmetic_files_no_word_fact() {
        let order = Op::LessEqual.written(difference(1, 2), constant(0));
        assert_eq!(
            crate::kernel::machine_integer::modular::wrapped_equality_at(
                MachineIntegerType::UInt32,
                order.producer_view(),
                true
            ),
            None
        );
        let equality = Op::Equal.written(difference(1, 2), constant(0));
        assert_eq!(
            crate::kernel::machine_integer::modular::wrapped_equality_at(
                MachineIntegerType::UInt32,
                equality.producer_view(),
                false
            ),
            None
        );
    }

    #[test]
    fn an_integer_bound_files_its_native_comparison() {
        let context = PureFactContext::new().assume_condition_field(
            crate::kernel::IntegerComparisonOperator::LessEqual
                .written(constant(0), observe(MachineIntegerType::Int32, 1)),
            true,
        );
        assert_eq!(
            context.decide_boolean_operand(
                StoredConditionTerm::signed_less_equal(OldMachineTerm::constant(0), word(1))
                    .producer_view()
            ),
            Some(true)
        );
    }

    #[test]
    fn an_unsigned_bound_files_the_unsigned_comparison() {
        let context = PureFactContext::new().assume_condition_field(
            crate::kernel::IntegerComparisonOperator::LessThan
                .written(observe(MachineIntegerType::UInt32, 1), constant(10)),
            true,
        );
        assert_eq!(
            context.decide_boolean_operand(
                StoredConditionTerm::unsigned_less_than(word(1), OldMachineTerm::constant(10))
                    .producer_view()
            ),
            Some(true)
        );
    }

    #[test]
    fn a_false_comparison_files_its_negation() {
        // not (to_integer(x) < 5) is 5 <= x.
        let context = PureFactContext::new().assume_condition_field(
            crate::kernel::IntegerComparisonOperator::LessThan
                .written(observe(MachineIntegerType::Int32, 1), constant(5)),
            false,
        );
        assert_eq!(
            context.decide_boolean_operand(
                StoredConditionTerm::signed_less_equal(OldMachineTerm::constant(5), word(1))
                    .producer_view()
            ),
            Some(true)
        );
    }

    #[test]
    fn an_integer_disequality_files_a_false_native_equality() {
        let context = PureFactContext::new().assume_condition_field(
            crate::kernel::IntegerComparisonOperator::NotEqual.written(
                observe(MachineIntegerType::Int32, 1),
                observe(MachineIntegerType::Int32, 2),
            ),
            true,
        );
        assert_eq!(
            context.decide_boolean_operand(
                StoredConditionTerm::int32_equal(word(1), word(2)).producer_view()
            ),
            Some(false)
        );
    }

    #[test]
    fn a_native_comparison_reads_back_as_its_integer_observation() {
        for (condition, truth) in [
            (
                Op::LessEqual.written(constant(1), observe(MachineIntegerType::UInt32, 1)),
                true,
            ),
            (
                Op::LessThan.written(
                    observe(MachineIntegerType::Int32, 1),
                    observe(MachineIntegerType::Int32, 2),
                ),
                true,
            ),
            (
                Op::LessEqual.written(observe(MachineIntegerType::UInt64, 1), constant(7)),
                true,
            ),
            (
                Op::Equal.written(observe(MachineIntegerType::Int64, 1), constant(-3)),
                false,
            ),
        ] {
            let (native, native_truth) =
                native_comparison_of_integer_observation(condition.producer_view(), truth).unwrap();
            let fact = Proposition::condition_is(native.clone(), native_truth);
            let lifted = integer_observations_of_native_comparison(&fact);
            assert!(!lifted.is_empty(), "{condition:?}");
            for reading in lifted {
                let Proposition::ConditionIs(reading, reading_truth) = reading else {
                    unreachable!()
                };
                // Each reading files exactly the native fact it came from.
                assert_eq!(
                    native_comparison_of_integer_observation(
                        reading.producer_view(),
                        reading_truth
                    ),
                    Some((native.clone(), native_truth))
                );
            }
        }
        // A native order the forward map spells the other way round, as
        // `x >= 1` is stated beside `1 <= x`, reads back as the same bound.
        let mirrored = Proposition::condition_is(
            crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                MachineIntegerType::Int32,
                CompareRelation::GreaterEqual,
                [&word(1), &OldMachineTerm::constant(1)],
            ),
            true,
        );
        assert!(
            integer_observations_of_native_comparison(&mirrored).contains(
                &Proposition::condition_is(
                    crate::kernel::IntegerComparisonOperator::LessEqual
                        .written(constant(1), observe(MachineIntegerType::Int32, 1)),
                    true,
                )
            )
        );
        // The same holds in the 64-bit unsigned family, at either polarity:
        // `x >= 32u64` and a false `0u64 < x` read as their bounds.
        for (fact, reading) in [
            (
                crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                    MachineIntegerType::UInt64,
                    CompareRelation::GreaterEqual,
                    [&word(1), &OldMachineTerm::uint64_constant(32)],
                ),
                crate::kernel::IntegerComparisonOperator::LessEqual
                    .written(constant(32), observe(MachineIntegerType::UInt64, 1)),
            ),
            (
                crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                    MachineIntegerType::UInt64,
                    CompareRelation::LessThan,
                    [&OldMachineTerm::uint64_constant(0), &word(1)],
                ),
                crate::kernel::IntegerComparisonOperator::LessEqual
                    .written(observe(MachineIntegerType::UInt64, 1), constant(0)),
            ),
        ] {
            let truth = matches!(
                fact.producer_view().comparison(),
                Some((MachineIntegerType::UInt64, CompareRelation::GreaterEqual, _))
            );
            assert_eq!(
                integer_observations_of_native_comparison(&Proposition::condition_is(fact, truth)),
                vec![Proposition::condition_is(reading, true)]
            );
        }
        // Facts other than native comparisons read as nothing.
        assert!(
            integer_observations_of_native_comparison(&Proposition::condition_is(
                crate::kernel::IntegerComparisonOperator::LessEqual
                    .written(constant(1), observe(MachineIntegerType::Int32, 1)),
                true,
            ))
            .is_empty()
        );
    }

    #[test]
    fn shared_comparison_queries_read_native_sources_in_both_polarities() {
        use crate::kernel::machine_integer::comparison::integer_observations_of_native_comparison;
        for ty in [
            MachineIntegerType::Int8,
            MachineIntegerType::UInt8,
            MachineIntegerType::Int16,
            MachineIntegerType::UInt16,
            MachineIntegerType::Int32,
            MachineIntegerType::UInt32,
            MachineIntegerType::Int64,
            MachineIntegerType::UInt64,
        ] {
            for relation in [
                CompareRelation::LessThan,
                CompareRelation::LessEqual,
                CompareRelation::GreaterThan,
                CompareRelation::GreaterEqual,
            ] {
                for truth in [false, true] {
                    let _session = crate::kernel::VerificationSession::enter();
                    let source = StoredConditionTerm::machine_compare(
                        ty,
                        relation,
                        word(994301),
                        word(994302),
                    );
                    let source = Proposition::condition_is(source, truth);
                    let readings = integer_observations_of_native_comparison(&source);
                    assert!(!readings.is_empty(), "{ty:?} {relation:?}");
                    let parent = PureFactContext::new();
                    let child = parent.clone().assume_proposition(source);
                    for reading in readings {
                        let Proposition::ConditionIs(query, value) = reading else {
                            unreachable!()
                        };
                        assert_eq!(
                            parent.decide_boolean_operand(query.producer_view()),
                            None,
                            "{ty:?} {relation:?}"
                        );
                        let (operator, operands) =
                            crate::kernel::machine_integer::comparison::written_integer_comparison(
                                query.producer_view(),
                            )
                            .unwrap();
                        assert!(
                            child.equality_graph.knows_integer_comparison(
                                operator,
                                operands.each_ref(),
                                value
                            ),
                            "{ty:?} {relation:?} {truth}"
                        );
                        assert!(
                            !child.equality_graph.knows_integer_comparison(
                                operator,
                                operands.each_ref(),
                                !value
                            ),
                            "{ty:?} {relation:?} {truth}"
                        );
                        assert_eq!(
                            child.decide_boolean_operand(query.producer_view()),
                            Some(value),
                            "{ty:?} {relation:?} {truth}"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn observation_dispatch_preserves_native_arithmetic_order_rules() {
        let _session = crate::kernel::VerificationSession::enter();
        let x = word(994501);
        let y = word(994502);
        let upper = OldMachineTerm::constant(i32::MAX as u32);
        let context = PureFactContext::new()
            .assume_condition_field(
                StoredConditionTerm::signed_less_than(x.clone(), upper),
                true,
            )
            .assume_condition_field(
                StoredConditionTerm::signed_greater_equal(x.clone(), OldMachineTerm::constant(0)),
                true,
            );
        let plus_one = OldMachineTerm::add(x.clone(), OldMachineTerm::constant(1));
        let cases = [
            StoredConditionTerm::signed_less_than(x.clone(), plus_one.clone()),
            StoredConditionTerm::signed_less_equal(x.clone(), plus_one),
        ];
        for native in cases {
            let expected = context.decide_boolean_operand(native.producer_view());
            assert_eq!(expected, Some(true));
            for reading in
                integer_observations_of_native_comparison(&Proposition::condition_is(native, true))
            {
                let Proposition::ConditionIs(query, value) = reading else {
                    unreachable!()
                };
                assert_eq!(
                    context.decide_boolean_operand(query.producer_view()),
                    Some(value),
                    "{query:?}"
                );
            }
        }
        let constants = PureFactContext::new()
            .assume_condition_field(
                StoredConditionTerm::int32_equal(x.clone(), OldMachineTerm::constant(1)),
                true,
            )
            .assume_condition_field(
                StoredConditionTerm::int32_equal(y.clone(), OldMachineTerm::constant(2)),
                true,
            );
        let native = StoredConditionTerm::signed_less_than(
            OldMachineTerm::add(x, y),
            OldMachineTerm::constant(4),
        );
        assert_eq!(
            constants.decide_boolean_operand(native.producer_view()),
            Some(true)
        );
        for reading in
            integer_observations_of_native_comparison(&Proposition::condition_is(native, true))
        {
            let Proposition::ConditionIs(query, value) = reading else {
                unreachable!()
            };
            assert_eq!(
                constants.decide_boolean_operand(query.producer_view()),
                Some(value),
                "{query:?}"
            );
        }
    }

    #[test]
    fn a_native_fact_decides_its_integer_observation() {
        let context = PureFactContext::new().assume_condition_field(
            StoredConditionTerm::signed_less_equal(word(1), OldMachineTerm::constant(3)),
            true,
        );
        assert_eq!(
            context.decide_boolean_operand(
                Op::LessEqual
                    .written(observe(MachineIntegerType::Int32, 1), constant(3))
                    .producer_view()
            ),
            Some(true)
        );
        assert_eq!(
            context.decide_boolean_operand(
                Op::GreaterThan
                    .written(observe(MachineIntegerType::Int32, 1), constant(3))
                    .producer_view()
            ),
            Some(false)
        );
    }

    #[test]
    fn an_out_of_range_constant_files_nothing() {
        let condition = Op::LessThan.written(
            observe(MachineIntegerType::Int32, 1),
            constant(i64::from(i32::MAX) + 1),
        );
        assert_eq!(
            native_comparison_of_integer_observation(condition.producer_view(), true),
            None
        );
    }

    #[test]
    fn observations_of_different_types_file_nothing() {
        let condition = Op::LessEqual.written(
            observe(MachineIntegerType::Int32, 1),
            observe(MachineIntegerType::UInt32, 2),
        );
        assert_eq!(
            native_comparison_of_integer_observation(condition.producer_view(), true),
            None
        );
    }
}

/// An upper bound on the execution-range variables a context's facts
/// mention, kept as facts are filed without reading a state's contents.
/// Filing a fact takes the ceiling of its written syntax into `base`; a fact
/// that names a state is also queued in `pending`. The first execution
/// that asks takes each queued fact's whole ceiling, states included,
/// and caches the result for this context version; the next fact filed
/// rebases on that result, so each queued fact is taken whole once along a
/// path. Forks share `pending` and the cache until one of them files a fact.
#[derive(Clone, Default)]
pub(super) struct ExecutionVariableCeiling {
    base: Option<Variable>,
    pending: crate::kernel::proof::PersistentSequence<std::sync::Arc<Proposition>>,
    cached: std::sync::Arc<std::sync::OnceLock<Option<Variable>>>,
}

impl std::fmt::Debug for ExecutionVariableCeiling {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("ExecutionVariableCeiling")
            .field("base", &self.base)
            .field("pending", &self.pending.len())
            .finish()
    }
}

impl ExecutionVariableCeiling {
    fn file_proposition(&mut self, proposition: &std::sync::Arc<Proposition>) {
        let (syntax, names_program_point) =
            crate::kernel::reasoning::variable_collection::proposition_syntax_execution_variable_ceiling(
                proposition,
            );
        if let Some(ceiling) = self.cached.get() {
            self.base = self.base.max(*ceiling);
            self.pending = Default::default();
        }
        self.base = self.base.max(syntax);
        if names_program_point {
            self.pending.push(proposition.clone());
        }
        self.cached = std::sync::Arc::new(std::sync::OnceLock::new());
    }

    fn get(&self) -> Option<Variable> {
        use crate::kernel::reasoning::variable_collection::proposition_execution_variable_ceiling;
        *self.cached.get_or_init(|| {
            self.pending
                .iter()
                .map(|fact| {
                    #[cfg(test)]
                    WHOLE_CEILING_FACTS.with(|count| count.set(count.get() + 1));
                    proposition_execution_variable_ceiling(fact)
                })
                .fold(self.base, Option::max)
        })
    }
}

#[cfg(test)]
mod execution_variable_ceiling_tests {
    use super::*;

    fn word(offset: i64) -> Address {
        Address::new(
            AddressBase::Concrete("a".into()),
            AddressOffset::constant(offset),
        )
    }

    fn execution_variable(offset: u64) -> Variable {
        Variable(ExecutionBudget::KERNEL_VARIABLE_BASE + offset)
    }

    /// A fact naming a state whose stored value holds `variable`, though
    /// the fact's own syntax names no variable.
    fn fact_over_state_holding(variable: Variable) -> StoredConditionTerm {
        let memory = SymbolicMemory::new()
            .with_block("a", 8)
            .store(word(0), ProgramValue::Int32(OldMachineTerm::var(variable)));
        crate::kernel::StoredConditionTerm::from_written_machine_comparison(
            MachineIntegerType::Int32,
            CompareRelation::Equal,
            [
                &crate::kernel::OldMachineTerm::read_named(
                    ProgramPoint::at(&(crate::kernel::intern_memory_ref(&memory))),
                    word(4),
                    crate::kernel::LoadKind::Int32,
                ),
                &OldMachineTerm::constant(0),
            ],
        )
    }

    #[test]
    fn the_ceiling_covers_variables_only_a_named_state_holds() {
        let context = PureFactContext::new();
        assert_eq!(context.execution_variable_ceiling(), None);
        let fact = fact_over_state_holding(execution_variable(7));
        let context = context
            .assume_condition_field(fact.clone(), true)
            .assume_proposition(Proposition::condition_is(
                crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                    MachineIntegerType::Int32,
                    CompareRelation::Equal,
                    [
                        &OldMachineTerm::var(execution_variable(3)),
                        &OldMachineTerm::constant(1),
                    ],
                ),
                true,
            ));
        let admitted = context
            .shared_assumed_proposition(&Proposition::condition_is(fact, true))
            .unwrap();
        assert!(
            context
                .execution_variable_ceiling
                .pending
                .iter()
                .any(|queued| std::sync::Arc::ptr_eq(queued, &admitted))
        );
        assert!(context.execution_variable_ceiling() >= Some(execution_variable(7)));
    }

    #[test]
    fn shared_ceiling_keeps_live_load_dependencies_and_execution_id_limits() {
        let _session = crate::kernel::VerificationSession::enter();
        let memory =
            crate::kernel::intern_memory_ref(&SymbolicMemory::new().with_block("a", 8).store(
                word(0),
                ProgramValue::Int32(OldMachineTerm::var(execution_variable(71))),
            ));
        let load = crate::kernel::eval::load_variable_for_exact_cell(
            &crate::kernel::ProgramPoint::starting_at(memory.memory()),
            &word(4),
            LoadKind::Int32,
            4,
        );
        let mut root = KernelTerm::variable(KernelType::Program(ProgramType::Int32), load);
        for variable in [execution_variable(3), Variable(7), Variable(u64::MAX)] {
            root = KernelTerm::machine_binary_shared(
                MachineIntegerType::Int32,
                MachineBinaryOp::Multiply,
                [
                    root,
                    KernelTerm::variable(KernelType::Program(ProgramType::Int32), variable),
                ],
            );
        }
        let observation =
            SharedMachineIntegerTerm::from_shared(MachineIntegerType::Int32, root).unwrap();
        let condition = crate::kernel::IntegerComparisonOperator::LessEqual.condition(
            IntegerTerm::Machine(observation.clone()),
            IntegerTerm::constant_i64(7),
        );
        let exports = KernelTermExport::machine_export_count();
        let (syntax, deferred) = crate::kernel::reasoning::variable_collection::condition_syntax_execution_variable_ceiling(&condition);
        assert_eq!(syntax, Some(execution_variable(3)));
        assert!(deferred);
        let facts = PureFactContext::new().assume_condition_field(condition, true);
        assert_eq!(
            facts.execution_variable_ceiling(),
            Some(execution_variable(71))
        );
        assert!(!observation.has_boxed_operand());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    /// A composition fact's syntax ceiling is read from its context's cached
    /// canonical fact set: it agrees with walking every held fact, and the
    /// context one more fact derives computes only that insertion's path.
    #[test]
    fn composition_ceiling_reads_the_cached_fact_set() {
        let owned = |index: u64| {
            ResourceFact::own_memory(MemoryRange::new(
                Address::symbolic(execution_variable(index)),
                OldMachineTerm::constant(0),
                OldMachineTerm::constant(4),
            ))
        };
        use crate::kernel::reasoning::variable_collection::{
            COLLECTED_RESOURCE_FACTS, collect_proposition_bitvector_variables,
            execution_variable_ceiling, proposition_syntax_execution_variable_ceiling,
        };
        let walked = |proposition: &Proposition| {
            execution_variable_ceiling(Some(false), |variables| {
                collect_proposition_bitvector_variables(proposition, variables)
            })
        };
        for size in [16u64, 64, 256] {
            let resources = (0..size).fold(ResourceContext::new(), |resources, index| {
                resources.unchecked_with_fact(owned(index))
            });
            let composition = Proposition::ResourceComposition(resources.clone());
            let ceiling = proposition_syntax_execution_variable_ceiling(&composition);
            assert_eq!(ceiling, walked(&composition), "size {size}");
            assert_eq!(ceiling, (Some(execution_variable(size - 1)), false));
            let next = Proposition::ResourceComposition(resources.unchecked_with_fact(owned(size)));
            COLLECTED_RESOURCE_FACTS.with(|count| count.set(0));
            let ceiling = proposition_syntax_execution_variable_ceiling(&next);
            assert_eq!(ceiling, (Some(execution_variable(size)), false));
            // A treap path: logarithmic in the held facts, where walking
            // the composition visits all `size + 1` of them.
            let visits = COLLECTED_RESOURCE_FACTS.with(Cell::get);
            assert!(
                visits <= 4 * size.ilog2() as usize,
                "size {size}: {visits} facts visited"
            );
        }
    }

    #[test]
    fn asking_after_every_fact_takes_each_state_fact_whole_once() {
        for size in [8, 32] {
            WHOLE_CEILING_FACTS.with(|count| count.set(0));
            let mut context = PureFactContext::new();
            for index in 0..size {
                context = context.assume_condition_field(
                    fact_over_state_holding(execution_variable(index as u64)),
                    true,
                );
                assert_eq!(
                    context.execution_variable_ceiling(),
                    Some(execution_variable(index as u64))
                );
            }
            assert_eq!(WHOLE_CEILING_FACTS.with(Cell::get), size, "size {size}");
        }
    }
}

#[cfg(test)]
mod framed_opaque_pointer_entry_tests {
    use super::*;
    mod scaling_tests {
        include!("../scaling_tests/kernel/assumptions/framed_opaque_pointer_entry_tests.rs");
    }
}

#[cfg(test)]
mod annotated_numeric_pointer_condition_tests {
    use super::*;

    #[test]
    fn address_conditions_ignore_annotations_without_equating_pointer_domains() {
        use crate::kernel::effective_type::{CAccessClass, CScalarClass};
        let _session = crate::kernel::VerificationSession::enter();
        let p = Address::symbolic(Variable(995_100));
        let q = Address::symbolic(Variable(995_101));
        let address = |p: Address| {
            OldMachineTerm::object_pointer_address(p, Some(CAccessClass::Scalar(CScalarClass::Int)))
        };
        let source = StoredConditionTerm::uint64_equal(address(p.clone()), address(q.clone()));
        let target =
            crate::kernel::eval::program_pointer_comparison_condition(p.clone(), q.clone());
        for value in [false, true] {
            let context = PureFactContext::new().assume_condition_field(source.clone(), value);
            assert_eq!(context.stored_difference_decision(&target), Some(value));
            assert!(!context.pointer_provenance_match(
                &Pointer::new(p.clone(), ProgramType::Int32Pointer),
                &Pointer::new(q.clone(), ProgramType::Int32Pointer)
            ));
            assert_eq!(
                PureFactContext::new().stored_difference_decision(&target),
                None
            );
        }
    }
}

#[cfg(test)]
mod decided_algebraic_if_tests;

#[cfg(test)]
mod bool_sort_tests;

/// The order facts of a context, each filed as its own condition under the
/// lower end an order walk follows it from. The exact order walks
/// (`has_exact_order_path`, `exact_signed_order_path_evidence`,
/// `exact_wide_order_path_evidence`) read only the edges a node can take
/// from here, instead of every order fact at every node.
///
/// An `int32` fact `lower < upper` (or `<=`, after
/// [`condition_as_order_fact`]'s normalization) is filed under its written
/// `lower` and its canonical form; when `lower` is a constant also under
/// its value, so a constant
/// node finds every edge whose lower end is a constant at least as large by
/// one range read; and when `lower` is a load also under its pointer and
/// kind, the only loads memory-derivation bridging relates to it. When
/// `upper` is a constant or a load the fact is also filed under its value,
/// or under that load's pointer and kind, and every fact under its written
/// `upper`: the backward walks from a path's end follow these. A 64-bit
/// or `uint32` fact is filed under its canonical lower end, per format
/// (`WIDE_ORDER_FORMATS`), as the format-indexed walk matches.
#[derive(Clone, Debug, Default)]
pub(crate) struct OrderFactsByLower {
    written: crate::persistent::PersistentMap<
        checked_scalar_facts::ScalarOperandKey,
        crate::persistent::PersistentSet<StoredConditionTerm>,
    >,
    canonical: crate::persistent::PersistentMap<
        checked_scalar_facts::ScalarOperandKey,
        crate::persistent::PersistentSet<StoredConditionTerm>,
    >,
    constant: imbl::OrdMap<i64, imbl::OrdSet<StoredConditionTerm>>,
    constant_upper: imbl::OrdMap<i64, imbl::OrdSet<StoredConditionTerm>>,
    written_upper: crate::persistent::PersistentMap<
        checked_scalar_facts::ScalarOperandKey,
        crate::persistent::PersistentSet<StoredConditionTerm>,
    >,
    load: crate::persistent::PersistentMap<
        (Address, LoadKind),
        crate::persistent::PersistentSet<StoredConditionTerm>,
    >,
    upper_load: crate::persistent::PersistentMap<
        (Address, LoadKind),
        crate::persistent::PersistentSet<StoredConditionTerm>,
    >,
    wide: [crate::persistent::PersistentMap<
        checked_scalar_facts::ScalarOperandKey,
        crate::persistent::PersistentSet<StoredConditionTerm>,
    >; 3],
}

impl OrderFactsByLower {
    fn adjust(&mut self, condition: &StoredConditionTerm, value: bool) {
        fn file<K: Ord + Clone>(
            index: &mut crate::persistent::PersistentMap<
                K,
                crate::persistent::PersistentSet<StoredConditionTerm>,
            >,
            key: K,
            condition: &StoredConditionTerm,
        ) {
            let filed = index.get(&key).cloned().unwrap_or_default();
            let filed = filed.with_value(condition.clone());
            *index = if filed.is_empty() {
                index.without_key(&key)
            } else {
                index.with_inserted(key, filed)
            };
        }
        use checked_scalar_facts::ScalarOperandKey as Key;
        let Some(view) = retained_order_bounds::order_view(condition.producer_view(), value) else {
            return;
        };
        let lower = view.operands[0].operand_view();
        if view.format == MachineIntegerType::Int32 {
            if let Some(constant) = lower.word32_constant().map(|bits| i64::from(bits as i32)) {
                let mut filed = self.constant.get(&constant).cloned().unwrap_or_default();
                filed.insert(condition.clone());

                if filed.is_empty() {
                    self.constant.remove(&constant);
                } else {
                    self.constant.insert(constant, filed);
                }
            }
            if let Some((_, pointer, kind)) = lower.read() {
                file(&mut self.load, (pointer.clone(), kind), condition);
            }
            let upper = view.operands[1].operand_view();
            if let Some(constant) = upper.word32_constant().map(|bits| i64::from(bits as i32)) {
                let mut filed = self
                    .constant_upper
                    .get(&constant)
                    .cloned()
                    .unwrap_or_default();
                filed.insert(condition.clone());
                self.constant_upper.insert(constant, filed);
            }
            if let Some((_, pointer, kind)) = upper.read() {
                file(&mut self.upper_load, (pointer.clone(), kind), condition);
            }
            file(
                &mut self.written_upper,
                Key::for_format(view.format, upper),
                condition,
            );
            file(
                &mut self.canonical,
                Key::canonical(view.format, lower),
                condition,
            );
            file(
                &mut self.written,
                Key::for_format(view.format, lower),
                condition,
            );
        } else if let Some(kind) = condition_reasoning::WIDE_ORDER_FORMATS
            .iter()
            .position(|format| *format == view.format)
        {
            file(
                &mut self.wide[kind],
                Key::canonical(view.format, lower),
                condition,
            );
        }
    }

    /// The `int32` order facts written with lower end `lower`.
    pub(in crate::kernel) fn written_from_view<'a>(
        &'a self,
        lower: crate::kernel::MachineOperandView<'_>,
    ) -> impl Iterator<Item = &'a StoredConditionTerm> + use<'a> {
        self.written
            .get(&checked_scalar_facts::ScalarOperandKey::for_format(
                MachineIntegerType::Int32,
                lower,
            ))
            .into_iter()
            .flat_map(crate::persistent::PersistentSet::iter)
            .inspect(|_| crate::instrumentation::record_deterministic_work(1))
    }

    /// The `int32` order facts whose lower end has canonical form
    /// `canonical`.
    pub(crate) fn canonical_from<'a>(
        &'a self,
        canonical: &OldMachineTerm,
    ) -> impl Iterator<Item = &'a StoredConditionTerm> + 'a {
        self.canonical
            .get(&checked_scalar_facts::ScalarOperandKey::for_format(
                MachineIntegerType::Int32,
                crate::kernel::MachineOperandView::Old(canonical),
            ))
            .into_iter()
            .flat_map(crate::persistent::PersistentSet::iter)
            .inspect(|_| crate::instrumentation::record_deterministic_work(1))
    }

    /// The `int32` order facts whose lower end is a constant at least
    /// `constant`.
    pub(crate) fn constant_at_least(
        &self,
        constant: i64,
    ) -> impl Iterator<Item = &StoredConditionTerm> {
        self.constant
            .range(constant..)
            .flat_map(|(_, filed)| filed.iter())
            .inspect(|_| crate::instrumentation::record_deterministic_work(1))
    }

    /// The `int32` order facts whose lower end is a load of `pointer` as
    /// `kind`, at any state.
    pub(crate) fn loads_of<'a>(
        &'a self,
        pointer: &Address,
        kind: LoadKind,
    ) -> impl Iterator<Item = &'a StoredConditionTerm> + 'a {
        self.load
            .get(&(pointer.clone(), kind))
            .into_iter()
            .flat_map(crate::persistent::PersistentSet::iter)
            .inspect(|_| crate::instrumentation::record_deterministic_work(1))
    }

    /// The `int32` order facts written with upper end `upper`.
    pub(in crate::kernel) fn written_to<'a>(
        &'a self,
        upper: &checked_scalar_facts::ScalarOperandKey,
    ) -> impl Iterator<Item = &'a StoredConditionTerm> + use<'a> {
        self.written_upper
            .get(upper)
            .into_iter()
            .flat_map(crate::persistent::PersistentSet::iter)
            .inspect(|_| crate::instrumentation::record_deterministic_work(1))
    }

    /// The `int32` order facts whose upper end is a constant in `range`.
    pub(crate) fn constant_upper_in(
        &self,
        range: impl std::ops::RangeBounds<i64>,
    ) -> impl Iterator<Item = &StoredConditionTerm> {
        self.constant_upper
            .range(range)
            .flat_map(|(_, filed)| filed.iter())
            .inspect(|_| crate::instrumentation::record_deterministic_work(1))
    }

    /// The `int32` order facts whose upper end is a constant at most
    /// `constant`.
    pub(crate) fn constant_at_most(
        &self,
        constant: i64,
    ) -> impl Iterator<Item = &StoredConditionTerm> {
        self.constant_upper
            .range(..=constant)
            .flat_map(|(_, filed)| filed.iter())
            .inspect(|_| crate::instrumentation::record_deterministic_work(1))
    }

    /// The `int32` order facts whose upper end is a load of `pointer` as
    /// `kind`, at any state.
    pub(crate) fn loads_below<'a>(
        &'a self,
        pointer: &Address,
        kind: LoadKind,
    ) -> impl Iterator<Item = &'a StoredConditionTerm> + 'a {
        self.upper_load
            .get(&(pointer.clone(), kind))
            .into_iter()
            .flat_map(crate::persistent::PersistentSet::iter)
            .inspect(|_| crate::instrumentation::record_deterministic_work(1))
    }

    /// The order facts at `format`, one of
    /// [`condition_reasoning::WIDE_ORDER_FORMATS`], whose lower end has
    /// canonical form `lower`.
    pub(in crate::kernel) fn wide_from<'a>(
        &'a self,
        format: MachineIntegerType,
        lower: &checked_scalar_facts::ScalarOperandKey,
    ) -> impl Iterator<Item = &'a StoredConditionTerm> + 'a {
        let kind = condition_reasoning::WIDE_ORDER_FORMATS
            .iter()
            .position(|wide| *wide == format);
        kind.and_then(|kind| self.wide[kind].get(lower))
            .into_iter()
            .flat_map(crate::persistent::PersistentSet::iter)
            .inspect(|_| crate::instrumentation::record_deterministic_work(1))
    }
}

/// A hash of an offset's structure that two state-equivalent offsets
/// (`address_offsets_state_equivalent`) always share: every
/// literal load stands for its kind alone, since two loads of one kind at
/// proven-equal addresses may match whatever their pointers and states,
/// and a sum's operands are taken in either order. Unequal offsets may
/// share one too; the shape only narrows the facts to check.
pub(in crate::kernel) fn offset_state_shape(offset: &AddressOffset) -> u64 {
    use std::hash::{Hash, Hasher};
    let mut hasher = std::collections::hash_map::DefaultHasher::new();
    match offset.view() {
        OffsetView::Int32Scaled { index, byte_width } => (
            0u8,
            byte_width,
            operand_fingerprint(
                index.operand_view(),
                OperandFingerprintPolicy::MemoryState(true),
            ),
        )
            .hash(&mut hasher),
        OffsetView::Add(left, right) => {
            let (left, right) = (offset_state_shape(left), offset_state_shape(right));
            (1u8, left.min(right), left.max(right)).hash(&mut hasher)
        }
        _ => (2u8, offset).hash(&mut hasher),
    }
    hasher.finish()
}

/// A shape a universal fact's conclusion takes, read through its binders,
/// implications and conjunctions. Two conditions `condition_matches` can
/// relate share one, and so do two propositions that are alpha-equivalent
/// or equal up to proven terms, so an instantiation or a match against a
/// goal reads only the universals filed under the goal's shape.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(in crate::kernel) enum UniversalConclusionKey {
    /// An `int32` equality.
    Equal,
    /// A strict `int32` order, either way round.
    StrictOrder,
    /// A non-strict `int32` order, either way round.
    Order,
    /// Signed `int32` addition overflow.
    OverflowAdd,
    /// A mathematical integer equality.
    IntegerEqual,
    /// A pointer value equality.
    PointerEqual,
    /// A pointer offset equality.
    OffsetEqual,
    /// Any other condition, which matches only itself.
    OtherCondition,
    /// A loadability fact.
    Loadable,
    /// A universal with none of the shapes above.
    Other,
}

impl UniversalConclusionKey {
    /// The shape `condition_matches` relates `condition` within.
    pub(in crate::kernel) fn of_condition(
        condition: crate::kernel::BooleanOperandView<'_>,
    ) -> Self {
        use crate::kernel::{
            BooleanOperandView as View, IntegerComparisonOperator, KernelTermNode as Node,
        };
        if let Some((format, relation, _)) = condition.comparison() {
            return match (format, relation) {
                (
                    MachineIntegerType::Int32 | MachineIntegerType::UInt32,
                    CompareRelation::Equal,
                ) => Self::Equal,
                (
                    MachineIntegerType::Int32,
                    CompareRelation::LessThan | CompareRelation::GreaterThan,
                ) => Self::StrictOrder,
                (
                    MachineIntegerType::Int32,
                    CompareRelation::LessEqual | CompareRelation::GreaterEqual,
                ) => Self::Order,
                _ => Self::OtherCondition,
            };
        }
        if matches!(
            condition.overflow(),
            Some((MachineIntegerType::Int32, OverflowOperation::Add, _))
        ) {
            return Self::OverflowAdd;
        }
        if condition.integer_comparison_operator() == Some(IntegerComparisonOperator::Equal) {
            return Self::IntegerEqual;
        }
        match condition {
            View::Shared(root) => match root.node() {
                Node::PointerEqual(_) => Self::PointerEqual,
                Node::AddressOffsetEqual { .. } => Self::OffsetEqual,
                _ => Self::OtherCondition,
            },
        }
    }

    /// Every shape the conclusion of `proposition` takes, or `Other` when
    /// it takes none. The walk follows a universal's body, an implication's
    /// consequent and both conjuncts, as instantiation and condition
    /// matching do.
    pub(in crate::kernel) fn of(proposition: &Proposition) -> BTreeSet<Self> {
        fn collect(proposition: &Proposition, keys: &mut BTreeSet<UniversalConclusionKey>) {
            match proposition {
                Proposition::ForAll { body, .. } => collect(body, keys),
                Proposition::Implies(_, conclusion) => collect(conclusion, keys),
                Proposition::And(left, right) => {
                    collect(left, keys);
                    collect(right, keys);
                }
                Proposition::ConditionIs(condition, _) => {
                    keys.insert(UniversalConclusionKey::of_condition(
                        condition.operand_view(),
                    ));
                }
                Proposition::MemoryLoadable { .. } => {
                    keys.insert(UniversalConclusionKey::Loadable);
                }
                _ => {}
            }
        }
        let mut keys = BTreeSet::new();
        collect(proposition, &mut keys);
        if keys.is_empty() {
            keys.insert(Self::Other);
        }
        keys
    }
}

/// `map` with `member` added to the set under `key`.
fn with_adjusted_member<K: Ord + Clone, V: Ord + Clone>(
    map: &crate::persistent::PersistentMap<K, crate::persistent::PersistentSet<V>>,
    key: &K,
    member: &V,
) -> crate::persistent::PersistentMap<K, crate::persistent::PersistentSet<V>> {
    let bucket = map.get(key).cloned().unwrap_or_default();
    let bucket = bucket.with_value(member.clone());
    if bucket.is_empty() {
        map.without_key(key)
    } else {
        map.with_inserted(key.clone(), bucket)
    }
}

mod selected_facts;
pub(crate) use selected_facts::SelectedFacts;

#[cfg(test)]
mod diagnostic_sample_tests {
    use super::*;

    #[test]
    fn diagnostic_sample_retains_the_filed_comparison() {
        let _session = crate::kernel::VerificationSession::enter();
        let condition = crate::kernel::StoredConditionTerm::signed_int32_at_least(
            &OldMachineTerm::var(Variable(660_100)),
            &OldMachineTerm::constant(5),
        );
        let source = std::sync::Arc::new(Proposition::condition_is(condition.clone(), false));
        let context = PureFactContext::new().assume_shared_proposition(source);
        let (sample, count) = context.diagnostic_fact_sample(0, 1);
        assert_eq!(count, 1);
        let [Proposition::ConditionIs(sampled, false)] = sample.as_slice() else {
            panic!("expected the filed negative comparison");
        };
        assert_eq!(sampled.root(), condition.root());
    }

    #[test]
    fn diagnostic_samples_preserve_order_counts_and_overlap_without_unbounded_limits() {
        for (conditions, propositions) in
            [(0, 0), (0, 40), (40, 0), (5, 40), (40, 5), (5, 5), (20, 20)]
        {
            let mut context = PureFactContext::new();
            for index in 0..conditions {
                context = context.assume_condition_field(
                    StoredConditionTerm::signed_less_than(
                        OldMachineTerm::var(Variable(660_000 + index)),
                        OldMachineTerm::constant(1000),
                    ),
                    true,
                );
            }
            for index in 0..propositions {
                context = context.assume_proposition(Proposition::Predicate {
                    name: format!("sample_{index:03}"),
                    arguments: Vec::new(),
                });
            }
            let all = context.pure_facts();
            for (first, last) in [
                (0, 0),
                (12, 0),
                (8, 24),
                (0, 32),
                (usize::MAX, usize::MAX),
                (4, usize::MAX),
            ] {
                let prefix = first.min(32);
                let suffix = last.min(32 - prefix);
                let end = prefix.min(all.len());
                let start = all.len().saturating_sub(suffix).max(end);
                let expected: Vec<_> = all[..end]
                    .iter()
                    .chain(all[start..].iter())
                    .cloned()
                    .collect();
                let ((sample, count), work) =
                    crate::instrumentation::measure_deterministic_work(|| {
                        context.diagnostic_fact_sample(first, last)
                    });
                assert_eq!(
                    sample, expected,
                    "{conditions}/{propositions}, {first}/{last}"
                );
                assert_eq!(count, all.len());
                assert_eq!(work, sample.len(), "each sampled fact is charged once");
            }
        }
    }
}

#[cfg(test)]
mod contradictory_branch_scaling_tests {
    use super::*;
    include!("../scaling_tests/kernel/assumptions/contradictory_branches.rs");
}

#[cfg(test)]
mod context_restriction_scaling_tests {
    use super::*;
    include!("../scaling_tests/kernel/assumptions/context_restriction.rs");
}

#[cfg(test)]
mod root_bounds_tests;

#[cfg(test)]
mod view_alias_scaling_tests {
    use super::*;
    include!("../scaling_tests/kernel/assumptions/view_aliases.rs");
}

#[cfg(test)]
mod resource_alias_scaling_tests {
    use super::*;
    include!("../scaling_tests/kernel/assumptions/resource_aliases.rs");
}

#[cfg(test)]
mod condition_bucket_scaling_tests {
    use super::*;
    include!("../scaling_tests/kernel/assumptions/condition_buckets.rs");
}

#[cfg(test)]
mod fold_lookup_scaling_tests {
    use super::*;
    include!("../scaling_tests/kernel/assumptions/fold_lookup.rs");
}

#[cfg(test)]
mod shared_load_atom_comparison_tests {
    use super::*;
    use crate::kernel::{KernelTerm, KernelTermExport, KernelType, MachineBinaryOp};

    #[test]
    fn stored_numeric_address_disequality_cites_the_separation_in_both_directions() {
        let _session = crate::kernel::VerificationSession::enter();
        let [a, b, alias] = [998_627, 998_628, 998_629].map(|id| Address::symbolic(Variable(id)));
        let range = |address: &Address| {
            Box::new(Resource::Memory(MemoryRange::new_with_element_width(
                address.clone(),
                0u32.into(),
                1u32.into(),
                8,
            )))
        };
        let separation = Proposition::ResourceSeparate {
            left: range(&a),
            right: range(&b),
        };
        let context = PureFactContext::new().assume_proposition(separation.clone());
        context.equality_graph.add_checked_read_equality(&alias, &b);
        for (left, right) in [(&a, &alias), (&alias, &a)] {
            let operands =
                [left, right].map(|address| OldMachineTerm::integer_address(address.clone()));
            let claim = StoredConditionTerm::from_written_machine_comparison(
                MachineIntegerType::Int64,
                CompareRelation::Equal,
                operands.each_ref(),
            );
            let (known, sources) = collect_consulted_premises(|| {
                capture_implicit_consulted_premises(|| {
                    context.knows_condition_or_stated_separation(&claim, false)
                })
            });
            assert!(known);
            assert!(sources.contains(&separation));
            assert!(!context.knows_condition_or_stated_separation(&claim, true));
            assert_eq!(context.stored_difference_decision(&claim), Some(false));
        }
    }

    #[test]
    fn null_offset_index_reads_only_exact_null_comparisons() {
        use crate::kernel::StoredConditionTerm;
        let _session = crate::kernel::VerificationSession::enter();
        let null = Address::null();
        let pointer = Address::symbolic(Variable(998_624));
        let displaced = null.with_offset(AddressOffset::constant(1));
        let mut context = PureFactContext::new();
        for (left, right, truth) in [(&displaced, &pointer, true), (&null, &null, false)] {
            context.adjust_null_pointer_offset(
                &StoredConditionTerm::written_address_equal(left, right),
                truth,
            );
        }
        assert!(context.null_pointer_offsets.is_empty());
        for (left, right, truth) in [(&null, &pointer, true), (&pointer, &null, false)] {
            let mut context = context.clone();
            let fact = StoredConditionTerm::written_address_equal(left, right);
            context.condition_facts = context.condition_facts.with_inserted(fact.clone(), truth);
            context.rebuild_null_pointer_offsets();
            assert!(
                context
                    .null_pointer_offsets
                    .get(&pointer.offset)
                    .unwrap()
                    .contains(&(pointer.base.clone(), truth))
            );
        }
    }

    #[test]
    fn admitted_comparisons_retain_the_producers_root_under_either_polarity() {
        let _session = crate::kernel::VerificationSession::enter();
        let comparison = crate::kernel::StoredConditionTerm::signed_int32_at_least(
            &OldMachineTerm::var(Variable(998_620)),
            &OldMachineTerm::constant(3),
        );
        let positive = Proposition::condition_is(comparison.clone(), true);
        assert!(
            PureFactContext::new()
                .shared_assumed_proposition(&positive)
                .is_none()
        );

        for negated in [false, true] {
            let input = if negated {
                Proposition::Not(Box::new(positive.clone()))
            } else {
                positive.clone()
            };
            let mut context = PureFactContext::new().assume_proposition(input);
            let expected = Proposition::condition_is(comparison.clone(), !negated);
            let filed = context.shared_assumed_proposition(&expected).unwrap();
            let Proposition::ConditionIs(condition, truth) = filed.as_ref() else {
                panic!("expected the filed comparison");
            };
            assert_eq!(*truth, !negated);
            assert_eq!(condition.root(), comparison.root());
            let has_order_source = |context: &PureFactContext| {
                context
                    .order_condition_facts
                    .scan_for_upkeep()
                    .any(|(key, value)| key.root() == comparison.root() && value == truth)
            };
            assert!(has_order_source(&context));
            context.rebuild_condition_match_indexes();
            assert!(has_order_source(&context));
        }
    }

    fn load_pair(ty: MachineIntegerType) -> (OldMachineTerm, OldMachineTerm, Variable, Variable) {
        let kind = match ty {
            MachineIntegerType::Int32 => LoadKind::Int32,
            MachineIntegerType::UInt32 => LoadKind::UInt32,
            MachineIntegerType::Int64 | MachineIntegerType::UInt64 => LoadKind::Bits64,
            MachineIntegerType::Int128 => LoadKind::Int128,
            MachineIntegerType::UInt128 => LoadKind::UInt128,
            _ => unreachable!(),
        };
        let load = |block: &str| {
            let point = ProgramPoint::starting_at(&SymbolicMemory::new().with_block(block, 16));
            let pointer = Address::new(block.into(), AddressOffset::constant(0));
            let read = OldMachineTerm::read_named(point.for_exact_read(), pointer, kind);
            let (variable, _) = crate::kernel::eval::load_variable_for_term(&read).unwrap();
            (read, variable)
        };
        let (left, a) = load("shared-left");
        let (right, b) = load("shared-right");
        assert_ne!(a, b);
        (left, right, a, b)
    }

    #[test]
    fn common_guard_exact_equality_precedes_load_authority() {
        use crate::kernel::{BooleanOperandView as B, KernelTermImport};
        let _session = crate::kernel::VerificationSession::enter();
        let (read, _, _, _) = load_pair(MachineIntegerType::Int32);
        let comparison = |format| {
            crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                format,
                CompareRelation::Equal,
                [&read, &OldMachineTerm::constant(0)],
            )
        };
        let signed = comparison(MachineIntegerType::Int32);
        let unsigned = comparison(MachineIntegerType::UInt32);
        let a = KernelTermImport::default().stored_condition(&signed);
        let b = KernelTermImport::default().stored_condition(&unsigned);
        let no_authority = |_: &OldMachineTerm, _: &OldMachineTerm| false;
        assert!(boolean_operands_equal_with_load_atoms(
            signed.producer_view(),
            unsigned.producer_view(),
            &no_authority
        ));
        assert!(boolean_operands_equal_with_load_atoms(
            B::Shared(&a),
            B::Shared(&a),
            &no_authority
        ));
        assert!(boolean_operands_equal_with_load_atoms(
            B::Shared(&a),
            B::Shared(&b),
            &no_authority
        ));
        assert!(boolean_operands_equal_with_load_atoms(
            signed.producer_view(),
            B::Shared(&b),
            &no_authority
        ));
    }

    #[test]
    fn common_composite_guards_do_not_inherit_load_matching_authority() {
        let _session = crate::kernel::VerificationSession::enter();
        let (a, b, _, _) = load_pair(MachineIntegerType::Int32);
        let atom = |value| {
            crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                MachineIntegerType::Int32,
                CompareRelation::Equal,
                [&value, &OldMachineTerm::constant(0)],
            )
        };
        let a = atom(a);
        let b = atom(b);
        let [ae, be] = [&a, &b].map(|operand| {
            StoredConditionTerm::boolean_equal_raw(operand.clone(), operand.clone())
        });
        assert!(!boolean_operands_equal_with_load_atoms(
            ae.operand_view(),
            be.operand_view(),
            &|_, _| true
        ));
        let [a, b] = [a, b].map(|guard| {
            crate::kernel::StoredConditionTerm::boolean_if_raw(
                guard,
                crate::kernel::StoredConditionTerm::constant(true),
                crate::kernel::StoredConditionTerm::constant(false),
            )
        });
        assert!(!boolean_operands_equal_with_load_atoms(
            a.operand_view(),
            b.operand_view(),
            &|_, _| true
        ));
    }

    #[test]
    fn shared_comparisons_require_the_current_load_atom_authority() {
        for structural in [false, true] {
            for ty in [
                MachineIntegerType::Int32,
                MachineIntegerType::UInt32,
                MachineIntegerType::Int64,
                MachineIntegerType::UInt64,
                MachineIntegerType::Int128,
                MachineIntegerType::UInt128,
            ] {
                let _session = crate::kernel::VerificationSession::enter();
                let (left_load, right_load, a, b) = load_pair(ty);
                let variable = |v| {
                    if structural {
                        crate::kernel::KernelTermImport::default()
                            .machine_arithmetic(ty, &OldMachineTerm::var(v))
                            .unwrap()
                    } else {
                        KernelTerm::variable(KernelType::Program(ty.program_type()), v)
                    }
                };
                let product = |v, op| {
                    KernelTerm::machine_binary_shared(
                        ty,
                        op,
                        [variable(v), variable(Variable(990001))],
                    )
                };
                let root = product(a, MachineBinaryOp::Multiply);
                let observed = SharedMachineIntegerTerm::from_shared(ty, root.clone()).unwrap();
                let condition = |term| {
                    crate::kernel::IntegerComparisonOperator::LessEqual.condition(
                        IntegerTerm::Machine(
                            SharedMachineIntegerTerm::from_shared(ty, term).unwrap(),
                        ),
                        IntegerTerm::constant_i64(7),
                    )
                };
                let left = condition(root);
                let right = condition(product(b, MachineBinaryOp::Multiply));
                let wrong = condition(product(b, MachineBinaryOp::Add));
                let exports = KernelTermExport::machine_export_count();
                let calls = std::cell::Cell::new(0);
                let accept = |l: &OldMachineTerm, r: &OldMachineTerm| {
                    if let (Some(left), Some(right)) = (l.written_variable(), r.written_variable())
                    {
                        assert_eq!((*left, *right), (a, b));
                        // This authority recognizes origin states only. The
                        // optional named-load check must still consult it.
                        return false;
                    }
                    calls.set(calls.get() + 1);
                    assert_eq!(l, &left_load);
                    assert_eq!(r, &right_load);
                    true
                };
                assert!(boolean_operands_equal_with_load_atoms(
                    left.producer_view(),
                    right.producer_view(),
                    &accept
                ));
                assert_eq!(calls.get(), 1);
                assert!(!boolean_operands_equal_with_load_atoms(
                    left.producer_view(),
                    right.producer_view(),
                    &|_, _| { false }
                ));
                assert!(!boolean_operands_equal_with_load_atoms(
                    left.producer_view(),
                    wrong.producer_view(),
                    &|_, _| { true }
                ));
                assert!(
                    !PureFactContext::new()
                        .stored_conditions_equal_modulo_proven_states(&left, &right)
                );
                let mixed = OldMachineTerm::written_binary(
                    ty,
                    MachineBinaryOp::Multiply,
                    right_load.clone(),
                    OldMachineTerm::var(Variable(990001)),
                );
                let mixed = crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                    ty,
                    CompareRelation::LessEqual,
                    [
                        &mixed,
                        &OldMachineTerm::machine_constant(
                            crate::kernel::MachineIntegerConstant::from_signed(ty.format(), 7)
                                .unwrap(),
                        ),
                    ],
                );
                assert!(
                    boolean_operands_equal_with_load_atoms(
                        left.producer_view(),
                        mixed.producer_view(),
                        &accept
                    ),
                    "{ty:?}: {left:?} / {mixed:?}"
                );
                assert!(!boolean_operands_equal_with_load_atoms(
                    left.producer_view(),
                    mixed.producer_view(),
                    &|_, _| { false }
                ));
                assert_eq!(KernelTermExport::machine_export_count(), exports);
                assert!(!observed.has_boxed_operand());
            }
        }
    }

    #[test]
    fn shared_state_premise_requires_the_selected_frame() {
        use crate::kernel::proof::PureFactStore;
        let _session = crate::kernel::VerificationSession::enter();
        let before = SymbolicMemory::new()
            .with_block("shared-frame", 8)
            .with_block("call-havoc:0", 0);
        let after = before.clone().with_block("call-havoc:1", 0);
        let loaded = Address::new("shared-frame".into(), AddressOffset::constant(0));
        let entry = crate::kernel::ExecutionState::new()
            .with_memory(before)
            .begin_function_entry_memory();
        let exit = entry.clone().with_memory(after);
        let (before_read, after_read, equality) = crate::kernel::tests::explicit_frame_between(
            &entry,
            &exit,
            &loaded,
            ProgramType::Int32,
            &PureFactContext::new(),
        )
        .expect("disjoint selected footprint");
        let read_variable = |observation: &ProgramValue| {
            let ProgramValue::Int32(word) = observation.numeric_value() else {
                unreachable!()
            };
            if let Some(v) = word.written_variable() {
                *v
            } else {
                crate::kernel::eval::load_variable_for_term(word)
                    .expect("observed Int32 read")
                    .0
            }
        };
        let before = read_variable(&before_read);
        let after = read_variable(&after_read);
        assert_ne!(
            before, after,
            "the selected frame must connect distinct read names"
        );
        let condition = |variable| {
            let root = KernelTerm::machine_binary_shared(
                MachineIntegerType::Int32,
                MachineBinaryOp::Multiply,
                [
                    KernelTerm::variable(KernelType::Program(ProgramType::Int32), variable),
                    KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(990002)),
                ],
            );
            crate::kernel::IntegerComparisonOperator::LessEqual.condition(
                IntegerTerm::Machine(
                    SharedMachineIntegerTerm::from_shared(MachineIntegerType::Int32, root).unwrap(),
                ),
                IntegerTerm::constant_i64(7),
            )
        };
        let (source, truth) =
            crate::kernel::machine_integer::comparison::native_comparison_of_integer_observation(
                condition(before).producer_view(),
                true,
            )
            .unwrap();
        let source = Proposition::condition_is(source, truth);
        let target = Proposition::condition_is(condition(after), true);
        for source in std::iter::once(Proposition::condition_is(condition(before), true)).chain(
            crate::kernel::proof::fact_reasoning::order_claim_forms(&source),
        ) {
            let unframed = PureFactStore::from_ordered(std::slice::from_ref(&source));
            let framed = PureFactStore::from_ordered(&[source.clone(), equality.clone()]);
            let exports = KernelTermExport::machine_export_count();
            assert!(!unframed.exact_available_across_effects(&target, &[]));
            let available = framed.exact_available_across_effects(&target, &[]);
            if !available {
                // Reference the existing certificate adapter: these premises
                // must remain available when its boxed query is removed.
                let Proposition::ConditionIs(condition, truth) = &target else {
                    unreachable!()
                };
                let (native, truth) = crate::kernel::machine_integer::comparison::native_comparison_of_integer_observation(condition.producer_view(), *truth).unwrap();
                let native = Proposition::condition_is(native, truth);
                assert!(
                    crate::kernel::proof::fact_reasoning::order_claim_forms(&native)
                        .iter()
                        .any(|p| framed.exact_available_across_effects(p, &[])),
                    "legacy certificate route must supply the control"
                );
            }
            assert!(available, "missing shared premise: {source:?}");
            assert!(!unframed.exact_available_across_effects(&target, &[]));
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
        use crate::kernel::machine_integer::{
            Operation, comparison::native_comparison_view, definedness::OverflowQueryView,
        };
        let loaded_variable = before;
        let left = OldMachineTerm::written_binary(
            MachineIntegerType::Int32,
            MachineBinaryOp::Multiply,
            OldMachineTerm::var(loaded_variable),
            OldMachineTerm::var(Variable(990002)),
        );
        let factor = OldMachineTerm::var(Variable(991010));
        let source = Proposition::condition_is(
            StoredConditionTerm::written_overflow(
                MachineIntegerType::Int32,
                OverflowOperation::Multiply,
                [&left, &factor].map(MachineOperandView::Old),
            ),
            false,
        );
        let missing_frame = PureFactStore::from_ordered(std::slice::from_ref(&source));
        let framed = PureFactStore::from_ordered(&[source, equality]);
        let later = condition(after);
        let view = native_comparison_view(later.producer_view(), true).unwrap();
        let query = OverflowQueryView::from_operands(
            MachineIntegerType::Int32,
            Operation::Multiply,
            [
                view.operands[0].operand_view(),
                MachineOperandView::Old(&factor),
            ],
        )
        .unwrap();
        let exports = KernelTermExport::machine_export_count();
        for bound in query.bounds() {
            assert!(!missing_frame.listed_premise_available(&bound, &[], false));
            assert!(framed.listed_premise_available(&bound, &[], false));
            assert!(!missing_frame.listed_premise_available(&bound, &[], false));
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn stored_overflow_admission_keeps_the_predicate_cold() {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let variable =
            |id| KernelTerm::variable(KernelType::Program(format.program_type()), Variable(id));
        let operands = [variable(990941), variable(990942)];
        let condition = StoredConditionTerm::written_overflow(
            format,
            OverflowOperation::Add,
            operands.each_ref().map(MachineOperandView::Shared),
        );
        let _root = condition.root().expect("stored overflow");

        let source = std::sync::Arc::new(Proposition::condition_is(condition.clone(), false));
        let stored = PureFactContext::new().assume_shared_proposition(source.clone());

        assert!(std::sync::Arc::ptr_eq(
            &stored
                .shared_assumed_proposition(&source)
                .expect("assumed source"),
            &source,
        ));
        let key = overflow_condition_match_key(
            format,
            OverflowOperation::Add,
            operands.each_ref().map(MachineOperandView::Shared),
        )
        .expect("signed overflow key");
        let indexed = stored
            .condition_facts_by_sides
            .get(&key)
            .expect("indexed guard");
        assert_eq!(
            indexed.get(&WrittenConditionKey(condition.clone())),
            Some(&false)
        );
        let repeated = stored
            .clone()
            .assume_condition_field(condition.clone(), false);
        assert_eq!(repeated.content_fingerprint, stored.content_fingerprint);
        let contradicted = stored.assume_condition_field(condition.clone(), true);
        assert_eq!(
            contradicted.condition_facts.stored_value(&condition),
            Some(false)
        );
        assert!(
            contradicted.contains_assumed_exact(&Proposition::condition_is(
                StoredConditionTerm::constant(false),
                true,
            ))
        );

        // A 64-bit shift is an exact premise even when the difference graph
        // has no translation for it. Its count can use the 32-bit carrier.
        let wide = KernelTerm::variable(KernelType::Program(ProgramType::Int64), Variable(990943));
        let shift = StoredConditionTerm::written_overflow(
            MachineIntegerType::Int64,
            OverflowOperation::ShiftLeft,
            [&wide, &operands[1]].map(MachineOperandView::Shared),
        );
        let context = PureFactContext::new().assume_condition_field(shift.clone(), false);
        assert_eq!(context.condition_facts.stored_value(&shift), Some(false));
    }

    #[test]
    fn stored_overflow_lookup_preserves_cited_sources_and_memory_match_rules() {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let variable =
            |name| KernelTerm::variable(KernelType::Program(format.program_type()), name);
        let [a, b, alias] = [Variable(990944), Variable(990945), Variable(990946)].map(variable);
        let overflow = |format, operation, operands: [&KernelTerm; 2]| {
            StoredConditionTerm::written_overflow(
                format,
                operation,
                operands.map(MachineOperandView::Shared),
            )
        };
        let add = |operands| overflow(format, OverflowOperation::Add, operands);
        let stated = add([&a, &b]);
        let source = Proposition::condition_is(stated.clone(), false);
        let facts = PureFactContext::new().assume_proposition(source.clone());
        let reversed = add([&b, &a]);
        let _root = reversed.root().expect("stored overflow");

        let (known, premises) = collect_consulted_premises(|| {
            capture_implicit_consulted_premises(|| {
                facts.has_condition_fact(reversed.clone(), false)
            })
        });
        assert!(known);
        assert_eq!(premises, [source]);

        assert_eq!(facts.known_stored_condition_value(&stated), Some(false));
        assert_eq!(facts.known_stored_condition_value(&reversed), None);

        assert!(!facts.contains_known(&Proposition::condition_is(reversed.clone(), false)));
        assert!(facts.has_matching_stored_condition_fact_for_memory_resolution(&stated, false));
        assert!(!facts.has_matching_stored_condition_fact_for_memory_resolution(&reversed, false));

        let with_alias = facts.assume_condition_field(
            StoredConditionTerm::int32_equal(
                OldMachineTerm::var(Variable(990944)),
                OldMachineTerm::var(Variable(990946)),
            ),
            true,
        );
        let transported = add([&b, &alias]);
        assert!(with_alias.has_condition_fact(transported.clone(), false));
        assert!(
            !with_alias
                .has_matching_stored_condition_fact_for_memory_resolution(&transported, false)
        );

        let subtract = |format, operands| overflow(format, OverflowOperation::Subtract, operands);
        let stated = subtract(format, [&a, &b]);
        let facts = PureFactContext::new().assume_condition_field(stated.clone(), false);
        assert!(facts.has_condition_fact(stated.clone(), false));
        assert!(!facts.has_condition_fact(stated, true));
        assert!(!facts.has_condition_fact(subtract(format, [&b, &a]), false));
        assert!(!facts.has_condition_fact(subtract(MachineIntegerType::UInt32, [&a, &b]), false));
    }

    #[test]
    fn held_nonoverflow_sources_supply_shared_bounds_without_export() {
        use crate::kernel::machine_integer::{
            Operation,
            definedness::{OverflowQueryView, defined_formats},
        };
        use crate::kernel::proof::PureFactStore;
        for ty in defined_formats() {
            for (operation, op) in [
                (Operation::Add, OverflowOperation::Add),
                (Operation::Subtract, OverflowOperation::Subtract),
                (Operation::Multiply, OverflowOperation::Multiply),
            ] {
                let _session = crate::kernel::VerificationSession::enter();
                let native = OldMachineTerm::written_binary(
                    ty,
                    MachineBinaryOp::Multiply,
                    OldMachineTerm::var(Variable(991001)),
                    OldMachineTerm::var(Variable(991002)),
                );
                let source = |op, truth| {
                    Proposition::condition_is(
                        StoredConditionTerm::written_overflow(
                            ty,
                            op,
                            [&native, &OldMachineTerm::var(Variable(991003))]
                                .map(MachineOperandView::Old),
                        ),
                        truth,
                    )
                };
                let held = PureFactStore::from_ordered(&[source(op, false)]);
                let missing = PureFactStore::from_ordered(&[]);
                let refuted = PureFactStore::from_ordered(&[source(op, true)]);
                let wrong = PureFactStore::from_ordered(&[source(
                    if op == OverflowOperation::Add {
                        OverflowOperation::Multiply
                    } else {
                        OverflowOperation::Add
                    },
                    false,
                )]);
                let variable =
                    |id| KernelTerm::variable(KernelType::Program(ty.program_type()), Variable(id));
                let root = KernelTerm::machine_binary_shared(
                    ty,
                    MachineBinaryOp::Multiply,
                    [variable(991001), variable(991002)],
                );
                let right = variable(991003);
                let query = OverflowQueryView::from_operands(
                    ty,
                    operation,
                    [
                        MachineOperandView::Shared(&root),
                        MachineOperandView::Shared(&right),
                    ],
                )
                .unwrap();
                let exports = KernelTermExport::machine_export_count();
                for bound in query.bounds() {
                    assert!(
                        held.listed_premise_available(&bound, &[], false),
                        "{ty:?} {operation:?}"
                    );
                    assert!(!missing.listed_premise_available(&bound, &[], false));
                    assert!(!refuted.listed_premise_available(&bound, &[], false));
                    assert!(!wrong.listed_premise_available(&bound, &[], false));
                }
                assert_eq!(KernelTermExport::machine_export_count(), exports);
                for operand in &query.operands {
                    let crate::kernel::machine_integer::comparison::ComparisonOperand::Observation(
                        observation,
                    ) = operand
                    else {
                        unreachable!()
                    };
                    // Fixed-size atom adapters may retain a native variable;
                    // symbolic arithmetic must never acquire a boxed tree.
                    if observation.operand_view().binary().is_some() {
                        assert!(!observation.has_boxed_operand(), "{ty:?} {operation:?}");
                    }
                }
            }
        }
    }

    #[test]
    fn shared_fact_matching_preserves_native_comparison_identities() {
        let _session = crate::kernel::VerificationSession::enter();
        let (_, _, a, b) = load_pair(MachineIntegerType::Int32);
        let forms = |variable| {
            let mut forms = Vec::new();
            for format in [MachineIntegerType::Int32, MachineIntegerType::UInt32] {
                for relation in [
                    CompareRelation::Equal,
                    CompareRelation::LessThan,
                    CompareRelation::LessEqual,
                    CompareRelation::GreaterThan,
                    CompareRelation::GreaterEqual,
                ] {
                    for constant in [
                        OldMachineTerm::constant(u32::MAX),
                        OldMachineTerm::constant_at32(MachineIntegerType::Int32, u32::MAX),
                        OldMachineTerm::constant_at32(MachineIntegerType::UInt32, u32::MAX),
                    ] {
                        forms.push(
                            crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                                format,
                                relation,
                                [&OldMachineTerm::var(variable), &constant],
                            ),
                        );
                    }
                }
            }
            forms
        };
        for left in forms(a) {
            for right in forms(b) {
                let (lo, ll, lr) = left.as_fact_comparison().unwrap();
                let (ro, rl, rr) = right.as_fact_comparison().unwrap();
                let expected = lo == ro
                    && terms_equal_with_load_atoms(&ll, &rl, &|_, _| true)
                    && terms_equal_with_load_atoms(&lr, &rr, &|_, _| true);
                assert_eq!(
                    boolean_operands_equal_with_load_atoms(
                        left.producer_view(),
                        right.producer_view(),
                        &|_, _| true
                    ),
                    expected,
                    "{left:?} / {right:?}"
                );
            }
        }
    }

    mod scaling_tests {
        include!("../scaling_tests/kernel/assumptions/shared_load_atom_comparison_tests.rs");
    }
}

#[cfg(test)]
mod shared_read_memory_collection_tests {
    use super::*;

    #[test]
    fn shared_read_collection_preserves_width_and_state_refusals() {
        let _session = crate::kernel::VerificationSession::enter();
        let memory = SymbolicMemory::new().with_block("read-width", 8);
        let pointer = Address::new(
            AddressBase::Concrete("read-width".into()),
            AddressOffset::constant(0),
        );
        let raw = crate::kernel::OldMachineTerm::read_named(
            ProgramPoint::at(&(intern_memory(memory.clone()))),
            pointer.clone(),
            LoadKind::Int32,
        );
        let narrow = OldMachineTerm::Cast {
            spelling: MachineCastSpelling::Generic,
            from: MachineIntegerType::Int8,
            to: MachineIntegerType::Int32,
            value: Box::new(raw.clone()),
        };
        let wide = OldMachineTerm::written_binary(
            MachineIntegerType::Int64,
            MachineBinaryOp::Add,
            raw.clone(),
            raw.clone(),
        );
        let specialized = OldMachineTerm::Cast {
            spelling: MachineCastSpelling::Int64From32,
            from: MachineIntegerType::Int32,
            to: MachineIntegerType::Int64,
            value: Box::new(raw.clone()),
        };
        let changed = memory
            .clone()
            .store(pointer, ProgramValue::Int32(OldMachineTerm::constant(9)));
        let opaque = OldMachineTerm::PureFunctionApplication {
            name: "opaque".into(),
            arguments: vec![],
        };
        let mut cases = vec![
            raw.clone(),
            narrow,
            wide,
            specialized,
            OldMachineTerm::add(opaque.clone(), OldMachineTerm::constant(1)),
            opaque,
        ];
        for format in [
            MachineIntegerType::Int8,
            MachineIntegerType::UInt8,
            MachineIntegerType::Int16,
            MachineIntegerType::UInt16,
            MachineIntegerType::Int32,
            MachineIntegerType::UInt32,
            MachineIntegerType::Int64,
            MachineIntegerType::UInt64,
            MachineIntegerType::Int128,
            MachineIntegerType::UInt128,
        ] {
            cases.push(OldMachineTerm::written_binary(
                format,
                MachineBinaryOp::Add,
                raw.clone(),
                raw.clone(),
            ));
        }
        for native in cases {
            let root = KernelTermImport::default().machine(MachineIntegerType::Int64, &native);
            for current in [&memory, &changed] {
                for width in [None, Some(2), Some(4), Some(8)] {
                    let mut expected = Vec::new();
                    let native_result = collect_bitvector_memory_loads_with_width(
                        &native,
                        current,
                        &mut expected,
                        width,
                        &mut BTreeSet::new(),
                    );
                    let mut actual = Vec::new();
                    let exports = KernelTermExport::machine_export_count();
                    let shared_result = collect_shared_read_memory_loads(
                        &root,
                        current,
                        &mut actual,
                        width,
                        &mut BTreeSet::new(),
                    );
                    assert_eq!(shared_result, native_result);
                    expected.sort();
                    expected.dedup();
                    actual.sort();
                    actual.dedup();
                    assert_eq!(actual, expected);
                    assert_eq!(KernelTermExport::machine_export_count(), exports);
                }
            }
        }
    }
}

#[cfg(test)]
mod pointer_index_walk_tests {
    use super::*;
    use crate::kernel::{KernelTermExport, KernelTermImport, VerificationSession};

    fn offset(machine: SharedMachineIntegerTerm) -> AddressOffset {
        if machine.ty().format().bits() == 32 {
            AddressOffset::int32_scaled(machine, 4)
        } else {
            let unsigned = machine.ty() == MachineIntegerType::UInt64;
            AddressOffset::int64_scaled(machine, 8, unsigned)
        }
    }

    #[test]
    fn a_match_in_a_conditional_index_remains_opaque_to_load_key_collection() {
        use crate::kernel::{AlgebraicBitvectorMatchArm, KernelMatch};
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let word = OldMachineTerm::If {
            condition: StoredConditionTerm::variable(Variable(1_006_668)),
            then_term: Box::new(OldMachineTerm::AlgebraicMatch {
                scrutinee: Box::new(KernelMatch::test_scrutinee(vec![])),
                arms: vec![AlgebraicBitvectorMatchArm {
                    variant: "Arm".into(),
                    bindings: vec![],
                    binding_names: Default::default(),
                    body: OldMachineTerm::constant(1),
                }],
            }),
            else_term: Box::new(OldMachineTerm::constant(0)),
        };
        let root = KernelTermImport::default()
            .machine_arithmetic(format, &word)
            .unwrap();
        let index = offset(SharedMachineIntegerTerm::from_shared(format, root).unwrap());
        let mut expected = BTreeSet::new();
        collect_bitvector_memory_load_keys(&word, &mut expected);
        let exports = KernelTermExport::machine_export_count();
        let mut keys = BTreeSet::new();
        collect_pointer_offset_memory_load_keys(&index, &mut keys);
        assert_eq!(keys, expected);
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn memory_blind_guard_fingerprints_preserve_order_and_shared_calls() {
        use crate::kernel::{KernelTerm, KernelType};
        let _session = VerificationSession::enter();
        let call = KernelTerm::checked_call(KernelType::Bool, "fingerprint_guard".into(), vec![]);
        let flag = KernelTerm::variable(KernelType::Bool, Variable(1007211));
        let shared = KernelTerm::boolean_equal_raw([call.clone(), flag.clone()]);
        let reversed = KernelTerm::boolean_equal_raw([flag, call.clone()]);
        use std::hash::{DefaultHasher, Hash, Hasher};
        let application =
            crate::kernel::SharedPureApplication::intern("fingerprint_guard".into(), vec![]);
        let mut call_hash = DefaultHasher::new();
        1u8.hash(&mut call_hash);
        application.identity().hash(&mut call_hash);
        let flag_hash = memory_blind_condition_fingerprint(
            crate::kernel::StoredConditionTerm::variable(Variable(1007211)).operand_view(),
        );
        let mut expected = DefaultHasher::new();
        2usize.hash(&mut expected);
        [call_hash.finish(), flag_hash].hash(&mut expected);
        let fingerprint = memory_blind_condition_fingerprint(BooleanOperandView::Shared(&shared));
        assert_eq!(fingerprint, expected.finish());
        assert_ne!(
            fingerprint,
            memory_blind_condition_fingerprint(BooleanOperandView::Shared(&reversed))
        );
        let mut repeated = shared.clone();
        for _ in 0..32 {
            repeated = KernelTerm::boolean_equal_raw([repeated.clone(), repeated]);
        }
        memory_blind_condition_fingerprint(BooleanOperandView::Shared(&repeated));
    }

    #[test]
    fn memory_blind_machine_guard_fingerprints_keep_kind_and_written_order() {
        let _session = VerificationSession::enter();
        let operands = [1007212, 1007213].map(|id| OldMachineTerm::var(Variable(id)));
        let [left, right] = operands.each_ref().map(MachineOperandView::Old);
        let add = StoredConditionTerm::written_overflow(
            MachineIntegerType::Int32,
            OverflowOperation::Add,
            [left, right],
        );
        let subtract = StoredConditionTerm::written_overflow(
            MachineIntegerType::Int64,
            OverflowOperation::Subtract,
            [left, right],
        );
        let reversed = StoredConditionTerm::written_overflow(
            MachineIntegerType::Int32,
            OverflowOperation::Add,
            [right, left],
        );
        let comparison = StoredConditionTerm::written_machine_comparison(
            MachineIntegerType::Int32,
            CompareRelation::Equal,
            [left, right],
        );
        let fingerprint = |condition: &StoredConditionTerm| {
            memory_blind_condition_fingerprint(condition.producer_view())
        };
        assert_eq!(fingerprint(&add), fingerprint(&subtract));
        assert_ne!(fingerprint(&add), fingerprint(&reversed));
        assert_ne!(fingerprint(&add), fingerprint(&comparison));
    }

    #[test]
    fn pointer_index_reads_and_fingerprints_preserve_native_rules() {
        for ty in [
            MachineIntegerType::Int32,
            MachineIntegerType::Int64,
            MachineIntegerType::UInt64,
        ] {
            let _session = VerificationSession::enter();
            let memory = SymbolicMemory::new().with_block("r7-read", 8);
            let address = Address::new(
                AddressBase::Concrete("r7-read".into()),
                AddressOffset::constant(0),
            );
            let old = intern_memory(memory.clone());
            let changed = memory.clone().store(
                address.clone(),
                ProgramValue::Int32(OldMachineTerm::constant(7)),
            );
            let mut fingerprints = Vec::new();
            let mut previous = None;
            for retained_state in [old, intern_memory(changed.clone())] {
                let native = OldMachineTerm::written_binary(
                    ty,
                    MachineBinaryOp::Add,
                    OldMachineTerm::var(Variable(1007210)),
                    OldMachineTerm::read_named(
                        ProgramPoint::at(&retained_state),
                        address.clone(),
                        LoadKind::Int32,
                    ),
                );
                let root = KernelTermImport::default()
                    .machine_arithmetic(ty, &native)
                    .unwrap();
                let shared = offset(SharedMachineIntegerTerm::from_shared(ty, root).unwrap());
                let legacy = offset(SharedMachineIntegerTerm::intern(ty, native.clone()));
                let before = KernelTermExport::machine_export_count();
                let shared_old = shared.clone();
                let shared_index = match shared_old.view() {
                    OffsetView::Int32Scaled { index, .. }
                    | OffsetView::Int64Scaled { index, .. } => index,
                    _ => unreachable!(),
                };
                let shared_view = shared_index.operand_view();
                assert_eq!(
                    memory_blind_operand_fingerprint(shared_view),
                    memory_blind_operand_fingerprint(MachineOperandView::Old(&native)),
                );
                assert!(operands_equal_with_load_atoms(
                    ty,
                    shared_view,
                    MachineOperandView::Old(&native),
                    &|a, b| a == b,
                ));
                for current in [&memory, &changed] {
                    let (mut actual, mut expected) = (Vec::new(), Vec::new());
                    let a = collect_pointer_offset_memory_loads(
                        &shared,
                        current,
                        &mut actual,
                        &mut BTreeSet::new(),
                    );
                    let b = collect_bitvector_memory_loads(
                        &native,
                        current,
                        &mut expected,
                        Some(ty.format().bits() / 8),
                        &mut BTreeSet::new(),
                    );
                    assert_eq!(a, b);
                    assert_eq!(actual, expected);
                }
                let pointer =
                    |offset| Address::new(AddressBase::Concrete("r7-index".into()), offset);
                let hash = memory_blind_pointer_fingerprint(&pointer(shared.clone()));
                assert_eq!(
                    hash,
                    memory_blind_pointer_fingerprint(&pointer(legacy.clone()))
                );
                fingerprints.push(hash);
                let loads_match = |a: &OldMachineTerm, b: &OldMachineTerm| a == b;
                assert!(offsets_equal_with_load_atoms(
                    &shared,
                    &shared,
                    &loads_match
                ));
                if ty == MachineIntegerType::Int32 {
                    assert!(offsets_equal_with_load_atoms(
                        &shared,
                        &legacy,
                        &loads_match
                    ));
                    assert!(offsets_equal_with_load_atoms(
                        &legacy,
                        &shared,
                        &loads_match
                    ));
                    if let Some(previous) = &previous {
                        assert!(!offsets_equal_with_load_atoms(
                            &shared,
                            previous,
                            &|_, _| false
                        ));
                        assert!(offsets_equal_with_load_atoms(&shared, previous, &|_, _| {
                            true
                        }));
                    }
                    previous = Some(shared.clone());
                }
                assert_eq!(KernelTermExport::machine_export_count(), before);
            }
            assert_eq!(
                fingerprints[0], fingerprints[1],
                "states do not affect the fingerprint"
            );
        }
    }

    mod scaling_tests {
        use super::*;
        include!("../scaling_tests/kernel/assumptions/pointer_index_walks.rs");
    }
}

pub(in crate::kernel) fn signed_index_constant(view: MachineOperandView<'_>) -> Option<i64> {
    view.word32_constant().map(|word| i64::from(word as i32))
}

pub(in crate::kernel) fn index_comparison(
    relation: CompareRelation,
    left: MachineOperandView<'_>,
    right: MachineOperandView<'_>,
) -> StoredConditionTerm {
    crate::kernel::machine_integer::comparison::condition_for_operand_views(
        MachineIntegerType::Int32,
        relation,
        [left, right],
    )
}

pub(in crate::kernel) fn wide_index_comparison(
    relation: CompareRelation,
    left: MachineOperandView<'_>,
    right: MachineOperandView<'_>,
) -> StoredConditionTerm {
    crate::kernel::machine_integer::comparison::condition_for_operand_views(
        MachineIntegerType::UInt64,
        relation,
        [left, right],
    )
}

pub(in crate::kernel) fn wide_index_binary(
    op: MachineBinaryOp,
    left: MachineOperandView<'_>,
    right: MachineOperandView<'_>,
) -> SharedMachineIntegerTerm {
    // Fixed-size literals need neither prefix import nor the arithmetic memo.
    // Construct their retained result directly so cold and warm queries pay
    // the same work, just as the native literal operation does.
    if let (Some(left), Some(right)) = (left.uint64_constant(), right.uint64_constant()) {
        let value = OldMachineTerm::machine_binary(
            MachineIntegerType::UInt64,
            op,
            OldMachineTerm::uint64_constant(left),
            OldMachineTerm::uint64_constant(right),
        );
        let root = KernelTerm::retained_native_machine_operand(MachineIntegerType::UInt64, &value);
        return MachineOperandView::Shared(&root).retain(MachineIntegerType::UInt64);
    }
    let root = crate::kernel::proof::term_rewrite::TermRewrite::machine_binary_reading(
        MachineIntegerType::UInt64,
        op,
        KernelTerm::retained_machine_operand(MachineIntegerType::UInt64, left),
        KernelTerm::retained_machine_operand(MachineIntegerType::UInt64, right),
    );
    MachineOperandView::Shared(&root).retain(MachineIntegerType::UInt64)
}

pub(in crate::kernel) fn index_binary(
    op: MachineBinaryOp,
    left: MachineOperandView<'_>,
    right: MachineOperandView<'_>,
) -> SharedMachineIntegerTerm {
    if let (Some(left), Some(right)) = (left.word32_constant(), right.word32_constant()) {
        let bits = match op {
            MachineBinaryOp::Add => Some(left.wrapping_add(right)),
            MachineBinaryOp::Subtract => Some(left.wrapping_sub(right)),
            _ => None,
        };
        if let Some(bits) = bits {
            return SharedMachineIntegerTerm::from_shared(
                MachineIntegerType::Int32,
                KernelTerm::int32_literal(bits),
            )
            .expect("word index");
        }
        return SharedMachineIntegerTerm::intern(
            MachineIntegerType::Int32,
            OldMachineTerm::machine_binary(
                MachineIntegerType::Int32,
                op,
                OldMachineTerm::constant(left),
                OldMachineTerm::constant(right),
            ),
        );
    }
    if op == MachineBinaryOp::Subtract
        && let (MachineOperandView::Shared(a), MachineOperandView::Shared(b)) = (left, right)
        && a == b
    {
        return SharedMachineIntegerTerm::intern(
            MachineIntegerType::Int32,
            OldMachineTerm::constant(0),
        );
    }
    let root = crate::kernel::proof::term_rewrite::TermRewrite::machine_binary_reading(
        MachineIntegerType::Int32,
        op,
        KernelTerm::retained_machine_operand(MachineIntegerType::Int32, left),
        KernelTerm::retained_machine_operand(MachineIntegerType::Int32, right),
    );
    MachineOperandView::Shared(&root).retain(MachineIntegerType::Int32)
}

/// Walk each retained node once, then propagate coefficients in DAG order.
/// Atom keys use the same fact-free canonical reading as the native affine walk.
fn affine_index_terms_views(
    inputs: &[(MachineOperandView<'_>, i64)],
) -> Option<(BTreeMap<checked_scalar_facts::ScalarOperandKey, i64>, i64)> {
    use MachineIntegerType::Int32;
    let roots: Vec<_> = inputs.iter().map(|(v, c)| (v.retain(Int32), *c)).collect();
    let mut pending: Vec<_> = roots.iter().map(|(v, _)| (v.clone(), false)).collect();
    let mut seen = BTreeSet::new();
    let mut order = Vec::new();
    let mut edges = BTreeMap::new();
    while let Some((term, finish)) = pending.pop() {
        if finish {
            order.push(term);
            continue;
        }
        if !seen.insert(term.clone()) {
            continue;
        }
        crate::instrumentation::record_deterministic_work(1);
        let children = match term.operand_view().binary() {
            Some((Int32, MachineBinaryOp::Add, [a, b])) => {
                vec![(a.retain(Int32), 1), (b.retain(Int32), 1)]
            }
            Some((Int32, MachineBinaryOp::Subtract, [a, b])) => {
                vec![(a.retain(Int32), 1), (b.retain(Int32), -1)]
            }
            Some((Int32, MachineBinaryOp::Multiply, [a, b])) => {
                if let Some(c) = signed_index_constant(a) {
                    vec![(b.retain(Int32), c)]
                } else {
                    vec![(a.retain(Int32), signed_index_constant(b)?)]
                }
            }
            _ => vec![],
        };
        pending.push((term.clone(), true));
        pending.extend(children.iter().map(|(child, _)| (child.clone(), false)));
        edges.insert(term, children);
    }
    let mut coefficients = BTreeMap::<SharedMachineIntegerTerm, i64>::new();
    for (root, coefficient) in roots {
        let entry = coefficients.entry(root).or_default();
        *entry = entry.checked_add(coefficient)?;
    }
    let mut atoms = BTreeMap::<checked_scalar_facts::ScalarOperandKey, i64>::new();
    let mut constant = 0i64;
    for term in order.into_iter().rev() {
        let coefficient = coefficients.remove(&term).unwrap_or(0);
        if coefficient == 0 {
            continue;
        }
        let children = edges.remove(&term)?;
        if !children.is_empty() {
            for (child, scale) in children {
                let entry = coefficients.entry(child).or_default();
                *entry = entry.checked_add(coefficient.checked_mul(scale)?)?;
            }
        } else if let Some(value) = signed_index_constant(term.operand_view()) {
            constant = constant.checked_add(coefficient.checked_mul(value)?)?;
        } else {
            let key = checked_scalar_facts::ScalarOperandKey::canonical(Int32, term.operand_view());
            let entry = atoms.entry(key).or_default();
            *entry = entry.checked_add(coefficient)?;
        }
    }
    atoms.retain(|_, coefficient| *coefficient != 0);
    Some((atoms, constant))
}

pub(in crate::kernel) fn affine_bitvector_difference_constant_views(
    left: MachineOperandView<'_>,
    right: MachineOperandView<'_>,
) -> Option<i64> {
    // Fixed-size inputs need no DAG allocation or import. In particular,
    // literal bounds are queried once per cached cell during a store.
    if let (Some(left), Some(right)) = (signed_index_constant(left), signed_index_constant(right)) {
        return Some(left - right);
    }
    match (left.variable(), right.variable()) {
        (Some(left), Some(right)) => return (left == right).then_some(0),
        (Some(_), None) if signed_index_constant(right).is_some() => return None,
        (None, Some(_)) if signed_index_constant(left).is_some() => return None,
        _ => {}
    }
    if let (MachineOperandView::Shared(left), MachineOperandView::Shared(right)) = (left, right)
        && left == right
    {
        return Some(0);
    }
    let (atoms, constant) = affine_index_terms_views(&[(left, 1), (right, -1)])?;
    atoms.is_empty().then_some(constant)
}

/// Whether an element-index term is known nonnegative, by exact routes only:
/// its own constant value, or the same order routes a stated span guard is
/// checked by. This is the premise that keeps a 32-bit subtraction of two
/// indices inside `int32`, which several conclusions below need and none may
/// assume.
pub(in crate::kernel) fn element_index_is_nonnegative_view(
    term: MachineOperandView<'_>,
    assumptions: Option<&PureFactContext>,
) -> bool {
    signed_index_constant(term).is_some_and(|value| value >= 0)
        || assumptions.is_some_and(|a| {
            a.proves_element_endpoint_order_views(
                MachineOperandView::Old(&OldMachineTerm::constant(0)),
                term,
            )
        })
}

/// Whether an affine constant difference between two element-index terms is
/// their true difference in `i64`, and not merely that difference modulo
/// `2^32`.
///
/// This is the premise every *positive* membership conclusion needs and no
/// negative one does, and it is the whole difference between the two. Write
/// `D = sext(index) - sext(start)` for the true difference and `r` for the
/// residue the affine walk yields. Both terms are `int32`, so `D` lies in
/// `(-2^32, 2^32)`, and `D ≡ r (mod 2^32)` pins it to `D ∈ {r, r - 2^32}`.
///
/// "Outside" needs no more: `r - 2^32` is negative, so below the start, and `r`
/// above the count is past the end — outside under either reading, which is
/// what [`affine_offset_from_start_is_outside`] uses. "Inside" needs `D = r`
/// outright, because `D = r - 2^32` is *outside*. `i + 1` is one element above
/// `i` only while the add does not wrap; at `i == i32::MAX` it is `2^32 - 1`
/// elements below.
///
/// Three routes rule the wrapped reading out, and each is checked before any
/// fact lookup.
///
/// * `r == 0`. Then `D` is `0` or `-2^32`, and `-2^32` is out of reach, so the
///   two terms name the same element. This is the route that carries the
///   ordinary shapes — a child range starting where its parent does, a pointer
///   at a range's own start — with no context at all.
/// * `r` in the upper half is refused. `D = r >= 2^31` would need the index
///   `2^31` elements above the start, and a range that reaches that far fails
///   its valid-span guard, so a membership caller cannot want it; refusing
///   costs nothing and keeps the argument below to the low half.
/// * Otherwise `D = r - 2^32 <= -2^31 - 1`, which forces `sext(index) < 0` and
///   `sext(start) > 0` together: with `sext(index) >= 0` the difference is at
///   least `-sext(start) > -2^31`, and with `sext(start) <= 0` it is at least
///   `sext(index) >= -2^31`. So *either* `0 <= index` *or* `start <= 0`
///   excludes it. A constant endpoint settles its own side without consulting
///   anything, which is why a range over `p[0..n]` and a constant index need no
///   facts; otherwise the order comes from the same exact routes a stated
///   span guard is checked by.
///
/// Default-deny: a caller with no context gets the fact-free routes only.
/// Two constant endpoints also determine a negative difference directly.
pub(in crate::kernel) fn exact_affine_index_difference_views(
    index: MachineOperandView<'_>,
    start: MachineOperandView<'_>,
    assumptions: Option<&PureFactContext>,
) -> Option<i64> {
    if let (Some(index), Some(start)) = (signed_index_constant(index), signed_index_constant(start))
    {
        return Some(index - start);
    }
    let residue = affine_bitvector_difference_constant_views(index, start)?.rem_euclid(1i64 << 32);
    if residue == 0 {
        return Some(0);
    }
    if residue >= 1i64 << 31 {
        return None;
    }
    (element_index_is_nonnegative_view(index, assumptions)
        || signed_index_constant(start).is_some_and(|s| s <= 0)
        || assumptions.is_some_and(|a| {
            a.proves_element_endpoint_order_views(
                start,
                MachineOperandView::Old(&OldMachineTerm::constant(0)),
            )
        }))
    .then_some(residue)
}

fn held_index_add_nonoverflow(
    a: &PureFactContext,
    left: MachineOperandView<'_>,
    right: MachineOperandView<'_>,
) -> bool {
    if let (Some(l), Some(r)) = (left.word32_constant(), right.word32_constant()) {
        return !(l as i32).overflowing_add(r as i32).1;
    }
    let query = crate::kernel::machine_integer::definedness::OverflowQueryView::from_operands(
        MachineIntegerType::Int32,
        crate::kernel::machine_integer::Operation::Add,
        [left, right],
    )
    .expect("int32 addition");
    a.contains_known_overflow_query(&query, false)
}

fn affine_range_element_count_views(
    start: MachineOperandView<'_>,
    end: MachineOperandView<'_>,
) -> Option<i64> {
    let residue = affine_bitvector_difference_constant_views(end, start)?.rem_euclid(1i64 << 32);
    (residue < (1i64 << 31)).then_some(residue)
}

fn affine_bitvector_difference_atom_views(
    left: MachineOperandView<'_>,
    right: MachineOperandView<'_>,
) -> Option<SharedMachineIntegerTerm> {
    let (atoms, constant) = affine_index_terms_views(&[(left, 1), (right, -1)])?;
    if constant != 0 || atoms.len() != 1 {
        return None;
    }
    let (atom, coefficient) = atoms.into_iter().next()?;
    (coefficient == 1).then(|| atom.operand_view().retain(MachineIntegerType::Int32))
}

/// The two pointers of a `same_allocation(p, q)` fact.
pub(in crate::kernel) fn same_allocation_pointers(
    proposition: &Proposition,
) -> Option<(&Pointer, &Pointer)> {
    let Proposition::Predicate { name, arguments } = proposition else {
        return None;
    };
    if name != crate::kernel::SAME_ALLOCATION_PREDICATE_NAME {
        return None;
    }
    let [_, left, right] = arguments.as_slice() else {
        return None;
    };
    let (Some(ProgramValue::Pointer(left)), Some(ProgramValue::Pointer(right))) =
        (left.program_value_native(), right.program_value_native())
    else {
        return None;
    };
    Some((left, right))
}

#[cfg(test)]
mod same_allocation_scaling_tests {
    include!("../scaling_tests/kernel/assumptions/same_allocation_tests.rs");
}
