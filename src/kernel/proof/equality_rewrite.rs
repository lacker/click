//! Checked equality substitution. Surface syntax is never evidence for a rewrite.

#[cfg(test)]
mod closed_word32_tests;
pub(in crate::kernel::proof) mod shared;
pub(in crate::kernel) use shared::canonical_index as canonical_pointer_index;

/// Two bounded subobjects can share a numeric address, for example at the
/// boundary between two members. Keep the domain of the selected pointer.
pub(super) fn shares_address_with_distinct_bounds(pointer: &Pointer, source: &Pointer) -> bool {
    if pointer.is_wide() || pointer.address() != source.address() {
        return false;
    }
    matches!((pointer.bounds(), source.bounds()), (Some(left), Some(right)) if left != right)
}

/// Only a selected native leaf needs the written pattern and replacement.
fn written_leaf_rewrite<'a>(
    from: MachineOperandView<'a>,
    to: MachineOperandView<'a>,
) -> impl Fn(&OldMachineTerm) -> OldMachineTerm + 'a {
    written_leaf_rewrite_for(from, to, false)
}

/// [`written_leaf_rewrite`] for a goal's 64-bit equality, where a
/// recovered `uint32` widening of an `int32` replacement writes the
/// replacement's conversion, as the native goal rewrite does. A shared
/// replacement knows its type; its written form may not.
fn written_leaf_rewrite_for<'a>(
    from: MachineOperandView<'a>,
    to: MachineOperandView<'a>,
    wide_equality: bool,
) -> impl Fn(&OldMachineTerm) -> OldMachineTerm + 'a {
    let written = std::cell::LazyCell::new(move || {
        [from, to].map(MachineOperandView::written_predicate_operand)
    });
    let to_format = match to {
        MachineOperandView::Shared(root) if wide_equality => match root.ty() {
            KernelType::Program(program) => MachineIntegerType::from_program_type(*program),
            _ => None,
        },
        _ => None,
    };
    move |leaf| rewrite_term_as(leaf, &written[0], &written[1], to_format)
}

fn rewrite_retained_word64<const SIGNED: bool>(
    word: &crate::kernel::primitives::RetainedWord64<SIGNED>,
    rewrite: impl FnOnce(&SharedMachineIntegerTerm) -> SharedMachineIntegerTerm,
) -> crate::kernel::primitives::RetainedWord64<SIGNED> {
    use crate::kernel::primitives::RetainedWord64;
    let root = word.operand_root();
    let Some(operand) =
        SharedMachineIntegerTerm::from_shared(RetainedWord64::<SIGNED>::FORMAT, root.clone())
    else {
        return word.clone();
    };
    let rewritten = rewrite(&operand);
    let Some(rewritten) = rewritten
        .shared_operand()
        .filter(|rewritten| *rewritten != root)
    else {
        return word.clone();
    };
    RetainedWord64::from_operator_result(rewritten.clone()).unwrap_or_else(|_| word.clone())
}

fn rewrite_retained_integer<const SIGNED: bool, const BITS: u8>(
    word: &crate::kernel::primitives::RetainedWrittenInteger<SIGNED, BITS>,
    rewrite: impl FnOnce(&SharedMachineIntegerTerm) -> SharedMachineIntegerTerm,
) -> crate::kernel::primitives::RetainedWrittenInteger<SIGNED, BITS> {
    use crate::kernel::primitives::RetainedWrittenInteger;
    let Some(operand) = SharedMachineIntegerTerm::from_shared(
        RetainedWrittenInteger::<SIGNED, BITS>::FORMAT,
        word.operand_root().clone(),
    ) else {
        return word.clone();
    };
    let rewritten = rewrite(&operand);
    rewritten
        .shared_operand()
        .filter(|root| *root != word.operand_root())
        .and_then(RetainedWrittenInteger::from_exact_root)
        .unwrap_or_else(|| word.clone())
}

fn rewrite_pointer_index<'a>(
    value: &SharedMachineIntegerTerm,
    from: impl Into<MachineOperandView<'a>>,
    to: impl Into<MachineOperandView<'a>>,
) -> SharedMachineIntegerTerm {
    let (from, to) = (from.into(), to.into());
    rewrite_machine_argument(value, from, to, written_leaf_rewrite(from, to))
}

fn rewrite_machine_argument<'a>(
    value: &SharedMachineIntegerTerm,
    from: MachineOperandView<'a>,
    to: MachineOperandView<'a>,
    rewrite_leaf: impl Fn(&OldMachineTerm) -> OldMachineTerm,
) -> SharedMachineIntegerTerm {
    if let Some(root) = value.shared_operand() {
        shared::rewrite(root, from, to, &rewrite_leaf)
            .and_then(|root| SharedMachineIntegerTerm::from_shared(value.ty(), root))
            .unwrap_or_else(|| value.clone())
    } else {
        SharedMachineIntegerTerm::index(
            value.ty(),
            rewrite_leaf(value.retained_written_operand().expect("native index")),
        )
    }
}

fn rewrite_byte_count<'a>(
    bytes: &StoredMachineTerm,
    wide: bool,
    from: impl Into<MachineOperandView<'a>>,
    to: impl Into<MachineOperandView<'a>>,
) -> StoredMachineTerm {
    let (from, to) = (from.into(), to.into());
    let rewrite_leaf = written_leaf_rewrite(from, to);
    let format = if wide {
        MachineIntegerType::UInt64
    } else {
        MachineIntegerType::Int32
    };
    if let Some(root) = bytes.root() {
        if let Some(value) = shared::rewrite(root, from, to, &rewrite_leaf) {
            return StoredMachineTerm::from_value(
                value.with_machine_observation_type(format).into(),
            )
            .expect("rewritten byte count");
        }
        if crate::instrumentation::deadline_exceeded() {
            return bytes.clone();
        }
    }
    StoredMachineTerm::new(format, rewrite_leaf(bytes.old_form()))
}

pub(in crate::kernel) use shared::clear as clear_shared_exact_rewrite_cache;
/// Rebuild a rewritten comparison without folding it. Native 32-bit
/// comparisons read words: selecting an unsigned literal arm must use the
/// same root encoding as logical lowering. Nested arithmetic stays intact.
pub(super) fn rebuild_machine_comparison(
    format: MachineIntegerType,
    relation: CompareRelation,
    left: OldMachineTerm,
    right: OldMachineTerm,
) -> StoredConditionTerm {
    let (left, right) = if matches!(
        format,
        MachineIntegerType::Int32 | MachineIntegerType::UInt32
    ) {
        (left.into_word32(), right.into_word32())
    } else {
        (left, right)
    };
    StoredConditionTerm::written_machine_comparison(
        format,
        relation,
        [&left, &right].map(MachineOperandView::Old),
    )
}

/// Rebuild a rewritten top-level goal comparison as specification lowering
/// builds its Surface form: the word-encoded comparison above, folded to its
/// truth value exactly when lowering decides it
/// ([`logical_comparison_decision`](crate::kernel::machine_integer::comparison::logical_comparison_decision)).
/// Substituting `mid == 0` into `mid <= len` leaves `0u64 <= len`, which
/// lowers to `true`. Literal and identical operands stay retained, as
/// lowering retains them. Nested guards keep [`rebuild_machine_comparison`].
fn rebuild_goal_machine_comparison(
    operator: BitvectorComparisonOp,
    left: OldMachineTerm,
    right: OldMachineTerm,
) -> StoredConditionTerm {
    let (format, relation) = match operator {
        BitvectorComparisonOp::Overflows(format, operation) => {
            return StoredConditionTerm::written_overflow(
                format,
                operation,
                [&left, &right].map(MachineOperandView::Old),
            );
        }
        BitvectorComparisonOp::Compare(format, relation) => (format, relation),
    };
    let rebuilt = rebuild_machine_comparison(format, relation, left, right);
    let (_, _, operands) = rebuilt
        .producer_view()
        .comparison()
        .expect("rewritten comparison");
    if let Some(value) = crate::kernel::machine_integer::comparison::logical_comparison_decision(
        format, relation, operands,
    ) {
        return StoredConditionTerm::constant(value);
    }
    // Rewriting can expose an address mask that the comparison constructor canonicalizes.
    if rebuilt.as_pointer_alignment().is_some() {
        let [left, right] =
            operands.map(|operand| operand.written_predicate_operand().into_owned());
        return StoredConditionTerm::int64_equal(left, right);
    }
    rebuilt
}

/// [`rebuild_goal_machine_comparison`] for a goal comparison: the shared
/// walker substitutes each operand in place, with the same literal peel,
/// closed-word fold and lowering decision. A stored old-tree operand enters
/// through its written import. Admission is the comparison's shape; an
/// algebraic match operand keeps its native rewrite.
fn shared_goal_machine_comparison(
    condition: &StoredConditionTerm,
    [from, to]: [MachineOperandView<'_>; 2],
) -> Option<Result<StoredConditionTerm, AtomicRewriteRefusal>> {
    let (format, relation, operands) = condition.producer_view().comparison()?;
    // A stored old-tree operand enters the shared walker through its
    // written import. An algebraic match keeps its native rewrite.
    if operands.iter().any(|operand| {
        matches!(
            operand,
            MachineOperandView::Old(OldMachineTerm::AlgebraicMatch { .. })
        )
    }) {
        return None;
    }
    let [left, right] = operands.map(|operand| match operand {
        MachineOperandView::Shared(root) => std::borrow::Cow::Borrowed(root),
        MachineOperandView::Old(_) => {
            std::borrow::Cow::Owned(KernelTerm::written_machine_operand_view(format, operand))
        }
    });
    let (left, right) = (left.as_ref(), right.as_ref());
    let leaf = written_leaf_rewrite_for(
        from,
        to,
        format.format().bits() == 64 && relation == CompareRelation::Equal,
    );
    let (Some(mut new_left), Some(mut new_right)) = (
        shared::rewrite(left, from, to, &leaf),
        shared::rewrite(right, from, to, &leaf),
    ) else {
        return Some(Err(
            "`rewrite` cannot substitute this native equality in the selected condition".into(),
        ));
    };
    // An imported operand the substitution left alone keeps the goal as
    // written, so an absent equality is still reported absent.
    let imported = operands
        .iter()
        .any(|operand| matches!(operand, MachineOperandView::Old(_)));
    if imported && &new_left == left && &new_right == right {
        return Some(Ok(condition.clone()));
    }
    let narrow = matches!(
        format,
        MachineIntegerType::Int32 | MachineIntegerType::UInt32
    );
    if narrow {
        new_left = shared::canonical_literal_operand(format, new_left);
        new_right = shared::canonical_literal_operand(format, new_right);
    }
    if narrow
        && relation == CompareRelation::Equal
        && (&new_left != left || &new_right != right)
        && let (Some(a), Some(b)) = (
            MachineOperandView::Shared(&new_left).written_word32(),
            MachineOperandView::Shared(&new_right).written_word32(),
        )
    {
        return Some(Ok(StoredConditionTerm::constant(a == b)));
    }
    let rebuilt = StoredConditionTerm::written_machine_comparison(
        format,
        relation,
        [&new_left, &new_right].map(MachineOperandView::Shared),
    );
    let (_, _, operands) = rebuilt
        .producer_view()
        .comparison()
        .expect("rewritten comparison");
    Some(Ok(
        match crate::kernel::machine_integer::comparison::logical_comparison_decision(
            format, relation, operands,
        ) {
            Some(value) => StoredConditionTerm::constant(value),
            None => rebuilt,
        },
    ))
}

pub(in crate::kernel) use shared::normalize_node as rebuild_normalized_machine_node;
pub(crate) use shared::normalize_selected_node as rebuild_selected_machine_node;
pub(in crate::kernel) use shared::transport_node as rebuild_transported_machine_node;

use super::fact_reasoning::exactly_available_fact;
use super::{PropositionObligation, PureFactStore};
use crate::kernel::CompareRelation;
use crate::kernel::OldMachineTerm;
use crate::kernel::binary_node;
use crate::kernel::binary_term;
use crate::kernel::*;
use crate::kernel::{OffsetTree, OffsetView};
use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap, HashSet};

/// A checked goal refinement and its path-local load-transport evidence.
/// Only this module can construct or change its semantic result.
pub(crate) struct CheckedEqualityRewrite {
    proposition: Proposition,
    facts: PureFactStore,
}

impl CheckedEqualityRewrite {
    /// The rewritten goal, stated in the one form the kernel gives a
    /// comparison of exact observations
    /// (`docs/internals/mathematical-integers.md#one-form-for-comparisons-of-observations`):
    /// substituting into `to_integer(x) == to_integer(y)` can leave
    /// `to_integer(old(n[0])) == 0`, which is the native `old(n[0]) == 0`.
    fn constructed(proposition: Proposition, facts: PureFactStore) -> Self {
        Self {
            proposition: crate::kernel::assumptions::canonical_observation_form(&proposition),
            facts,
        }
    }

    pub(crate) fn proposition(&self) -> &Proposition {
        &self.proposition
    }

    /// A presentation must round-trip to the checked result, including
    /// each read's version and type. Exact Integer simplification only
    /// compares the two written terms.
    pub(crate) fn try_present_as(&mut self, proposed: &Proposition) -> bool {
        // The result holds the one form of an observation comparison; a
        // presentation written the other way states the same goal.
        let proposed = &crate::kernel::assumptions::canonical_observation_form(proposed);
        if proposed == &self.proposition {
            return true;
        }
        if same_comparison_with_named_store_reads(&self.proposition, proposed) {
            self.proposition = proposed.clone();
            return true;
        }
        // Surface lowering folds constant Integer expressions while an
        // exact substitution can leave their arithmetic structure intact.
        // Accept only the same normalized claim used by the checked Integer
        // certificate rules; this compares the selected propositions alone
        // and neither imports ambient facts nor transports different reads.
        if let (Some(original), Some(candidate)) = (
            super::integer_arithmetic::integer_affine_claim(&self.proposition),
            super::integer_arithmetic::integer_affine_claim(proposed),
        ) && original == candidate
        {
            self.proposition = proposed.clone();
            return true;
        }
        false
    }

    /// Lowering a reflexive constructor comparison in an induction case
    /// yields true. Keep that spelling instead of an unraisable raw equality.
    pub(crate) fn try_present_induction_case_as(&mut self, proposed: &Proposition) -> bool {
        if matches!(
            &self.proposition,
            Proposition::Equal(Term::Algebraic(_), Term::Algebraic(_))
        ) && proposed.literal_condition() == Some((true, true))
            && super::fact_reasoning::computes_leaf(&self.proposition)
        {
            self.proposition = proposed.clone();
            return true;
        }
        self.try_present_as(proposed)
    }

    pub(crate) fn into_obligation<P, O>(
        self,
        presentation: P,
        outcome: Option<O>,
    ) -> (PropositionObligation<P, O>, PureFactStore) {
        let obligation = match outcome {
            Some(outcome) => {
                PropositionObligation::at_outcome(self.proposition, presentation, outcome)
            }
            None => PropositionObligation::new(self.proposition, presentation),
        };
        (obligation, self.facts)
    }
}

/// Name a detached read by the indexed store for the same cell in the same
/// snapshot. This comparison reads only the two operands and the selected
/// store receipt. It never changes the observed value or walks history.
fn same_comparison_with_named_store_reads(left: &Proposition, right: &Proposition) -> bool {
    fn same_operand(left: MachineOperandView<'_>, right: MachineOperandView<'_>) -> bool {
        crate::kernel::machine_operand_syntax_cmp(left, right).is_eq()
            || matches!((left.written_read_parts(), right.written_read_parts()),
                (Some((detached, address, kind)), Some((named, named_address, named_kind)))
                    if kind == named_kind && address == named_address
                        && named.names_detached_store_read(detached, address, kind))
    }

    let (Proposition::ConditionIs(left, truth), Proposition::ConditionIs(right, other_truth)) =
        (left, right)
    else {
        return false;
    };
    if truth != other_truth {
        return false;
    }
    let (Some((format, relation, left)), Some((other_format, other_relation, right))) = (
        left.producer_view().comparison(),
        right.producer_view().comparison(),
    ) else {
        return false;
    };
    (format, relation) == (other_format, other_relation)
        && left
            .into_iter()
            .zip(right)
            .all(|(left, right)| same_operand(left, right))
}

impl PureFactStore {
    /// Check one explicitly cited equality against the persistent premise
    /// index, then compute the exact substitution. This path never scans or
    /// rebuilds the ambient premise context. Goal lowering/unfolding precedes
    /// this rule; the returned obligation contains only the checked result.
    pub(crate) fn check_equality_rewrite(
        &self,
        goal: &Proposition,
        equality: &Proposition,
    ) -> Result<CheckedEqualityRewrite, String> {
        let admitted = equality_is_vacuous(equality)
            || self.materialization_available(equality)
            || self.integer_alpha_fact_available(equality)
            || reverse_equality(equality).is_some_and(|reverse| {
                self.materialization_available(&reverse)
                    || self.integer_alpha_fact_available(&reverse)
            });
        if !admitted {
            return Err(
                "`rewrite` requires its equality to be an exact available fact".to_string(),
            );
        }
        let proposition = rewrite_with_admitted_equality(goal, equality)?;
        Ok(CheckedEqualityRewrite::constructed(
            proposition,
            self.clone(),
        ))
    }
}

/// Whether `rewrite` by `equality` would replace the null pointer: its source
/// side, the left, is null. A search does not emit that step. This is not a
/// rule about literals but a guard for a round-trip gap on the pointer list:
/// the written `0` of the step's spelling does not lower to the null pointer
/// the goal holds, so the emitted `rewrite` would not replay. Machine and
/// Integer literal sources replay and stay allowed.
pub(crate) fn rewrite_source_is_null_pointer(equality: &Proposition) -> bool {
    let Proposition::ConditionIs(condition, true) = equality else {
        return false;
    };
    condition.pointer_equality().is_some_and(|pair| {
        pair.with_written(|pair| match pair {
            WrittenPointerEquality::Address([source, _]) => source.shared().is_null(),
            WrittenPointerEquality::Pointer([source, _]) => source.is_null(),
            WrittenPointerEquality::Offset(_) => false,
        })
    })
}

/// Whether a 64-bit equality is the canonical pointer alignment atom: one
/// operand masks a pointer's address word, the other is zero.
fn is_word64_pointer_alignment([left, right]: [MachineOperandView<'_>; 2]) -> bool {
    let zero = |word: MachineOperandView<'_>| {
        word.uint64_constant() == Some(0) || word.int64_constant() == Some(0)
    };
    [(left, right), (right, left)]
        .into_iter()
        .any(|(masked, other)| {
            zero(other)
                && masked
                    .pointer_alignment(MachineOperandView::integer_address)
                    .is_some()
        })
}

pub(crate) fn reverse_equality(equality: &Proposition) -> Option<Proposition> {
    if let Proposition::ConditionIs(condition, truth) = equality {
        if !truth {
            return None;
        }
        if let Some(pair) = condition.pointer_equality() {
            return Some(Proposition::condition_is(pair.mirrored(), true));
        }
        if let Some(reversed) = condition
            .root()
            .and_then(KernelTerm::mirrored_float_identity)
        {
            return Some(Proposition::condition_is(
                StoredConditionTerm::from_root(reversed)?,
                true,
            ));
        }
        let view = condition.producer_view();
        if let Some((format, CompareRelation::Equal, [a, b])) = view.comparison() {
            if format.format().bits() > 32 && format != MachineIntegerType::Int64 {
                return None;
            }
            // A pointer alignment `(p as uint64 & m) == 0` is one atom with
            // no written orientation: either spelling lowers to the masked
            // word first. Its reverse is a term no spelling lowers to, so a
            // `rewrite` written for it would not replay.
            if is_word64_pointer_alignment([a, b]) {
                return None;
            }
            return Some(Proposition::condition_is(
                StoredConditionTerm::written_machine_comparison_with_raw_reads(
                    format,
                    CompareRelation::Equal,
                    [b, a],
                ),
                true,
            ));
        }
        if view.is_bool_value_form() {
            return match view {
                crate::kernel::BooleanOperandView::Shared(root) => {
                    let KernelTermNode::BoolEqual { arguments: [a, b] } = root.node() else {
                        return None;
                    };
                    let reversed = KernelTerm::boolean_equal_raw([b.clone(), a.clone()]);
                    Some(Proposition::condition_is(
                        StoredConditionTerm::from_root(reversed)?,
                        true,
                    ))
                }
            };
        }
    }
    if let Some((IntegerComparisonOperator::Equal, [a, b], true)) =
        equality.written_integer_comparison()
    {
        return Some(Proposition::condition_is(
            IntegerComparisonOperator::Equal.written(b, a),
            true,
        ));
    }
    if let Proposition::Equal(Term::Algebraic(a), Term::Algebraic(b)) = equality {
        return Some(Proposition::Equal(
            Term::Algebraic(b.clone()),
            Term::Algebraic(a.clone()),
        ));
    }
    None
}

// Equality substitution cares about lexical variables, not the contents of
// immutable states. The shared checked collector also sees variables in
// pure-function arguments and registered load addresses.
fn rewrite_equality_variables(equality: &Proposition) -> Result<BTreeSet<Variable>, String> {
    let mut collector =
        crate::kernel::proof::term_rewrite::IntegerSubstitutionVariableCollector::checked();
    collector.collect(equality);
    if collector.exhausted() {
        return Err(
            "`rewrite` exhausted its work budget while checking binder capture".to_string(),
        );
    }
    let mut variables = BTreeSet::new();
    collector.extend_into(&mut variables);
    Ok(variables)
}

/// Candidate construction for smart planning over an explicit premise slice.
/// The result has no proof authority; certificate checking uses the indexed
/// `PureFactStore::check_equality_rewrite` rule instead.
pub(crate) fn rewrite_proposition_by_exact_equality(
    goal: &Proposition,
    equality: &Proposition,
    available: &[Proposition],
) -> Result<Proposition, String> {
    // Planning uses only the selected premises, in either orientation.
    // Discovering another equality through load chains or memory history is
    // a separate proof step, not part of applying this selected rewrite.
    let is_available = |fact: &Proposition| {
        available.contains(fact) || exactly_available_fact(fact, available).is_some()
    };
    if !equality_is_vacuous(equality)
        && !is_available(equality)
        && !reverse_equality(equality)
            .as_ref()
            .is_some_and(is_available)
    {
        return Err("`rewrite` requires its equality to be an exact available fact".to_string());
    }
    rewrite_with_admitted_equality(goal, equality)
}

/// Whether `equality` replaces some occurrence in `goal`. Smart planning
/// uses it to skip a rewrite that cannot apply; it has no proof authority,
/// and the checked `rewrite` step decides.
pub(crate) fn equality_rewrite_applies(goal: &Proposition, equality: &Proposition) -> bool {
    equality_rewrite_result(goal, equality).is_some()
}

/// The goal that `equality` rewrites `goal` to, when it replaces some
/// occurrence. Like `equality_rewrite_applies`, it has no proof authority.
pub(crate) fn equality_rewrite_result(
    goal: &Proposition,
    equality: &Proposition,
) -> Option<Proposition> {
    if equality_is_vacuous(equality) {
        return None;
    }
    rewrite_with_admitted_equality(goal, equality)
        .ok()
        .filter(|rewritten| rewritten != goal)
}

/// Rewrite `goal` by an admitted equality. A native comparison goal is the
/// Integer comparison of its exact observations, so an equality that names
/// nothing in the goal as written may rewrite that reading. Only the goal's
/// own constant number of readings are tried. A rewritten reading that still
/// compares two observations of one machine format is that native comparison
/// again: the Integer comparison of observations has no spelling of its own.
fn rewrite_with_admitted_equality(
    goal: &Proposition,
    equality: &Proposition,
) -> Result<Proposition, String> {
    let exact = rewrite_with_admitted_equality_as_written(goal, equality);
    if exact.is_ok() {
        return exact;
    }
    // Equality of mathematical integers implies equality of their residues.
    // This direction needs no in-range premise (unlike an order comparison).
    // Only the cited expression is visited, under the modular rule's bound.
    if let Proposition::ConditionIs(condition, truth) = equality
        && condition.operand_view().is_integer_comparison()
    {
        // A residue projection requires every machine observation in the
        // equality to have the target width, so 32-bit and 64-bit projections
        // are mutually exclusive: stop after the matching width.
        for width in [MachineIntegerType::UInt32, MachineIntegerType::UInt64] {
            if let Some(wrapped) = crate::kernel::machine_integer::modular::wrapped_equality_at(
                width,
                condition.producer_view(),
                *truth,
            ) {
                let replacement = (width == MachineIntegerType::UInt32)
                    .then(|| {
                        crate::kernel::machine_integer::modular::word32_rewrite_replacement(
                            condition.producer_view(),
                            *truth,
                        )
                    })
                    .flatten();
                if let Ok(rewritten) = rewrite_with_admitted_equality_reading(
                    goal,
                    &Proposition::condition_is(wrapped, true),
                    Some(ProjectedEquality {
                        original: equality,
                        replacement: replacement.as_ref(),
                    }),
                ) {
                    return Ok(rewritten);
                }
                break;
            }
        }
    }
    // An Integer equality `ConditionIs` already checked the goal's Integer
    // readings inside `rewrite_with_admitted_equality_as_written`, and a native
    // machine equality already tried rewriting the native comparison directly.
    let skip_integer_readings = matches!(
        equality,
        Proposition::ConditionIs(cond, true)
            if cond.operand_view().is_integer_comparison()
                || cond.operand_view().comparison().is_some()
    );
    if !skip_integer_readings {
        for reading in
            crate::kernel::machine_integer::comparison::integer_observations_of_native_comparison(
                goal,
            )
        {
            if let Ok(rewritten) = rewrite_with_admitted_equality_as_written(&reading, equality) {
                return Ok(native_reading(rewritten));
            }
        }
    }
    exact
}

/// The native comparison an Integer comparison of two computed observations
/// of one 32- or 64-bit format reads, built from the observed roots without
/// exporting them. `None` for any other comparison.
fn native_comparison_of_computed_observations(
    root: &KernelTerm,
    value: bool,
) -> Option<Proposition> {
    let KernelTermNode::IntegerCompare {
        operator,
        arguments,
    } = root.node()
    else {
        return None;
    };
    let observed = arguments.each_ref().map(|argument| match argument.node() {
        KernelTermNode::MachineObservation { format, operand }
            if matches!(format.format().bits(), 32 | 64)
                && !matches!(
                    operand.node(),
                    KernelTermNode::Variable(_)
                        | KernelTermNode::MemoryLoad { .. }
                        | KernelTermNode::MachineLiteral(_)
                ) =>
        {
            Some((*format, operand))
        }
        _ => None,
    });
    let [Some((format, left)), Some((right_format, right))] = observed else {
        return None;
    };
    if format != right_format {
        return None;
    }
    use crate::kernel::machine_integer::Relation;
    let (relation, left, right) =
        crate::kernel::machine_integer::comparison::order_integer_operands(
            *operator,
            [left, right],
            value,
        );
    let (relation, truth) = match relation {
        Relation::Equal => (CompareRelation::Equal, true),
        Relation::NotEqual => (CompareRelation::Equal, false),
        Relation::Less => (CompareRelation::LessThan, true),
        Relation::LessEqual => (CompareRelation::LessEqual, true),
    };
    let condition = crate::kernel::StoredConditionTerm::machine_compare_views(
        format,
        relation,
        [
            crate::kernel::MachineOperandView::Shared(left),
            crate::kernel::MachineOperandView::Shared(right),
        ],
    );
    condition
        .producer_view()
        .constant()
        .is_none()
        .then(|| Proposition::condition_is(condition, truth))
}

/// The native comparison a rewritten Integer reading of observations of one
/// machine format reads, or the reading itself when it compares anything
/// else, such as `to_integer(a) + to_integer(b)`.
fn native_reading(reading: Proposition) -> Proposition {
    if let Proposition::ConditionIs(condition, value) = &reading
        && let Some((native, value)) =
            crate::kernel::machine_integer::comparison::structural_native_comparison_of_integer_observation(
                condition.producer_view(),
                *value,
            )
    {
        return Proposition::condition_is(native, value);
    }
    reading
}

fn rewrite_with_admitted_equality_as_written(
    goal: &Proposition,
    equality: &Proposition,
) -> Result<Proposition, String> {
    rewrite_with_admitted_equality_reading(goal, equality, None)
}

/// Cheap O(1) filter for whether either operand of a native machine comparison
/// can observe as `source` (an `IntegerTerm::Machine` or `IntegerTerm::Constant`).
/// Returns `true` conservatively whenever conversion/cast/old syntax might fold.
fn native_comparison_may_observe_as(atomic: &Proposition, source: &IntegerTerm) -> bool {
    let Proposition::ConditionIs(condition, _) = atomic else {
        return false;
    };
    let Some((_, _, operands)) = condition.producer_view().comparison() else {
        return false;
    };
    let is_opaque_or_cast = |node: &KernelTermNode| {
        matches!(
            node,
            KernelTermNode::MachineCast { .. }
                | KernelTermNode::WrittenMachine(_)
                | KernelTermNode::ImportedScalar(_)
                | KernelTermNode::MachineObservationInput { .. }
                | KernelTermNode::IntegerToMachine { .. }
                | KernelTermNode::BoolCast { .. }
        )
    };
    operands.into_iter().any(|operand| match operand {
        MachineOperandView::Old(_) => true,
        MachineOperandView::Shared(term) => {
            if is_opaque_or_cast(term.node()) {
                return true;
            }
            match source {
                IntegerTerm::Constant(_) => {
                    matches!(term.node(), KernelTermNode::MachineLiteral(_))
                }
                IntegerTerm::Machine(machine) => match machine.shared_operand() {
                    Some(src_root) if !is_opaque_or_cast(src_root.node()) => {
                        match (term.node(), src_root.node()) {
                            (KernelTermNode::Variable(a), KernelTermNode::Variable(b)) => a == b,
                            (a, b) => std::mem::discriminant(a) == std::mem::discriminant(b),
                        }
                    }
                    _ => true,
                },
                _ => true,
            }
        }
    })
}

#[derive(Clone, Copy)]
struct ProjectedEquality<'a> {
    original: &'a Proposition,
    replacement: Option<&'a (MachineIntegerType, KernelTerm)>,
}

// A projected residue equality substitutes words inside machine expressions,
// even when its comparison is stored as exact Integer observations.
fn rewrite_with_admitted_equality_reading(
    goal: &Proposition,
    equality: &Proposition,
    projected: Option<ProjectedEquality<'_>>,
) -> Result<Proposition, String> {
    if equality_is_vacuous(equality) {
        return Ok(goal.clone());
    }
    let byte_equality = signed_byte_equality_as_byte_equality(equality);
    let equality = byte_equality.as_ref().unwrap_or(equality);
    let binding_equality = projected.map_or(equality, |projection| projection.original);
    enum RewriteTask<'a> {
        Visit(&'a Proposition),
        BuildAnd,
        BuildOr,
        BuildNot,
        BuildImplies,
        BuildForAll {
            var: QuantifierBinder,
            sort: Sort,
            name: BinderName,
        },
        BuildExists {
            name: String,
            var: QuantifierBinder,
            sort: Sort,
        },
    }

    let integer_source = match equality {
        Proposition::ConditionIs(condition, true) => {
            crate::kernel::machine_integer::comparison::written_integer_comparison(
                condition.operand_view(),
            )
            .and_then(|(operator, [from, _])| {
                (operator == IntegerComparisonOperator::Equal
                    && matches!(
                        from.as_ref(),
                        IntegerTerm::Machine(_) | IntegerTerm::Constant(_)
                    ))
                .then_some(from)
            })
        }
        _ => None,
    };
    let mut tasks = vec![RewriteTask::Visit(goal)];
    let mut results: Vec<(Proposition, bool)> = Vec::new();
    let equality_variables = std::cell::OnceCell::new();
    let mut blocked_by_binder = false;
    while let Some(task) = tasks.pop() {
        crate::instrumentation::record_deterministic_work(1);
        match task {
            RewriteTask::Visit(proposition) => match proposition {
                Proposition::And(left, right) => {
                    tasks.push(RewriteTask::BuildAnd);
                    tasks.push(RewriteTask::Visit(right));
                    tasks.push(RewriteTask::Visit(left));
                }
                Proposition::Or(left, right) => {
                    tasks.push(RewriteTask::BuildOr);
                    tasks.push(RewriteTask::Visit(right));
                    tasks.push(RewriteTask::Visit(left));
                }
                Proposition::Not(body) => {
                    tasks.push(RewriteTask::BuildNot);
                    tasks.push(RewriteTask::Visit(body));
                }
                Proposition::Implies(antecedent, consequent) => {
                    tasks.push(RewriteTask::BuildImplies);
                    tasks.push(RewriteTask::Visit(consequent));
                    tasks.push(RewriteTask::Visit(antecedent));
                }
                Proposition::ForAll {
                    var,
                    sort,
                    body,
                    name,
                } => {
                    if equality_variables
                        .get_or_init(|| rewrite_equality_variables(binding_equality))
                        .as_ref()
                        .map_err(Clone::clone)?
                        .contains(var)
                    {
                        // Substitution below this binder could replace a bound
                        // occurrence or capture a variable in the replacement.
                        blocked_by_binder = true;
                        results.push((proposition.clone(), false));
                    } else {
                        tasks.push(RewriteTask::BuildForAll {
                            var: *var,
                            sort: sort.clone(),
                            name: name.clone(),
                        });
                        tasks.push(RewriteTask::Visit(body));
                    }
                }
                Proposition::Exists {
                    name,
                    var,
                    sort,
                    body,
                } => {
                    if equality_variables
                        .get_or_init(|| rewrite_equality_variables(binding_equality))
                        .as_ref()
                        .map_err(Clone::clone)?
                        .contains(var)
                    {
                        blocked_by_binder = true;
                        results.push((proposition.clone(), false));
                    } else {
                        tasks.push(RewriteTask::BuildExists {
                            name: name.clone(),
                            var: *var,
                            sort: sort.clone(),
                        });
                        tasks.push(RewriteTask::Visit(body));
                    }
                }
                atomic => {
                    // Select the equivalent Integer reading at each leaf,
                    // including when another leaf already rewrote directly.
                    // The source's complete interned observation identity
                    // selects its carrier and proves a root occurrence.
                    let reading = integer_source
                        .as_ref()
                        .filter(|_| projected.is_none())
                        .filter(|source| native_comparison_may_observe_as(atomic, source))
                        .and_then(|source| {
                            crate::kernel::machine_integer::comparison::integer_observations_of_native_comparison(
                                atomic,
                            )
                            .into_iter()
                            .find(|reading| {
                                reading.written_integer_comparison().is_some_and(
                                    |(_, operands, _)| operands.contains(source),
                                )
                            })
                        });
                    let selected = reading.as_ref().unwrap_or(atomic);
                    let rewritten = if let Some(projection) = projected {
                        rewrite_atomic_by_word_equality(selected, equality, projection.replacement)
                    } else {
                        rewrite_atomic_proposition_by_exact_equality(selected, equality)
                    };
                    match rewritten {
                        Ok(Proposition::ConditionIs(condition, value)) => {
                            if condition.producer_view().is_bool_value_form() {
                                let claim = boolean_equality_literal_claim(
                                    condition.producer_view(),
                                    value,
                                )
                                .unwrap_or_else(|| Proposition::ConditionIs(condition, value));
                                results.push((claim, true));
                                continue;
                            }
                            // A rewritten Integer comparison of two computed
                            // observations of one 32- or 64-bit format is the native
                            // comparison, as lowering spells its written form:
                            // rewriting `result` in `to_integer(result) ==
                            // to_integer(x + 4)` gives `(x + 3) == (x + 4)`. It is
                            // built from the two observed roots, so its cost does
                            // not depend on their size. A leaf operand keeps the
                            // Integer form, and a literal takes its form from
                            // `canonical_observation_form`.
                            if let Some(native) = condition.root().and_then(|root| {
                                native_comparison_of_computed_observations(root, value)
                            }) {
                                results.push((native, true));
                                continue;
                            }
                            if matches!(
                                condition.root().map(KernelTerm::node),
                                Some(
                                    KernelTermNode::BoolLiteral(_)
                                        | KernelTermNode::IntegerCompare { .. }
                                        | KernelTermNode::AddressEqual { .. }
                                        | KernelTermNode::AddressOffsetEqual { .. }
                                        | KernelTermNode::PointerEqual(_)
                                )
                            ) {
                                results.push((Proposition::ConditionIs(condition, value), true));
                                continue;
                            }
                            let condition =
                                super::term_rewrite::folded_stored_machine_condition(condition);
                            // Lowering spells a comparison with exactly one Boolean
                            // literal as a truth claim on the other operand.
                            let rewritten =
                                boolean_equality_literal_claim(condition.producer_view(), value);
                            results.push((
                                rewritten
                                    .unwrap_or_else(|| Proposition::condition_is(condition, value)),
                                true,
                            ));
                        }
                        Ok(rewritten) => results.push((rewritten, true)),
                        Err(AtomicRewriteRefusal::Absent(_)) => {
                            results.push((atomic.clone(), false));
                        }
                        Err(refusal) => return Err(refusal.into()),
                    }
                }
            },
            RewriteTask::BuildAnd | RewriteTask::BuildOr | RewriteTask::BuildImplies => {
                let (right, right_changed) = results.pop().expect("right rewrite result");
                let (left, left_changed) = results.pop().expect("left rewrite result");
                let rewritten = match task {
                    RewriteTask::BuildAnd => Proposition::And(Box::new(left), Box::new(right)),
                    RewriteTask::BuildOr => Proposition::Or(Box::new(left), Box::new(right)),
                    RewriteTask::BuildImplies => {
                        Proposition::Implies(Box::new(left), Box::new(right))
                    }
                    _ => unreachable!(),
                };
                results.push((rewritten, left_changed || right_changed));
            }
            RewriteTask::BuildNot => {
                let (body, changed) = results.pop().expect("negation rewrite result");
                results.push((Proposition::Not(Box::new(body)), changed));
            }
            RewriteTask::BuildForAll { var, sort, name } => {
                let (body, changed) = results.pop().expect("universal rewrite result");
                results.push((
                    Proposition::ForAll {
                        var,
                        sort,
                        name,
                        body: Box::new(body),
                    },
                    changed,
                ));
            }
            RewriteTask::BuildExists { name, var, sort } => {
                let (body, changed) = results.pop().expect("existential rewrite result");
                results.push((
                    Proposition::Exists {
                        name,
                        var,
                        sort,
                        body: Box::new(body),
                    },
                    changed,
                ));
            }
        }
    }
    let (rewritten, changed) = results.pop().expect("root rewrite result");
    debug_assert!(results.is_empty());
    changed
        .then_some(rewritten)
        .ok_or_else(|| {
            if blocked_by_binder {
                "`rewrite` cannot substitute an equality through a quantifier that binds one of its variables".to_string()
            } else {
                "`rewrite` equality does not occur in the current goal".to_string()
            }
        })
}

/// One byte, one name: an admitted `int8(u) == k`, with `u` a byte load and
/// `k` in `-128..=127`, rewrites as `u == k mod 256`.
///
/// A signed byte read is `OldMachineTerm::signed_byte(u)`, the conversion
/// of the byte's single (unsigned) name `u`, so every occurrence of the
/// signed read contains `u`. Substituting `u` therefore rewrites both the
/// signed reads (`int8(k mod 256)` folds back to `k`) and the unsigned reads
/// the original equality could not reach. Soundness: a `UInt8` load holds one
/// zero-extended byte, `0..=255`, and the conversion maps that range
/// bijectively onto `-128..=127`, so `int8(u) == k` holds exactly when
/// `u == k mod 256`. A constant outside `-128..=127` is the conversion of no
/// byte; that equality is kept as written and never becomes a satisfiable
/// byte equality. The reverse orientation `k == int8(u)`, which replaces a
/// constant, is also kept as written. The check is the equality's own two
/// operands; nothing else is consulted.
fn signed_byte_equality_as_byte_equality(equality: &Proposition) -> Option<Proposition> {
    let Proposition::ConditionIs(condition, true) = equality else {
        return None;
    };
    let (
        MachineIntegerType::Int32 | MachineIntegerType::UInt32,
        CompareRelation::Equal,
        [from, to],
    ) = condition.operand_view().comparison()?
    else {
        return None;
    };
    let (MachineCastSpelling::Generic, MachineIntegerType::UInt8, MachineIntegerType::Int8, byte) =
        from.cast()?
    else {
        return None;
    };
    let kind = byte.read_kind().or_else(|| {
        byte.variable()
            .and_then(crate::kernel::registered_load_kind_for_variable)
    });
    if kind != Some(LoadKind::UInt8) {
        return None;
    }
    let signed = i8::try_from(to.word32_constant()? as i32).ok()?;
    let format = MachineIntegerType::Int32;
    let literal = OldMachineTerm::constant(u32::from(signed as u8));
    // A registered variable and the read it names are distinct substitution patterns.
    let byte = match byte.variable() {
        Some(var) => KernelTerm::variable(KernelType::Program(format.program_type()), *var),
        None => KernelTerm::retained_machine_operand(format, byte),
    };
    let root = KernelTerm::boolean_comparison_raw(
        format,
        CompareRelation::Equal,
        [
            byte,
            KernelTerm::retained_machine_operand(format, MachineOperandView::Old(&literal)),
        ],
    );
    Some(Proposition::condition_is(
        StoredConditionTerm::from_root(root).expect("machine equality is Boolean"),
        true,
    ))
}

/// Whether rewriting by this equality cannot change any goal: it states
/// that a term equals itself (a 32-bit word up to one σ, rule K6), or it has
/// already simplified to `true`.
///
/// Both arise when the prover resolves two forms a proof script still
/// distinguishes. The step is then vacuous rather than wrong, so it must not
/// be reported as a missing occurrence or an unsupported equality shape.
fn equality_is_vacuous(equality: &Proposition) -> bool {
    if equality.literal_condition() == Some((true, true)) {
        return true;
    }
    if let Proposition::ConditionIs(condition, true) = equality {
        let view = condition.operand_view();
        if let Some([left, right]) = view.float_identity_operands() {
            return left.syntax_equal(right);
        }
        if let Some([left, right]) = view.pointer_addresses() {
            return left.syntax_equal(&right);
        }
        if let Some([left, right]) = view.pointer_offsets() {
            return left.syntax_equal(&right);
        }
        if view.comparison().is_none() && !view.is_integer_comparison() {
            return false;
        }
    }
    if let Some((IntegerComparisonOperator::Equal, [left, right], true)) =
        equality.written_integer_comparison()
    {
        if left == right {
            return true;
        }
        let (IntegerTerm::Machine(left), IntegerTerm::Machine(right)) =
            (left.as_ref(), right.as_ref())
        else {
            return false;
        };
        // This is a word equality only when both exact observations use
        // the same format. Signed and unsigned Integer values differ.
        let format = left.ty();
        if format != right.ty() || format.format().bits() != 32 {
            return false;
        }
        let (left, right) = (left.operand_view(), right.operand_view());
        let sign_cast_of = |left: MachineOperandView<'_>, right: MachineOperandView<'_>| {
            left.cast()
                .is_some_and(|(encoding, source, destination, child)| {
                    encoding == MachineCastSpelling::Generic
                        && is_sign_cast32(source, destination)
                        && child.retain(format) == right.retain(format)
                })
        };
        return sign_cast_of(left, right) || sign_cast_of(right, left);
    }
    match equality {
        Proposition::Equal(Term::Algebraic(left), Term::Algebraic(right)) => left == right,
        _ if let Some((format, CompareRelation::Equal, [left, right], true)) =
            equality.written_machine_comparison() =>
        {
            match format {
                MachineIntegerType::Int32 | MachineIntegerType::UInt32 => {
                    left == right || left.is_sign_cast32_of(right)
                }
                MachineIntegerType::Int64 => left == right,
                _ => false,
            }
        }
        _ => false,
    }
}

/// `rewrite` looks through a load variable: the rewritten term may occur
/// inside the address of the load the variable stands for. Rewriting that
/// address and taking the canonical form of the rewritten load gives the
/// load variable (or recorded value) for the rewritten read — equality
/// substitution is congruent through a load whether the load is written as a
/// term or named by its variable. Deterministic: the registry view and the
/// canonical form are the same on check.
fn rewrite_through_load_variable(
    term: &OldMachineTerm,
    rewrite_pointer: &impl Fn(&Address) -> Address,
) -> Option<OldMachineTerm> {
    let variable = term.written_variable()?;
    if !crate::kernel::is_load_variable(variable) {
        return None;
    }
    // Rewrite the address at the state where this load was observed.
    // Its canonical state may be a projected placeholder: it preserves
    // the original cell's value, but need not preserve a different address
    // exposed by the equality. The current epoch's origin retains that
    // execution history, just as it does for checked load transport.
    // Without a live origin, keep the variable's defining state.
    let (point, pointer) = crate::kernel::eval::registered_load_origin_point_for_variable(variable)
        .or_else(|| crate::kernel::eval::registered_load_point_for_variable(variable))?;
    let kind = crate::kernel::registered_load_kind_for_variable(variable)?;
    let rewritten = rewrite_pointer(&pointer);
    if rewritten == pointer {
        return None;
    }
    // Address substitution preserves this observation's byte dependency:
    // the read at the new address accesses what the original read did.
    let bytes = crate::kernel::registered_load_bytes_for_variable(variable)?;
    // The read at the rewritten address is named as lowering names it: by
    // its version, never by a value its cell holds, so the rewritten goal
    // is the one writing the new address gives (`a[j]` to `a[i]`, not to
    // what `a[i]` stores).
    Some(crate::kernel::eval::canonical_form_of_load_at_width(
        &point, rewritten, kind, bytes,
    ))
}

/// Read definitions selected by one address substitution. Cache by read
/// identity, not by a deep memory or address key; misses are shared too.
type PointerReadRewrites = RefCell<HashMap<AddressBase, Option<Address>>>;

/// Substitute through the selected read-definition chain, then rebuild it
/// outward. The explicit stack is bounded by those definitions, not a depth
/// cutoff. A repeated identity refuses a cyclic definition without looping.
fn rewrite_through_loaded_address_base(
    pointer: &Address,
    rewrite_pointer: &impl Fn(&Address) -> Address,
    cache: &PointerReadRewrites,
) -> Option<Address> {
    fn name_read(
        site: &crate::kernel::ProgramPoint,
        address: Address,
        scalar: Option<(LoadKind, u32)>,
    ) -> Address {
        crate::instrumentation::record_deterministic_work(1);
        let bytes = scalar.map_or(crate::kernel::C_POINTER_BYTE_WIDTH, |(_, bytes)| bytes);
        let point = site.reread_at_site(&address, Some(bytes));
        match scalar {
            Some((kind, _)) => Address::symbolic(crate::kernel::eval::mint_load_variable_at(
                &point, &address, kind, site, bytes,
            )),
            None => crate::kernel::Load::at(point, &address).address(),
        }
    }

    let mut cursor = pointer.clone();
    let mut seen = HashSet::new();
    let mut frames = Vec::new();
    let mut result = loop {
        crate::instrumentation::record_deterministic_work(1);
        let cached = cache.borrow().get(&cursor.base).cloned();
        if let Some(cached) = cached {
            break cached;
        }
        if !seen.insert(cursor.base.clone()) {
            break None;
        }
        let definition = match &cursor.base {
            // A rewritten pointer read is made where the read it rewrites was.
            AddressBase::Load(load) => Some((load.point().clone(), load.cell().clone(), None)),
            // A load variable's read is made at its origin point, or where it
            // was registered when it has no recorded origin.
            AddressBase::Symbolic(variable) if crate::kernel::is_load_variable(variable) => {
                let term = OldMachineTerm::var(*variable);
                crate::kernel::eval::scalar_read_observation(
                    crate::kernel::MachineOperandView::Old(&term),
                )
                .map(|read| {
                    (
                        read.origin.unwrap_or(read.point),
                        read.pointer,
                        Some((read.kind, read.bytes)),
                    )
                })
            }
            _ => None,
        };
        let Some((site, address, scalar)) = definition else {
            cache.borrow_mut().insert(cursor.base.clone(), None);
            break None;
        };
        let rewritten = rewrite_pointer(&address);
        if rewritten != address {
            let named = Some(name_read(&site, rewritten, scalar));
            cache
                .borrow_mut()
                .insert(cursor.base.clone(), named.clone());
            break named;
        }
        frames.push((cursor.base.clone(), site, scalar, address.offset.clone()));
        cursor = address;
    };
    for (block, site, scalar, displacement) in frames.into_iter().rev() {
        result = result.map(|address| {
            name_read(
                &site,
                address.with_offset(AddressOffset::add(address.offset.clone(), displacement)),
                scalar,
            )
        });
        cache.borrow_mut().insert(block, result.clone());
    }
    result.map(|base| {
        base.with_offset(AddressOffset::add(
            base.offset.clone(),
            pointer.offset.clone(),
        ))
    })
}

/// Congruence inside pure-function arguments and other explicit logical
/// terms missed by the structural address rewrite. A whole symbolic pointer
/// uses capture-avoiding variable substitution; other pointer equalities use
/// exact matching and refuse internal binders whose scope is unsupported.
/// Neither path searches an ambient proof state or changes load states.
fn pointer_congruence_rewrite(
    goal: &Proposition,
    left: &Address,
    right: &Address,
) -> Option<Proposition> {
    let mut rewrite = if let AddressBase::Symbolic(variable) = left.base
        && matches!(left.offset.view(), OffsetView::Constant(0))
    {
        crate::kernel::proof::term_rewrite::TermRewrite::for_pointer_address_variable(
            variable, right,
        )
    } else {
        crate::kernel::proof::term_rewrite::TermRewrite::for_pointer_exact(left, right)
    };
    // Integer machine observations retain reads as registered variables.
    // Rewrite their selected addresses, keeping the exact state and kind,
    // just as the native-condition path does for the same pointer equality.
    rewrite.enable_registered_load_resolution();
    let rewritten = rewrite.proposition(goal);
    (rewrite.refusal().is_none() && &rewritten != goal).then_some(rewritten)
}

fn pointer_offset_congruence_rewrite(
    goal: &Proposition,
    left: &AddressOffset,
    right: &AddressOffset,
) -> Option<Proposition> {
    let mut rewrite = super::term_rewrite::TermRewrite::for_pointer_offset_exact(left, right);
    rewrite.enable_registered_load_resolution();
    let rewritten = rewrite.proposition(goal);
    (rewrite.refusal().is_none() && &rewritten != goal).then_some(rewritten)
}

/// Why one atomic proposition was not rewritten by an equality.
#[derive(Debug)]
enum AtomicRewriteRefusal {
    /// The equality's side does not occur in the proposition: it is left as
    /// it is, and a compound goal may still rewrite elsewhere.
    Absent(String),
    /// The rewrite is not admitted here.
    Refused(String),
}

impl From<String> for AtomicRewriteRefusal {
    fn from(message: String) -> Self {
        Self::Refused(message)
    }
}

impl From<&str> for AtomicRewriteRefusal {
    fn from(message: &str) -> Self {
        Self::Refused(message.to_string())
    }
}

impl From<AtomicRewriteRefusal> for String {
    fn from(refusal: AtomicRewriteRefusal) -> Self {
        match refusal {
            AtomicRewriteRefusal::Absent(message) | AtomicRewriteRefusal::Refused(message) => {
                message
            }
        }
    }
}

// Address annotations describe a producer's object class, not the bits
// observed by a numeric equality. Keep the pointer and mask themselves
// exact; no pointer-value or memory-state identity is substituted.
fn same_address_observation(left: MachineOperandView<'_>, right: MachineOperandView<'_>) -> bool {
    fn key(term: MachineOperandView<'_>) -> Option<(&Address, Option<u64>)> {
        if let Some(pointer) = term.written_integer_address() {
            return Some((pointer, None));
        }
        let (MachineIntegerType::UInt64, MachineBinaryOp::BitwiseAnd, [left, right]) =
            term.binary()?
        else {
            return None;
        };
        let (pointer, mask) = if let Some(pointer) = left.written_integer_address() {
            (pointer, right)
        } else {
            (right.written_integer_address()?, left)
        };
        Some((pointer, Some(mask.uint64_constant()?)))
    }
    matches!((key(left), key(right)), (Some(a), Some(b)) if a == b)
}
/// Rebuild only a selected read's address, preserving its observation width.
fn rewrite_read_address(term: &OldMachineTerm, address: Address) -> OldMachineTerm {
    let read =
        crate::kernel::eval::scalar_read_observation(crate::kernel::MachineOperandView::Old(term))
            .expect("selected read");
    crate::kernel::eval::scalar_read_for_exact_cell_at(&read.point, &address, read.kind, read.bytes)
}

fn rewrite_shared_pointer_reads(
    value: &SharedMachineIntegerTerm,
    rewrite_pointer: &impl Fn(&Address) -> Address,
    rewrite_word: impl Fn(&OldMachineTerm) -> OldMachineTerm,
) -> Option<SharedMachineIntegerTerm> {
    crate::kernel::memory_history::map_shared_pointer_index_with_written_reads(
        value,
        |word| Some(rewrite_word(word)),
        rebuild_transported_machine_node,
        |root| {
            let read = root.owned_integer_read()?;
            let KernelType::Program(ty) = root.ty() else {
                return None;
            };
            let format = MachineIntegerType::from_program_type(*ty)?;
            if format.format().bits() > 64 || !read.is_registered_at_format(format) {
                return None;
            }

            let readback = crate::kernel::eval::written_read_observation(&read);
            let rewritten = rewrite_pointer(&readback.pointer);
            let address = KernelTerm::scalar_read_address(&rewritten)?;
            let selected = crate::kernel::eval::select_exact_scalar_cell(
                &readback.point,
                &rewritten,
                readback.kind,
                readback.bytes,
            );
            // Preserve the legacy load-identity comparison and registration
            // without producing a word for either side.
            if selected.written_read(readback.kind).borrowed_identity() == read.borrowed_identity()
            {
                return Some(root.clone());
            }

            Some(KernelTerm::shared_scalar_read_descriptor(
                format,
                selected.parts().0,
                &address,
                readback.kind,
            ))
        },
    )
}

fn matches_rewrite_source(term: &OldMachineTerm, from: &OldMachineTerm) -> bool {
    term == from
        || same_address_observation(MachineOperandView::Old(term), MachineOperandView::Old(from))
        // Load variables and load terms of one atom are the
        // same occurrence.
        || crate::kernel::terms_have_same_canonical_form(term, from)
}

fn rewrite_term(
    term: &OldMachineTerm,
    from: &OldMachineTerm,
    to: &OldMachineTerm,
) -> OldMachineTerm {
    rewrite_term_as(term, from, to, None)
}

/// [`rewrite_term`] with the replacement's program type when its caller
/// knows it. A bare written variable does not carry its type, and the
/// literal widening recovery below needs it to write the conversion its
/// recovered widening implies.
fn rewrite_term_as(
    term: &OldMachineTerm,
    from: &OldMachineTerm,
    to: &OldMachineTerm,
    to_format: Option<MachineIntegerType>,
) -> OldMachineTerm {
    // Matching compares each subterm's canonical form with the source's;
    // the scope lets a subterm reuse the form its parent's comparison built.
    let _scope = crate::kernel::memory_history::CanonicalFormScope::enter();
    fn rewrite_offset(
        offset: &AddressOffset,
        from: &OldMachineTerm,
        to: &OldMachineTerm,
    ) -> AddressOffset {
        match offset.view() {
            OffsetView::Add(left, right) => AddressOffset::add(
                rewrite_offset(left, from, to),
                rewrite_offset(right, from, to),
            ),
            OffsetView::Int32Scaled {
                index: value,
                byte_width,
            } => crate::kernel::memory_history::rebuild_scaled_pointer_index(
                rewrite_pointer_index(&value, from, to),
                byte_width,
                None,
            ),
            OffsetView::Int64Scaled {
                index: value,
                byte_width,
                unsigned,
            } => crate::kernel::memory_history::rebuild_scaled_pointer_index(
                rewrite_pointer_index(&value, from, to),
                byte_width,
                Some(unsigned),
            ),
            OffsetView::Constant(_) | OffsetView::Variable(_) => offset.clone(),
        }
    }
    if matches_rewrite_source(term, from) {
        return to.clone();
    }
    // Widening a literal folds away the cast node. Recover only a
    // matching 32-to-64-bit cast of the cited constant. If both casts
    // produce the same full-width literal, keep the replacement's format.
    if from.written_word32_bits().is_some() {
        use MachineIntegerType as T;
        let casts: &[(T, fn(OldMachineTerm) -> OldMachineTerm)] = match term.written_literal_bits()
        {
            Some((T::Int64, _)) => &[
                (T::Int32, OldMachineTerm::int64_from_32),
                (T::UInt32, OldMachineTerm::int64_from_uint32),
            ],
            Some((T::UInt64, _)) => &[
                (T::UInt32, OldMachineTerm::uint64_from_32),
                (T::Int32, OldMachineTerm::uint64_from_int32),
            ],
            _ => &[],
        };
        if !casts.is_empty() {
            let replacement_format = match to {
                OldMachineTerm::ClickFunctionApplication { declared, .. } => match declared.get() {
                    Some(KernelType::Program(ty)) => T::from_program_type(*ty),
                    _ => None,
                },
                _ => MachineOperandView::from(to).word_argument().0,
            };
            if let Some((source, cast)) = casts
                .iter()
                .filter(|(_, cast)| cast(from.clone()) == *term)
                .min_by_key(|(source, _)| Some(*source) != replacement_format)
            {
                // A bare written `int32` word under a recovered `uint32`
                // widening is converted to `uint32` first, as written.
                if to_format == Some(T::Int32)
                    && *source == T::UInt32
                    && to.sign_cast32_operand().is_none()
                    && to.written_literal_bits().is_none()
                {
                    return cast(OldMachineTerm::Cast {
                        spelling: MachineCastSpelling::Generic,
                        from: T::Int32,
                        to: T::UInt32,
                        value: Box::new(to.clone()),
                    });
                }
                return cast(to.clone());
            }
        }
    }
    let binary = |left: &OldMachineTerm, right: &OldMachineTerm| {
        (
            rewrite_term_as(left, from, to, to_format),
            rewrite_term_as(right, from, to, to_format),
        )
    };
    // Substituting a constant can leave a two-constant operation
    // (`0 + 1` after `rewrite(len, 0)` in a `len + 1` goal). It folds
    // through the constructor lowering uses, so the rewritten goal lowers
    // back to itself; the fold reads only the two literals.
    match term {
        OldMachineTerm::SharedLeaf(_) => term.clone(),
        binary_term!(Int32, Multiply, left, right) => OldMachineTerm::multiply(
            rewrite_term_as(left, from, to, to_format),
            rewrite_term_as(right, from, to, to_format),
        ),
        binary_term!(Int32, BitwiseAnd, left, right) => OldMachineTerm::bitwise_and(
            rewrite_term_as(left, from, to, to_format),
            rewrite_term_as(right, from, to, to_format),
        ),
        binary_term!(Int32, ShiftLeft, left, right) => {
            // The term denotes the shifted bits; signed C overflow is
            // checked separately during expression evaluation. Preserve
            // unsigned high-bit results when substitution makes both
            // operands constant.
            OldMachineTerm::unsigned_shift_left(
                rewrite_term_as(left, from, to, to_format),
                rewrite_term_as(right, from, to, to_format),
            )
        }
        // The same at `uint32`, whose operators and constants keep their
        // format.
        binary_term!(UInt32, Multiply, left, right) => OldMachineTerm::multiply_at(
            MachineIntegerType::UInt32,
            rewrite_term_as(left, from, to, to_format),
            rewrite_term_as(right, from, to, to_format),
        ),
        binary_term!(UInt32, BitwiseAnd, left, right) => OldMachineTerm::bitwise_and_at(
            MachineIntegerType::UInt32,
            rewrite_term_as(left, from, to, to_format),
            rewrite_term_as(right, from, to, to_format),
        ),
        binary_term!(UInt32, ShiftLeft, left, right) => OldMachineTerm::uint32_shift_left(
            rewrite_term_as(left, from, to, to_format),
            rewrite_term_as(right, from, to, to_format),
        ),
        OldMachineTerm::PureFunctionApplication { name, arguments } => {
            OldMachineTerm::rebuild_pure_application(
                name.clone(),
                arguments
                    .iter()
                    .map(|argument| rewrite_term_as(argument, from, to, to_format))
                    .collect(),
            )
        }
        // The memory state is fixed, but its address is an ordinary
        // expression: exact equality substitution is congruent there too.
        OldMachineTerm::MemoryLoad(_, pointer, _) => rewrite_read_address(
            term,
            pointer.with_offset(rewrite_offset(&pointer.offset, from, to)),
        ),
        OldMachineTerm::IntegerAddress(pointer, class) => {
            crate::kernel::KernelTerm::written_object_pointer_word(
                MachineIntegerType::UInt64,
                &pointer.with_offset(rewrite_offset(&pointer.offset, from, to)),
                class.class(),
            )
        }
        OldMachineTerm::RetainedVariable(_) => rewrite_through_load_variable(term, &|pointer| {
            pointer.with_offset(rewrite_offset(&pointer.offset, from, to))
        })
        .unwrap_or_else(|| term.clone()),
        OldMachineTerm::If { .. }
        | OldMachineTerm::BoolCast { .. }
        | OldMachineTerm::RangeFold { .. }
        | OldMachineTerm::ClickFunctionApplication { .. }
        | OldMachineTerm::PureApplicationCount(_)
        | OldMachineTerm::AlgebraicMatch { .. }
        | OldMachineTerm::IntegerToMachine { .. } => {
            let mut rewrite = super::term_rewrite::TermRewrite::for_bits(from, to);
            let rewritten = rewrite.bits(term);
            // The walker reports a scope it will not substitute through,
            // or exhausted work, by setting a flag and handing back a
            // placeholder constant. That placeholder is not a rewritten
            // term: keeping it replaced an unfolded `match` by `0` and
            // let `rewrite` close false goals. Declining an occurrence is
            // always a sound substitution, so the term stays as it was.
            if rewrite.refusal().is_some() {
                term.clone()
            } else {
                rewritten
            }
        }
        OldMachineTerm::RetainedLiteral(_) => term.clone(),
        term => match (term.as_binary(), term.as_unary()) {
            (Some((op, left, right)), _) => {
                let (left, right) = binary(left, right);
                if let crate::kernel::BitvectorBinaryOp::Machine(format, operator) = op
                    && let Some(folded) = literal_binary(format, operator, &left, &right)
                {
                    return folded;
                }
                let written_words = || {
                    [&left, &right].into_iter().all(|word| {
                        crate::kernel::MachineOperandView::from(word)
                            .written_word32()
                            .is_some()
                    })
                };
                if !op.is_bitvector32()
                    || (matches!(
                        op,
                        crate::kernel::BitvectorBinaryOp::Machine(
                            _,
                            MachineBinaryOp::Divide
                                | MachineBinaryOp::Remainder
                                | MachineBinaryOp::ShiftRight,
                        )
                    ) && written_words())
                {
                    op.build(left, right)
                } else {
                    // Other 32-bit word operators are rebuilt as bare nodes.
                    op.build_raw(left, right)
                }
            }
            (_, Some((op, value))) if op.is_bitvector32() => {
                op.build_raw(rewrite_term_as(value, from, to, to_format))
            }
            (_, Some((op, value))) => op.build(rewrite_term_as(value, from, to, to_format)),
            _ => unreachable!("every other variant has its own arm"),
        },
    }
}

/// Two written literals that substitution leaves under one machine operator,
/// folded by the constructor lowering uses for the same operation.
pub(super) fn literal_binary(
    format: MachineIntegerType,
    op: MachineBinaryOp,
    left: &OldMachineTerm,
    right: &OldMachineTerm,
) -> Option<OldMachineTerm> {
    let literal = |term: &OldMachineTerm| {
        let (written, bits) = term.written_literal_bits()?;
        Some(KernelTerm::machine_word(written, bits))
    };
    let folded = KernelTerm::literal_machine_binary(format, op, &literal(left)?, &literal(right)?)?;
    KernelTermExport::machine(&folded).ok()
}

fn rewrite_atomic_by_word_equality(
    goal: &Proposition,
    equality: &Proposition,
    replacement: Option<&(MachineIntegerType, KernelTerm)>,
) -> Result<Proposition, AtomicRewriteRefusal> {
    let Proposition::ConditionIs(condition, true) = equality else {
        unreachable!("projected equality");
    };
    let view = crate::kernel::machine_integer::comparison::structural_boolean_comparison_view(
        condition.producer_view(),
    )
    .expect("projected word comparison");
    let mut rewrite = super::term_rewrite::TermRewrite::for_bits_checked(
        view.operands[0].operand_view(),
        replacement.map_or_else(
            || view.operands[1].operand_view(),
            |(_, written)| MachineOperandView::Shared(written),
        ),
    );
    rewrite.preserve_written_bit_replacement(replacement);
    rewrite.enable_registered_load_resolution();
    let result = rewrite.proposition(goal);
    if rewrite.refusal().is_some() {
        return Err(AtomicRewriteRefusal::Refused(
            "`rewrite` cannot substitute the projected word equality within its scope or work budget".into(),
        ));
    }
    if !rewrite.changed {
        return Err(AtomicRewriteRefusal::Absent(
            "`rewrite` equality does not occur in the current goal".into(),
        ));
    }
    Ok(result)
}

fn rewrite_address_goal(
    [left, right]: [SharedAddress; 2],
    polarity: bool,
    rewrite: impl Fn(&Address) -> Address,
) -> Result<Proposition, AtomicRewriteRefusal> {
    let left_point = left.written()?;
    let right_point = right.written()?;
    let left = rewrite(left_point);
    let right = rewrite(right_point);
    // Once both operands are written as ordinary object pointers, the
    // comparison lowers as a numeric pointer comparison. Preserve the
    // address-only meaning of the original null test.
    if (left_point == &Address::null() || right_point == &Address::null())
        && [&left, &right].into_iter().all(|address| {
            address != &Address::null()
                && match &address.base {
                    AddressBase::Load(load) => load
                        .point()
                        .seen_memory()
                        .memory()
                        .known_retained_value(load.cell())
                        .is_some_and(|value| value.program_type().is_object_pointer()),
                    AddressBase::PureFunctionApplication(application) => {
                        // A source-level pointer-returning call is an ordinary
                        // pointer operand. Internal address encodings have
                        // their own comparison forms.
                        !application.name().starts_with('$')
                    }
                    AddressBase::Concrete(_)
                    | AddressBase::ExternalArgument
                    | AddressBase::ExternalObject(_)
                    | AddressBase::Heap(_)
                    | AddressBase::AutomaticLocal { .. }
                    | AddressBase::StaticObject { .. } => true,
                    _ => false,
                }
        })
    {
        return Ok(Proposition::condition_is(
            StoredConditionTerm::numeric_pointer_address_equal(&left, &right),
            polarity,
        ));
    }
    let root = KernelTerm::address_equal([left.into_shared(), right.into_shared()]);
    Ok(Proposition::condition_is(
        StoredConditionTerm::from_root(root).expect("address equality is Boolean"),
        polarity,
    ))
}

fn rewrite_offset_goal(
    [left, right]: [SharedAddressOffset; 2],
    polarity: bool,
    rewrite: impl Fn(&AddressOffset) -> AddressOffset,
) -> Result<Proposition, AtomicRewriteRefusal> {
    let root = KernelTerm::address_offset_equal_raw([
        rewrite(AddressOffset::try_from_ref(&left)?).into_shared(),
        rewrite(AddressOffset::try_from_ref(&right)?).into_shared(),
    ]);
    Ok(Proposition::condition_is(
        StoredConditionTerm::from_root(root).expect("offset equality is Boolean"),
        polarity,
    ))
}

fn boolean_equality_literal_claim(
    view: crate::kernel::BooleanOperandView<'_>,
    value: bool,
) -> Option<Proposition> {
    let [left, right] = view.equality()?;
    match (left.constant(), right.constant()) {
        (Some(literal), None) => Some(right.truth_claim(literal == value)),
        (None, Some(literal)) => Some(left.truth_claim(literal == value)),
        _ => None,
    }
}

fn rewrite_atomic_proposition_by_exact_equality(
    goal: &Proposition,
    equality: &Proposition,
) -> Result<Proposition, AtomicRewriteRefusal> {
    if let Proposition::ConditionIs(condition, true) = equality {
        let view = condition.operand_view();
        if let Some([left, right]) = view.float_identity_operands() {
            let mut rewrite = super::term_rewrite::TermRewrite::for_float_exact(left, right);
            let rewritten = rewrite.proposition(goal);
            if rewrite.refusal().is_some() {
                return Err(AtomicRewriteRefusal::Refused(
                    "floating-point rewrite exceeded its supported scope".into(),
                ));
            }
            return if rewrite.changed {
                Ok(rewritten)
            } else {
                Err(AtomicRewriteRefusal::Absent(
                    "the floating-point equality's left side does not occur".into(),
                ))
            };
        }
        if let Some([left, right]) = view.pointer_addresses() {
            let (left, right) = (left.written()?, right.written()?);
            return if left.base == right.base {
                rewrite_by_offset(goal, &left.offset, &right.offset)
            } else {
                rewrite_by_address(goal, left, right)
            };
        }
        if let Some([left, right]) = view.pointer_offsets() {
            return rewrite_by_offset(
                goal,
                &AddressOffset::try_from_shared(left)?,
                &AddressOffset::try_from_shared(right)?,
            );
        }
        if let Some([left, right]) = view.pointer_values() {
            let (left, right) = (left.export()?, right.export()?);
            let mut rewrite =
                super::term_rewrite::TermRewrite::for_pointer_value_exact(&left, &right);
            let rewritten = rewrite.proposition(goal);
            if rewrite.refusal().is_some() {
                return Err(AtomicRewriteRefusal::Refused(
                    "pointer value rewrite exceeded its supported scope".into(),
                ));
            }
            if rewritten != *goal {
                return Ok(rewritten);
            }
            if left.bounds().is_some()
                && let Proposition::ConditionIs(condition, _) = goal
                && let Some(operands) = condition.operand_view().pointer_values()
                && operands.into_iter().any(|operand| {
                    operand.export().is_ok_and(|occurrence| {
                        shares_address_with_distinct_bounds(&occurrence, &left)
                    })
                })
            {
                return Err(AtomicRewriteRefusal::Absent(
                    "`rewrite` found a different pointer with the same address".into(),
                ));
            }
            let addresses = KernelTerm::address_equal([
                left.address().shared().clone(),
                right.address().shared().clone(),
            ]);
            return rewrite_atomic_proposition_by_exact_equality(
                goal,
                &Proposition::condition_is(
                    StoredConditionTerm::from_root(addresses).expect("address equality is Boolean"),
                    true,
                ),
            );
        }
    }
    // A `Bool` equality (Stage 5, rule L-Eq) replaces its left operand by
    // its right wherever a `Bool` is read. A `Bool` value's equality with a
    // literal, `b == true` or `b == false`, lowers to the claim on `b`, and
    // replaces `b` by that literal.
    let literal;
    let bool_equation = if let Proposition::ConditionIs(condition, truth) = equality {
        let operand = condition.producer_view();
        if *truth && let Some([left, right]) = operand.equality() {
            Some((left, right))
        } else if operand.is_bool_value_form() {
            literal = StoredConditionTerm::constant(*truth);
            Some((operand, literal.producer_view()))
        } else {
            None
        }
    } else {
        None
    };
    if let Some((left, right)) = bool_equation {
        let mut rewrite = super::term_rewrite::TermRewrite::for_condition_operands(left, right);
        let rewritten = rewrite.proposition(goal);
        if rewrite.refusal().is_some() {
            return Err(AtomicRewriteRefusal::Refused(
                "`Bool` rewrite exceeded its supported scope".into(),
            ));
        }
        return if rewritten != *goal {
            Ok(rewritten)
        } else {
            Err(AtomicRewriteRefusal::Absent(
                "the `Bool` equality's left side does not occur".into(),
            ))
        };
    }
    if let Some((IntegerComparisonOperator::Equal, [left, right], true)) =
        &equality.written_integer_comparison()
    {
        let mut rewrite = super::term_rewrite::TermRewrite::for_integer_exact(left, right);
        let rewritten = rewrite.proposition(goal);
        match rewrite.refusal() {
            Some(super::term_rewrite::RewriteRefusal::WorkExhausted) => {
                return Err(
                    "`rewrite` exhausted its work budget while rewriting Integer terms".into(),
                );
            }
            Some(super::term_rewrite::RewriteRefusal::UnsupportedScope) => {
                return Err(match rewrite.exact_binder_mention() {
                    Some(binder) => format!(
                        "`rewrite` cannot substitute an Integer equality that mentions {binder} inside its scope"
                    ),
                    None => "`rewrite` cannot substitute this Integer equality in its current scope"
                        .to_string(),
                }
                .into());
            }
            None => {}
        }
        if !rewrite.changed {
            return Err(AtomicRewriteRefusal::Absent(
                "`rewrite` equality does not occur in the current goal".to_string(),
            ));
        }
        return Ok(rewritten);
    }

    if let Proposition::ConditionIs(condition, _) = goal
        && (condition.operand_view().pointer_addresses().is_some()
            || condition.operand_view().pointer_values().is_some())
        && let Some((
            // A complete 64-bit word can also be the numeric address of a
            // pointer. Rewriting it retains the pointer's provenance.
            MachineIntegerType::Int32
            | MachineIntegerType::UInt32
            | MachineIntegerType::Int64
            | MachineIntegerType::UInt64,
            CompareRelation::Equal,
            [left, right],
            true,
        )) = equality.written_machine_comparison()
    {
        let mut rewrite = super::term_rewrite::TermRewrite::for_bits(left, right);
        let rewritten = rewrite.proposition(goal);
        if rewrite.refusal().is_none() && rewritten != *goal {
            return Ok(rewritten);
        }
    }
    fn rewrite_program_value(
        value: &ProgramValue,
        rewrite_term: &impl Fn(&OldMachineTerm) -> OldMachineTerm,
        rewrite_pointer: &impl Fn(&Address) -> Address,
        rewrite_shared: &impl Fn(&SharedMachineIntegerTerm) -> SharedMachineIntegerTerm,
    ) -> ProgramValue {
        match value {
            ProgramValue::PointerInteger(record) => {
                ProgramValue::PointerInteger(PointerIntegerValue {
                    kind: record.kind.clone(),
                    numeric: Box::new(rewrite_program_value(
                        &record.numeric,
                        rewrite_term,
                        rewrite_pointer,
                        rewrite_shared,
                    )),
                    pointer: Box::new(record.pointer.map_addresses(rewrite_pointer, rewrite_term)),
                })
            }
            ProgramValue::Parameter(term) => ProgramValue::Parameter(Box::new(rewrite_algebraic(
                term,
                rewrite_term,
                rewrite_pointer,
                rewrite_shared,
            ))),
            ProgramValue::Void => ProgramValue::Void,
            ProgramValue::Bool(term) => {
                ProgramValue::from_written_bool(rewrite_term(term.old_form()))
            }
            ProgramValue::Int8(term) => {
                ProgramValue::Int8(rewrite_retained_integer(term, rewrite_shared))
            }
            ProgramValue::Int16(term) => {
                ProgramValue::Int16(rewrite_retained_integer(term, rewrite_shared))
            }
            ProgramValue::Int32(term) => {
                ProgramValue::Int32(rewrite_retained_integer(term, rewrite_shared))
            }
            ProgramValue::UInt8(term) => {
                ProgramValue::UInt8(rewrite_retained_integer(term, rewrite_shared))
            }
            ProgramValue::UInt16(term) => {
                ProgramValue::UInt16(rewrite_retained_integer(term, rewrite_shared))
            }
            ProgramValue::UInt32(term) => {
                ProgramValue::UInt32(rewrite_retained_integer(term, rewrite_shared))
            }
            ProgramValue::Int64(term) => {
                ProgramValue::Int64(rewrite_retained_word64(term, rewrite_shared))
            }
            ProgramValue::UInt64(term) => {
                ProgramValue::UInt64(rewrite_retained_word64(term, rewrite_shared))
            }
            ProgramValue::Int128(term) => {
                ProgramValue::Int128(rewrite_retained_integer(term, rewrite_shared))
            }
            ProgramValue::UInt128(term) => {
                ProgramValue::UInt128(rewrite_retained_integer(term, rewrite_shared))
            }
            ProgramValue::Float32(term) => crate::kernel::float32(rewrite_term(term.old_form())),
            ProgramValue::Float64(term) => crate::kernel::float64(rewrite_term(term.old_form())),
            ProgramValue::Pointer(pointer) => {
                ProgramValue::Pointer(pointer.map_addresses(rewrite_pointer, rewrite_term))
            }
        }
    }

    fn rewrite_algebraic(
        term: &AlgebraicTerm,
        rewrite_term: &impl Fn(&OldMachineTerm) -> OldMachineTerm,
        rewrite_pointer: &impl Fn(&Address) -> Address,
        rewrite_shared: &impl Fn(&SharedMachineIntegerTerm) -> SharedMachineIntegerTerm,
    ) -> AlgebraicTerm {
        let node = match &term.node {
            AlgebraicTermNode::Variable(variable) => AlgebraicTermNode::Variable(*variable),
            AlgebraicTermNode::MemoryLoad {
                point: memory,
                pointer,
            } => AlgebraicTermNode::MemoryLoad {
                point: memory.clone(),
                pointer: Box::new(rewrite_pointer(pointer)),
            },
            AlgebraicTermNode::Constructor { variant, fields } => AlgebraicTermNode::Constructor {
                variant: variant.clone(),
                fields: fields
                    .iter()
                    .map(|field| {
                        rewrite_algebraic_value(
                            field,
                            rewrite_term,
                            rewrite_pointer,
                            rewrite_shared,
                        )
                    })
                    .collect(),
            },
            AlgebraicTermNode::Match { scrutinee, arms } => AlgebraicTermNode::Match {
                scrutinee: Box::new(rewrite_algebraic(
                    scrutinee,
                    rewrite_term,
                    rewrite_pointer,
                    rewrite_shared,
                )),
                arms: arms
                    .iter()
                    .map(|arm| AlgebraicResultMatchArm {
                        binding_names: arm.binding_names.clone(),
                        variant: arm.variant.clone(),
                        bindings: arm
                            .bindings
                            .iter()
                            .map(|binding| {
                                rewrite_algebraic_value(
                                    binding,
                                    rewrite_term,
                                    rewrite_pointer,
                                    rewrite_shared,
                                )
                            })
                            .collect(),
                        body: rewrite_algebraic(
                            &arm.body,
                            rewrite_term,
                            rewrite_pointer,
                            rewrite_shared,
                        ),
                    })
                    .collect(),
            },
            AlgebraicTermNode::PureFunctionApplication { name, arguments } => {
                AlgebraicTermNode::PureFunctionApplication {
                    name: name.clone(),
                    arguments: arguments
                        .iter()
                        .map(|argument| match argument {
                            PureFunctionArgument::SharedMachine(value) => {
                                PureFunctionArgument::SharedMachine(rewrite_shared(value))
                            }
                            PureFunctionArgument::Value(value) => {
                                PureFunctionArgument::Value(rewrite_program_value(
                                    value,
                                    rewrite_term,
                                    rewrite_pointer,
                                    rewrite_shared,
                                ))
                            }
                            PureFunctionArgument::Algebraic(value) => {
                                PureFunctionArgument::algebraic(rewrite_algebraic(
                                    value,
                                    rewrite_term,
                                    rewrite_pointer,
                                    rewrite_shared,
                                ))
                            }
                            PureFunctionArgument::Integer(value) => {
                                PureFunctionArgument::Integer(value.clone())
                            }
                            PureFunctionArgument::ArrayRef {
                                point,
                                pointer,
                                element_type,
                            } => PureFunctionArgument::ArrayRef {
                                point: point.clone(),
                                pointer: rewrite_program_value(
                                    pointer,
                                    rewrite_term,
                                    rewrite_pointer,
                                    rewrite_shared,
                                ),
                                element_type: *element_type,
                            },
                        })
                        .collect(),
                }
            }
            AlgebraicTermNode::If {
                condition,
                then_term,
                else_term,
            } => {
                return AlgebraicTerm::if_then_else_stored(
                    crate::kernel::rewrite_condition_through_bits(condition, rewrite_term),
                    rewrite_algebraic(then_term, rewrite_term, rewrite_pointer, rewrite_shared),
                    rewrite_algebraic(else_term, rewrite_term, rewrite_pointer, rewrite_shared),
                );
            }
        };
        AlgebraicTerm {
            algebraic_type: term.algebraic_type.clone(),
            node,
        }
    }

    fn rewrite_algebraic_value(
        value: &AlgebraicValue,
        rewrite_term: &impl Fn(&OldMachineTerm) -> OldMachineTerm,
        rewrite_pointer: &impl Fn(&Address) -> Address,
        rewrite_shared: &impl Fn(&SharedMachineIntegerTerm) -> SharedMachineIntegerTerm,
    ) -> AlgebraicValue {
        match value {
            AlgebraicValue::Program(value) => AlgebraicValue::Program(rewrite_program_value(
                value,
                rewrite_term,
                rewrite_pointer,
                rewrite_shared,
            )),
            AlgebraicValue::Integer(value) => AlgebraicValue::Integer(value.clone()),
            AlgebraicValue::Algebraic(value) => AlgebraicValue::Algebraic(rewrite_algebraic(
                value,
                rewrite_term,
                rewrite_pointer,
                rewrite_shared,
            )),
        }
    }

    if let Proposition::Equal(Term::Algebraic(left), Term::Algebraic(right)) = equality {
        let mut rewrite = super::term_rewrite::TermRewrite::new(left.old_form(), right.old_form());
        let rewritten = match goal {
            Proposition::Equal(a, b) => Proposition::Equal(rewrite.term(a), rewrite.term(b)),
            Proposition::ConditionIs(c, expected) => {
                let condition = if c.producer_view().is_integer_comparison() {
                    rewrite
                        .rewrite_stored_integer_comparison(c)
                        .unwrap_or_else(|| c.clone())
                } else {
                    rewrite
                        .rewrite_boolean_field(c)
                        .unwrap_or_else(|| rewrite.rewrite_written_field(c))
                };
                Proposition::condition_is(condition, *expected)
            }
            _ => {
                return Err(AtomicRewriteRefusal::Absent(
                    "`rewrite` algebraic equality does not occur in this goal".to_string(),
                ));
            }
        };
        if rewrite.refusal().is_some() {
            // A refused scope or exhausted work leaves placeholders in the
            // walker's result; it is not a rewritten goal.
            return Err(
                "`rewrite` cannot substitute this equality through a binder in the current goal"
                    .into(),
            );
        }
        if !rewrite.changed {
            return Err(AtomicRewriteRefusal::Absent(
                "`rewrite` equality does not occur in the current goal".to_string(),
            ));
        }
        return Ok(rewritten);
    }

    fn rewrite_by_offset(
        goal: &Proposition,
        left: &AddressOffset,
        right: &AddressOffset,
    ) -> Result<Proposition, AtomicRewriteRefusal> {
        fn rewrite_offset(
            offset: &AddressOffset,
            left: &AddressOffset,
            right: &AddressOffset,
        ) -> AddressOffset {
            if offset == left
                // Load variables and load terms of one atom are
                // the same occurrence.
                || crate::kernel::offsets_have_same_canonical_form(offset, left)
            {
                return right.clone();
            }
            match offset.view() {
                OffsetView::Add(first, second) => AddressOffset::add(
                    rewrite_offset(first, left, right),
                    rewrite_offset(second, left, right),
                ),
                // A scaled index may be a load variable whose own address
                // names the rewritten offset (`p->q->cells[i]` under
                // `p->q == r`): rewrite through it, as through the outer
                // load. Each level is the registered address of one load.
                OffsetView::Int32Scaled {
                    index: value,
                    byte_width,
                } => {
                    let rewritten = rewrite_shared_pointer_reads(
                        &value,
                        &|pointer| {
                            pointer.with_offset(rewrite_offset(&pointer.offset, left, right))
                        },
                        |leaf| rewrite_term_offset(leaf, left, right),
                    )
                    .unwrap_or_else(|| value.clone());
                    if crate::kernel::memory_history::pointer_index_syntax_equal(&value, &rewritten)
                    {
                        offset.clone()
                    } else {
                        crate::kernel::memory_history::rebuild_scaled_pointer_index(
                            rewritten, byte_width, None,
                        )
                    }
                }
                OffsetView::Int64Scaled {
                    index: value,
                    byte_width,
                    unsigned,
                } => {
                    let rewritten = rewrite_shared_pointer_reads(
                        &value,
                        &|pointer| {
                            pointer.with_offset(rewrite_offset(&pointer.offset, left, right))
                        },
                        |leaf| rewrite_term_offset(leaf, left, right),
                    )
                    .unwrap_or_else(|| value.clone());
                    if crate::kernel::memory_history::pointer_index_syntax_equal(&value, &rewritten)
                    {
                        offset.clone()
                    } else {
                        crate::kernel::memory_history::rebuild_scaled_pointer_index(
                            rewritten,
                            byte_width,
                            Some(unsigned),
                        )
                    }
                }
                OffsetView::Constant(_) | OffsetView::Variable(_) => offset.clone(),
            }
        }
        fn rewrite_term_offset(
            term: &OldMachineTerm,
            left: &AddressOffset,
            right: &AddressOffset,
        ) -> OldMachineTerm {
            let rewrite_pointer = |pointer: &Address| {
                pointer.with_offset(rewrite_offset(&pointer.offset, left, right))
            };
            match term {
                OldMachineTerm::SharedLeaf(_) => term.clone(),
                OldMachineTerm::PureFunctionApplication { name, arguments } => {
                    OldMachineTerm::rebuild_pure_application(
                        name.clone(),
                        arguments
                            .iter()
                            .map(|argument| rewrite_term_offset(argument, left, right))
                            .collect(),
                    )
                }
                OldMachineTerm::MemoryLoad(_, pointer, _) => {
                    rewrite_read_address(term, rewrite_pointer(pointer))
                }
                OldMachineTerm::IntegerAddress(pointer, class) => {
                    crate::kernel::KernelTerm::written_object_pointer_word(
                        MachineIntegerType::UInt64,
                        &rewrite_pointer(pointer),
                        class.class(),
                    )
                }
                OldMachineTerm::RetainedVariable(_) => {
                    rewrite_through_load_variable(term, &rewrite_pointer)
                        .unwrap_or_else(|| term.clone())
                }
                OldMachineTerm::If { .. }
                | OldMachineTerm::BoolCast { .. }
                | OldMachineTerm::RangeFold { .. }
                | OldMachineTerm::ClickFunctionApplication { .. }
                | OldMachineTerm::PureApplicationCount(_)
                | OldMachineTerm::AlgebraicMatch { .. }
                | OldMachineTerm::IntegerToMachine { .. }
                | OldMachineTerm::RetainedLiteral(_) => term.clone(),
                term => match (term.as_binary(), term.as_unary()) {
                    // The 32-bit word operators are rebuilt as bare nodes, the rest
                    // through their smart constructors.
                    (Some((op, lhs, rhs)), _) if op.is_bitvector32() => op.build_raw(
                        rewrite_term_offset(lhs, left, right),
                        rewrite_term_offset(rhs, left, right),
                    ),
                    (Some((op, lhs, rhs)), _) => op.build(
                        rewrite_term_offset(lhs, left, right),
                        rewrite_term_offset(rhs, left, right),
                    ),
                    (_, Some((op, operand))) if op.is_bitvector32() => {
                        op.build_raw(rewrite_term_offset(operand, left, right))
                    }
                    (_, Some((op, operand))) => op.build(rewrite_term_offset(operand, left, right)),
                    _ => unreachable!("every other variant has its own arm"),
                },
            }
        }
        fn rewrite_resource_offset(
            resource: &Resource,
            left: &AddressOffset,
            right: &AddressOffset,
        ) -> Resource {
            match resource {
                Resource::Star(pair) => Resource::star(
                    rewrite_resource_offset(&pair.0, left, right),
                    rewrite_resource_offset(&pair.1, left, right),
                ),
                Resource::Footprint(_) | Resource::Parameter(_) | Resource::Emp => resource.clone(),
                Resource::Memory(range) => Resource::Memory(
                    range.with_bounds(
                        range
                            .base()
                            .with_offset(rewrite_offset(&range.base().offset, left, right)),
                        rewrite_term_offset(range.bound_terms().0, left, right),
                        rewrite_term_offset(range.bound_terms().1, left, right),
                    ),
                ),
                Resource::Composite { .. }
                | Resource::Token { .. }
                | Resource::PopulationAuthority(_)
                | Resource::Instance(_)
                | Resource::ConditionalMutexGuard(_)
                | Resource::MutexGuard(_)
                | Resource::MutexLive(_)
                | Resource::MutexUse(_)
                | Resource::Publication(_)
                | Resource::Iterated(_) => resource.clone(),
            }
        }
        let rewritten = match goal {
            Proposition::MemoryLoadable {
                memory,
                base,
                bytes,
                wide,
                point,
            } => Proposition::MemoryLoadable {
                point: point.clone(),
                // Same-block pointer equalities use offsets rather than the
                // AddressEqual carrier. Substitute the selected address while
                // retaining the exact state and readable byte span.
                memory: memory.clone(),
                base: base.with_offset(rewrite_offset(&base.offset, left, right)),
                bytes: bytes.clone(),
                wide: *wide,
            },
            Proposition::ConditionIs(condition, expected)
                if let Some(offsets) = condition.operand_view().pointer_offsets() =>
            {
                rewrite_offset_goal(offsets, *expected, |offset| {
                    rewrite_offset(offset, left, right)
                })?
            }
            Proposition::ConditionIs(condition, expected)
                if let Some(addresses) = condition.operand_view().pointer_addresses() =>
            {
                rewrite_address_goal(addresses, *expected, |address| {
                    address.with_offset(rewrite_offset(&address.offset, left, right))
                })?
            }
            Proposition::ConditionIs(condition, expected)
                if let Some((format, relation, operands)) =
                    condition.producer_view().comparison()
                    && (format == MachineIntegerType::Int32
                        || (relation == CompareRelation::Equal
                            && matches!(
                                format,
                                MachineIntegerType::UInt32 | MachineIntegerType::Int64
                            ))) =>
            {
                let rewritten = operands.map(|operand| {
                    rewrite_term_offset(&operand.written_predicate_operand(), left, right)
                });
                Proposition::condition_is(
                    StoredConditionTerm::from_written_machine_comparison(
                        format,
                        relation,
                        rewritten.each_ref(),
                    ),
                    *expected,
                )
            }
            Proposition::ResourceSeparate {
                left: goal_left,
                right: goal_right,
            } => Proposition::ResourceSeparate {
                left: Box::new(rewrite_resource_offset(goal_left, left, right)),
                right: Box::new(rewrite_resource_offset(goal_right, left, right)),
            },
            Proposition::ResourceViewable {
                memory,
                point,
                resource,
            } => crate::kernel::resource_viewable(
                memory,
                point.clone(),
                rewrite_resource_offset(resource, left, right),
            ),
            Proposition::ResourceContains { parent, child } => Proposition::ResourceContains {
                parent: Box::new(rewrite_resource_offset(parent, left, right)),
                child: Box::new(rewrite_resource_offset(child, left, right)),
            },
            Proposition::Equal(Term::Algebraic(goal_left), Term::Algebraic(goal_right)) => {
                let rewrite_term = |term: &OldMachineTerm| rewrite_term_offset(term, left, right);
                let rewrite_pointer = |pointer: &Address| {
                    pointer.with_offset(rewrite_offset(&pointer.offset, left, right))
                };
                let rewrite_shared = |value: &SharedMachineIntegerTerm| {
                    rewrite_shared_pointer_reads(value, &rewrite_pointer, rewrite_term)
                        .unwrap_or_else(|| value.clone())
                };
                Proposition::Equal(
                    Term::Algebraic(
                        rewrite_algebraic(
                            goal_left.old_form(),
                            &rewrite_term,
                            &rewrite_pointer,
                            &rewrite_shared,
                        )
                        .into(),
                    ),
                    Term::Algebraic(
                        rewrite_algebraic(
                            goal_right.old_form(),
                            &rewrite_term,
                            &rewrite_pointer,
                            &rewrite_shared,
                        )
                        .into(),
                    ),
                )
            }
            _ => {
                return pointer_offset_congruence_rewrite(goal, left, right).ok_or_else(|| {
                    AtomicRewriteRefusal::Absent(
                        "`rewrite` pointer-offset equality does not occur in this goal".to_string(),
                    )
                });
            }
        };
        if &rewritten == goal {
            return pointer_offset_congruence_rewrite(goal, left, right).ok_or_else(|| {
                AtomicRewriteRefusal::Absent(
                    "`rewrite` equality does not occur in the current goal".to_string(),
                )
            });
        }
        Ok(rewritten)
    }
    fn rewrite_by_address(
        goal: &Proposition,
        left: &Address,
        right: &Address,
    ) -> Result<Proposition, AtomicRewriteRefusal> {
        // A field or array access keeps its base pointer's block and adds a
        // displacement. An equality of the bases therefore also rewrites the
        // address of that access, with the same displacement on the right.
        // Match one structural suffix; do not search the ambient pointer
        // equalities or change the memory state of a load.
        fn offset_after_base(
            address: &AddressOffset,
            base: &AddressOffset,
        ) -> Option<AddressOffset> {
            if matches!(base.view(), OffsetView::Constant(0)) {
                return Some(address.clone());
            }
            // Keep parent links rather than cloning a growing suffix at each
            // Add node. A deeply nested address costs one walk plus one
            // construction of the matched displacement.
            struct OffsetNode<'a> {
                offset: &'a AddressOffset,
                parent: Option<usize>,
                sibling: Option<&'a AddressOffset>,
            }
            let mut nodes = vec![OffsetNode {
                offset: address,
                parent: None,
                sibling: None,
            }];
            let mut pending = vec![0];
            while let Some(index) = pending.pop() {
                let offset = nodes[index].offset;
                let difference = if offset == base {
                    Some(AddressOffset::constant(0))
                } else if let (OffsetView::Constant(address), OffsetView::Constant(base)) =
                    (offset.view(), base.view())
                {
                    address.checked_sub(base).map(AddressOffset::constant)
                } else {
                    None
                };
                if let Some(mut difference) = difference {
                    let mut cursor = index;
                    while let Some(parent) = nodes[cursor].parent {
                        difference =
                            add_pointer_offsets(difference, nodes[cursor].sibling?.clone())?;
                        cursor = parent;
                    }
                    return Some(difference);
                }
                if let OffsetView::Add(left, right) = offset.view() {
                    let left_index = nodes.len();
                    nodes.push(OffsetNode {
                        offset: left,
                        parent: Some(index),
                        sibling: Some(right),
                    });
                    let right_index = nodes.len();
                    nodes.push(OffsetNode {
                        offset: right,
                        parent: Some(index),
                        sibling: Some(left),
                    });
                    pending.push(right_index);
                    pending.push(left_index);
                }
            }
            None
        }
        fn add_pointer_offsets(left: AddressOffset, right: AddressOffset) -> Option<AddressOffset> {
            fn constant(offset: &AddressOffset) -> Option<i64> {
                match offset.view() {
                    OffsetView::Constant(value) => Some(value),
                    _ => None,
                }
            }
            match (constant(&left), constant(&right)) {
                (Some(0), _) => return Some(right),
                (_, Some(0)) => return Some(left),
                (Some(left), Some(right)) => {
                    return left.checked_add(right).map(AddressOffset::constant);
                }
                (None, Some(right)) => {
                    let trailing = match left.view() {
                        OffsetView::Add(_, trailing) => constant(trailing),
                        _ => None,
                    };
                    if let Some(trailing) = trailing {
                        let combined = trailing.checked_add(right)?;
                        let Ok((base, _)) = left.into_add() else {
                            unreachable!("a sum was matched above")
                        };
                        return Some(if combined == 0 {
                            base
                        } else {
                            AddressOffset::raw_add(base, AddressOffset::constant(combined))
                        });
                    }
                }
                _ => {}
            }
            Some(AddressOffset::raw_add(left, right))
        }
        let rewrite_pointer_directly = |pointer: &Address| {
            if pointer == left {
                return right.clone();
            }
            if pointer.base != left.base {
                return pointer.clone();
            }
            let Some(displacement) = offset_after_base(&pointer.offset, &left.offset) else {
                return pointer.clone();
            };
            let Some(offset) = add_pointer_offsets(right.offset.clone(), displacement) else {
                return pointer.clone();
            };
            right.with_offset(offset)
        };
        let read_rewrites = PointerReadRewrites::default();
        let rewrite_pointer_with_read_origin = |pointer: &Address| {
            if pointer == left {
                return (right.clone(), false);
            }
            let rewritten = rewrite_pointer_directly(pointer);
            if &rewritten != pointer {
                return (rewritten, false);
            }
            rewrite_through_loaded_address_base(pointer, &rewrite_pointer_directly, &read_rewrites)
                .map_or((rewritten, false), |read| (read, true))
        };
        let rewrite_pointer = |pointer: &Address| rewrite_pointer_with_read_origin(pointer).0;
        // A pointer equality also rewrites the subject of a load: replacing
        // the loaded pointer with its proven-equal form is exact term
        // congruence, with work bounded by the goal's size.
        fn rewrite_load_pointers(
            term: &OldMachineTerm,
            rewrite_pointer: &impl Fn(&Address) -> Address,
        ) -> OldMachineTerm {
            let binary = |left_term: &OldMachineTerm, right_term: &OldMachineTerm| {
                (
                    rewrite_load_pointers(left_term, rewrite_pointer),
                    rewrite_load_pointers(right_term, rewrite_pointer),
                )
            };
            match term {
                OldMachineTerm::MemoryLoad(_, pointer, _) => {
                    rewrite_read_address(term, rewrite_pointer(pointer))
                }
                OldMachineTerm::RetainedVariable(_) => {
                    rewrite_through_load_variable(term, rewrite_pointer)
                        .unwrap_or_else(|| term.clone())
                }
                binary_term!(Bits32 @ format32, Add, left_term, right_term) => {
                    let (left, right) = binary(left_term, right_term);
                    binary_node!(@ *format32, Add, left, right)
                }
                binary_term!(Bits32 @ format32, Subtract, left_term, right_term) => {
                    let (left, right) = binary(left_term, right_term);
                    binary_node!(@ *format32, Subtract, left, right)
                }
                binary_term!(Bits32 @ format32, Multiply, left_term, right_term) => {
                    let (left, right) = binary(left_term, right_term);
                    binary_node!(@ *format32, Multiply, left, right)
                }
                binary_term!(Int32, Divide, left_term, right_term) => {
                    let (left, right) = binary(left_term, right_term);
                    binary_node!(Int32, Divide, left, right)
                }
                binary_term!(Int32, Remainder, left_term, right_term) => {
                    let (left, right) = binary(left_term, right_term);
                    binary_node!(Int32, Remainder, left, right)
                }
                _ => term.clone(),
            }
        }
        let rewritten = match goal {
            Proposition::MemoryLoadable {
                memory,
                base,
                bytes,
                wide,
                point,
            } => {
                Proposition::MemoryLoadable {
                    point: point.clone(),
                    // Clone only shared state roots. Equality changes the
                    // selected address, never the memory or view span.
                    memory: memory.clone(),
                    base: rewrite_pointer(base),
                    bytes: bytes.clone(),
                    wide: *wide,
                }
            }
            Proposition::ConditionIs(condition, expected)
                if let Some(addresses) = condition.operand_view().pointer_addresses() =>
            {
                rewrite_address_goal(addresses, *expected, rewrite_pointer)?
            }
            Proposition::ConditionIs(condition, expected)
                if let Some([left, right]) = condition.operand_view().pointer_values() =>
            {
                let (left, right) = (left.export()?, right.export()?);
                let map = |pointer: &Pointer| {
                    // An address equality can substitute inside a read's cell.
                    // The complete value of that read carries the same origin
                    // in its address, provenance, and opaque bounds owner.
                    let own_read_domain = pointer.address() == pointer.provenance()
                        && pointer.complete_word_read_origin().is_some();
                    let mut moved_domain = None;
                    let mapped = pointer.map_addresses(
                        |address| {
                            let (replacement, moved_read) =
                                rewrite_pointer_with_read_origin(address);
                            if own_read_domain && moved_read && address == pointer.address() {
                                moved_domain = Some(replacement.clone());
                            }
                            replacement
                        },
                        |term| rewrite_load_pointers(term, &rewrite_pointer),
                    );
                    match moved_domain {
                        Some(domain) => mapped
                            .with_provenance(domain.clone())
                            .with_bounds_owner(Some(domain)),
                        None => mapped,
                    }
                };
                let (new_left, new_right) = (map(&left), map(&right));
                if left != new_left || right != new_right {
                    // Keep the logical comparison of thin pointers after a
                    // rewrite makes them identical or introduces null.
                    if !new_left.is_wide()
                        && !new_right.is_wide()
                        && (new_left == new_right || new_left.is_null() || new_right.is_null())
                    {
                        return Ok(Proposition::condition_is(
                            StoredConditionTerm::logical_pointer_equal(&new_left, &new_right),
                            *expected,
                        ));
                    }
                    let root = KernelTerm::pointer_equal_raw([
                        new_left.into_shared(),
                        new_right.into_shared(),
                    ]);
                    return Ok(Proposition::condition_is(
                        StoredConditionTerm::from_root(root).expect("pointer equality is Boolean"),
                        *expected,
                    ));
                }
                goal.clone()
            }
            Proposition::ConditionIs(condition, expected)
                if let Some((format, relation, operands)) =
                    condition.producer_view().comparison()
                    && (format == MachineIntegerType::Int32
                        || (format == MachineIntegerType::UInt32
                            && relation == CompareRelation::Equal)
                        || format.format().bits() < 32) =>
            {
                let rewritten = operands.map(|operand| {
                    rewrite_load_pointers(&operand.written_predicate_operand(), &rewrite_pointer)
                });
                Proposition::condition_is(
                    StoredConditionTerm::from_written_machine_comparison(
                        format,
                        relation,
                        rewritten.each_ref(),
                    ),
                    *expected,
                )
            }
            Proposition::ConditionIs(condition, _)
                if condition.producer_view().comparison().is_some()
                    || condition.operand_view().float_predicate().is_some()
                    || condition.operand_view().algebraic_equality().is_some()
                    || condition
                        .is_pointer_equality()
                        .then_some(condition)
                        .is_some() =>
            {
                return pointer_congruence_rewrite(goal, left, right).ok_or_else(|| {
                    AtomicRewriteRefusal::Absent(
                        "`rewrite` pointer equality does not occur in this goal".to_string(),
                    )
                });
            }
            Proposition::Equal(Term::Algebraic(goal_left), Term::Algebraic(goal_right)) => {
                let rewrite_term =
                    |term: &OldMachineTerm| rewrite_load_pointers(term, &rewrite_pointer);
                let rewrite_shared = |value: &SharedMachineIntegerTerm| {
                    rewrite_shared_pointer_reads(value, &rewrite_pointer, rewrite_term)
                        .unwrap_or_else(|| value.clone())
                };
                Proposition::Equal(
                    Term::Algebraic(
                        rewrite_algebraic(
                            goal_left.old_form(),
                            &rewrite_term,
                            &rewrite_pointer,
                            &rewrite_shared,
                        )
                        .into(),
                    ),
                    Term::Algebraic(
                        rewrite_algebraic(
                            goal_right.old_form(),
                            &rewrite_term,
                            &rewrite_pointer,
                            &rewrite_shared,
                        )
                        .into(),
                    ),
                )
            }
            // A closed truth value, such as a disjunct whose comparison
            // folded when its operands became constants, names no term: the
            // equality is absent from it, and a compound goal may still
            // rewrite in another part.
            Proposition::ConditionIs(condition, _)
                if condition.producer_view().constant().is_some() =>
            {
                goal.clone()
            }
            _ => {
                return pointer_congruence_rewrite(goal, left, right)
                    .ok_or_else(|| "`rewrite` pointer equality expects a condition goal".into());
            }
        };
        if &rewritten == goal {
            return pointer_congruence_rewrite(goal, left, right).ok_or_else(|| {
                AtomicRewriteRefusal::Absent(
                    "`rewrite` equality does not occur in the current goal".to_string(),
                )
            });
        }
        Ok(rewritten)
    }
    let comparison = match equality {
        Proposition::ConditionIs(condition, true) => condition.producer_view().comparison(),
        _ => None,
    };
    let Some((format, CompareRelation::Equal, operands)) = comparison.filter(|(format, _, _)| {
        matches!(
            format,
            MachineIntegerType::Int32 | MachineIntegerType::UInt32 | MachineIntegerType::Int64
        ) || format.format().bits() < 32
    }) else {
        return Err("`rewrite` expects a mathematical Integer, native 32-bit/64-bit, floating-point, pointer, or algebraic equality".into());
    };
    let written =
        std::cell::LazyCell::new(|| operands.map(MachineOperandView::written_predicate_operand));
    let written_pair = || written.each_ref().map(|operand| operand.as_ref());
    fn rewrite_offset_term(
        offset: &AddressOffset,
        [from, to]: [MachineOperandView<'_>; 2],
    ) -> AddressOffset {
        match offset.view() {
            OffsetView::Add(left, right) => AddressOffset::add(
                rewrite_offset_term(left, [from, to]),
                rewrite_offset_term(right, [from, to]),
            ),
            OffsetView::Int32Scaled {
                index: value,
                byte_width,
            } => crate::kernel::memory_history::rebuild_scaled_pointer_index(
                rewrite_pointer_index(&value, from, to),
                byte_width,
                None,
            ),
            OffsetView::Int64Scaled {
                index: value,
                byte_width,
                unsigned,
            } => crate::kernel::memory_history::rebuild_scaled_pointer_index(
                rewrite_pointer_index(&value, from, to),
                byte_width,
                Some(unsigned),
            ),
            OffsetView::Constant(_) | OffsetView::Variable(_) => offset.clone(),
        }
    }

    // A mathematical observation of a machine value is still congruent under
    // a checked equality for that machine value.  Keep this bridge narrow:
    // root machine observations, scalar application arguments, and
    // Int32 range-fold endpoints retain their direct substitutions. Arithmetic
    // uses the shared checked, scope-aware walker; a refusal keeps the original
    // term, never a partial result. Re-interning through `from_machine` folds a
    // rewritten constant to the ordinary mathematical constant while
    // retaining the carrier when it remains symbolic.
    /// One `rewrite`'s walk over the Integer operands of a goal comparison.
    /// A goal is a DAG: each distinct node is rewritten once, keyed by its
    /// identity, and charged one unit of work, so the walk is linear in the
    /// selected goal's distinct nodes. An exhausted budget is reported to the
    /// caller, never taken as an unchanged term.
    struct IntegerObservationRewrite<'a> {
        operands: [MachineOperandView<'a>; 2],
        rewritten: std::collections::HashMap<u64, SharedIntegerTerm>,
        exhausted: bool,
    }

    /// The arithmetic `term` with each operand rewritten, or `None` when
    /// `term` is no arithmetic node. The choice is the node's shape alone.
    fn rewrite_integer_operands(
        term: &SharedIntegerTerm,
        walk: &mut IntegerObservationRewrite<'_>,
    ) -> Option<SharedIntegerTerm> {
        let mut operand = |operand: &SharedIntegerTerm| rewrite_integer_observation(operand, walk);
        let rewritten = match term.as_ref() {
            IntegerTerm::Negate(value) => IntegerTerm::Negate(operand(value)),
            IntegerTerm::Add(left, right) => IntegerTerm::Add(operand(left), operand(right)),
            IntegerTerm::Subtract(left, right) => {
                IntegerTerm::Subtract(operand(left), operand(right))
            }
            IntegerTerm::Multiply(left, right) => {
                IntegerTerm::Multiply(operand(left), operand(right))
            }
            IntegerTerm::TruncatingQuotient(left, right) => {
                IntegerTerm::TruncatingQuotient(operand(left), operand(right))
            }
            IntegerTerm::TruncatingRemainder(left, right) => {
                IntegerTerm::TruncatingRemainder(operand(left), operand(right))
            }
            _ => return None,
        };
        Some(if rewritten == *term.as_ref() {
            term.clone()
        } else {
            rewritten.into()
        })
    }

    fn rewrite_integer_observation(
        term: &SharedIntegerTerm,
        walk: &mut IntegerObservationRewrite<'_>,
    ) -> SharedIntegerTerm {
        if walk.exhausted {
            return term.clone();
        }
        if let Some(rewritten) = walk.rewritten.get(&term.id()) {
            return rewritten.clone();
        }
        if crate::instrumentation::deadline_exceeded_with_work(1) {
            walk.exhausted = true;
            return term.clone();
        }
        let rewritten = rewrite_integer_observation_node(term, walk);
        if !walk.exhausted {
            walk.rewritten.insert(term.id(), rewritten.clone());
        }
        rewritten
    }

    fn rewrite_integer_observation_node(
        term: &SharedIntegerTerm,
        walk: &mut IntegerObservationRewrite<'_>,
    ) -> SharedIntegerTerm {
        let [from, to] = walk.operands;
        let rewrite_leaf = written_leaf_rewrite(from, to);
        match term.as_ref() {
            IntegerTerm::Machine(machine) => {
                if let Some(root) = machine.shared_operand()
                    && let Some(value) = shared::rewrite(root, from, to, &rewrite_leaf)
                {
                    if value == *root {
                        return term.clone();
                    }
                    let observed = SharedMachineIntegerTerm::observe_shared(machine.ty(), value)
                        .expect("retained rewritten observation");
                    return observed
                        .operand_view()
                        .observe(machine.ty())
                        .unwrap_or_else(|| IntegerTerm::Machine(observed.clone()))
                        .into();
                }
                if crate::instrumentation::deadline_exceeded() {
                    return term.clone();
                }
                // An opaque replacement can leave the shared producer fragment.
                // Keep that explicit compatibility output boundary.
                let value = rewrite_leaf(machine.value());
                if value == *machine.value() {
                    return term.clone();
                }
                IntegerTerm::from_machine(machine.ty(), value.clone())
                    .unwrap_or_else(|| {
                        IntegerTerm::Machine(SharedMachineIntegerTerm::intern(machine.ty(), value))
                    })
                    .into()
            }
            IntegerTerm::PureFunctionApplication(application) => {
                // Rewrite scalar arguments, preserving captured array memory
                // and its element type. No state contents are traversed.
                let arguments = application
                    .arguments()
                    .iter()
                    .map(|argument| {
                        let value = match argument {
                            PureFunctionArgument::SharedMachine(value) => {
                                return PureFunctionArgument::SharedMachine(rewrite_pointer_index(
                                    value, from, to,
                                ));
                            }
                            PureFunctionArgument::Value(ProgramValue::Int32(value)) => {
                                ProgramValue::Int32(rewrite_retained_integer(value, |word| {
                                    rewrite_pointer_index(word, from, to)
                                }))
                            }
                            PureFunctionArgument::Value(ProgramValue::UInt32(value)) => {
                                ProgramValue::UInt32(rewrite_retained_integer(value, |word| {
                                    rewrite_pointer_index(word, from, to)
                                }))
                            }
                            PureFunctionArgument::Value(ProgramValue::Int64(value)) => {
                                ProgramValue::Int64(rewrite_retained_word64(value, |word| {
                                    rewrite_pointer_index(word, from, to)
                                }))
                            }
                            PureFunctionArgument::Value(ProgramValue::UInt64(value)) => {
                                ProgramValue::UInt64(rewrite_retained_word64(value, |word| {
                                    rewrite_pointer_index(word, from, to)
                                }))
                            }
                            _ => return argument.clone(),
                        };
                        PureFunctionArgument::Value(value)
                    })
                    .collect();
                IntegerTerm::PureFunctionApplication(SharedPureApplication::intern(
                    application.name().to_string(),
                    arguments,
                ))
                .into()
            }
            IntegerTerm::RangeFold {
                index:
                    index @ (IntegerRangeFoldIndex::Int32 { start, end }
                    | IntegerRangeFoldIndex::UInt64 { start, end }),
                initial,
                accumulator,
                item,
                body,
            } => {
                let endpoint = |endpoint: &SharedIntegerRangeEndpoint| {
                    if let Some(root) = endpoint.machine_operand().shared_operand()
                        && let Some(value) = shared::rewrite(root, from, to, &rewrite_leaf)
                    {
                        return endpoint
                            .with_shared_operand(value)
                            .expect("retained endpoint rewrite");
                    }
                    if crate::instrumentation::deadline_exceeded() {
                        return endpoint.clone();
                    }
                    SharedIntegerRangeEndpoint::intern(rewrite_leaf(endpoint.value()))
                };
                let rewritten_start = endpoint(start);
                let rewritten_end = endpoint(end);
                if rewritten_start == *start && rewritten_end == *end {
                    return term.clone();
                }
                IntegerTerm::RangeFold {
                    index: match index {
                        IntegerRangeFoldIndex::Int32 { .. } => IntegerRangeFoldIndex::Int32 {
                            start: rewritten_start,
                            end: rewritten_end,
                        },
                        IntegerRangeFoldIndex::UInt64 { .. } => IntegerRangeFoldIndex::UInt64 {
                            start: rewritten_start,
                            end: rewritten_end,
                        },
                        _ => unreachable!(),
                    },
                    initial: initial.clone(),
                    accumulator: *accumulator,
                    item: *item,
                    body: body.clone(),
                }
                .into()
            }
            _ => {
                // An Integer claim over observations, such as
                // `to_integer(a) + 65536 * to_integer(s)`, holds each observed
                // word below its arithmetic. Arithmetic is visited operand by
                // operand, so each observation is rewritten as a root by the
                // arm above: a native word equality filed by its declared type
                // names the same carrier there, read loads included. Other
                // nodes are substituted below.
                if let Some(rewritten) = rewrite_integer_operands(term, walk) {
                    return rewritten;
                }
                let mut rewrite = super::term_rewrite::TermRewrite::for_bits_checked(from, to);
                let rewritten = rewrite.integer(term.as_ref());
                match rewrite.refusal() {
                    Some(super::term_rewrite::RewriteRefusal::WorkExhausted) => {
                        walk.exhausted = true;
                        term.clone()
                    }
                    Some(_) => term.clone(),
                    None => rewritten.into(),
                }
            }
        }
    }

    let full_width_equality = format == MachineIntegerType::Int64;
    let rewrite_range_bound = |range: &MemoryRange, bound: &OldMachineTerm| {
        // A narrow equality cannot replace the complete value of a native
        // bound, even when both are represented by the same term variant.
        if range.has_wide_bounds() && !full_width_equality {
            bound.clone()
        } else {
            let [left, right] = written_pair();
            rewrite_term(bound, left, right)
        }
    };
    let rewrite_resource_leaf = |resource: &Resource| match resource {
        Resource::Footprint(_) | Resource::Parameter(_) | Resource::Emp | Resource::Star(_) => {
            resource.clone()
        }
        Resource::Memory(range) => Resource::Memory(
            range.with_bounds(
                range
                    .base()
                    .with_offset(rewrite_offset_term(&range.base().offset, operands)),
                rewrite_range_bound(range, range.bound_terms().0),
                rewrite_range_bound(range, range.bound_terms().1),
            ),
        ),
        Resource::Composite { .. }
        | Resource::Token { .. }
        | Resource::PopulationAuthority(_)
        | Resource::Instance(_)
        | Resource::ConditionalMutexGuard(_)
        | Resource::MutexGuard(_)
        | Resource::MutexLive(_)
        | Resource::MutexUse(_)
        | Resource::Publication(_)
        | Resource::Iterated(_) => resource.clone(),
    };
    fn map_resource(resource: &Resource, leaf: &impl Fn(&Resource) -> Resource) -> Resource {
        match resource {
            Resource::Star(pair) => {
                Resource::star(map_resource(&pair.0, leaf), map_resource(&pair.1, leaf))
            }
            other => leaf(other),
        }
    }
    let rewrite_resource_term =
        |resource: &Resource| map_resource(resource, &rewrite_resource_leaf);
    let rewritten = match goal {
        Proposition::Equal(Term::Sequence(_), Term::Sequence(_))
        | Proposition::SequenceMembership { .. } => {
            let mut rewrite = super::term_rewrite::TermRewrite::for_bits(operands[0], operands[1]);
            let result = rewrite.proposition(goal);
            if rewrite.refusal().is_some() {
                return Err(AtomicRewriteRefusal::Refused(
                    "`rewrite` cannot substitute this equality in the sequence".into(),
                ));
            }
            result
        }
        Proposition::ConditionIs(condition, expected)
            if let Some(offsets) = condition.operand_view().pointer_offsets() =>
        {
            rewrite_offset_goal(offsets, *expected, |offset| {
                rewrite_offset_term(offset, operands)
            })?
        }
        Proposition::ConditionIs(condition, expected)
            if let Some(addresses) = condition.operand_view().pointer_addresses() =>
        {
            rewrite_address_goal(addresses, *expected, |address| {
                address.with_offset(rewrite_offset_term(&address.offset, operands))
            })?
        }
        Proposition::ConditionIs(condition, _)
            if condition.producer_view().constant().is_some() =>
        {
            goal.clone()
        }
        Proposition::ConditionIs(_, expected)
            if let Some((operator, integer_operands, _)) = goal.written_integer_comparison() =>
        {
            let mut walk = IntegerObservationRewrite {
                operands,
                rewritten: std::collections::HashMap::new(),
                exhausted: false,
            };
            let [a, b] = integer_operands
                .each_ref()
                .map(|term| rewrite_integer_observation(term, &mut walk));
            if walk.exhausted {
                return Err(
                    "`rewrite` exhausted its work budget while rewriting Integer terms".into(),
                );
            }
            Proposition::condition_is(operator.written(a, b), *expected)
        }
        Proposition::ConditionIs(condition, expected) => {
            if let Some(admitted) = shared_goal_machine_comparison(condition, operands) {
                return admitted
                    .map(|condition| Proposition::condition_is(condition, *expected))
                    .and_then(|rewritten| absent_unless_changed(goal, rewritten));
            }
            let [left, right] = written_pair();
            let (operator, [goal_left, goal_right]) =
                condition.written_machine_predicate_operands().ok_or(
                    "`rewrite` cannot substitute this native equality in the selected condition",
                )?;
            let wide_equality = matches!(
                operator,
                BitvectorComparisonOp::Compare(format, CompareRelation::Equal)
                    if format.format().bits() == 64
            );
            let rewrite_operand = |operand: &OldMachineTerm| {
                let rewritten = rewrite_term(operand, left, right);
                // An unsigned widening of a substituted signed word still
                // needs the written conversion to uint32 before it widens.
                if wide_equality
                    && format == MachineIntegerType::Int32
                    && let OldMachineTerm::Cast {
                        spelling,
                        from: MachineIntegerType::UInt32,
                        to: destination,
                        value,
                    } = &rewritten
                    && matches!(
                        destination,
                        MachineIntegerType::Int64 | MachineIntegerType::UInt64
                    )
                    && value.as_ref() == right
                    && &rewritten != operand
                    && value.sign_cast32_operand().is_none()
                    && value.written_literal_bits().is_none()
                {
                    OldMachineTerm::Cast {
                        spelling: *spelling,
                        from: MachineIntegerType::UInt32,
                        to: *destination,
                        value: Box::new(OldMachineTerm::Cast {
                            spelling: MachineCastSpelling::Generic,
                            from: MachineIntegerType::Int32,
                            to: MachineIntegerType::UInt32,
                            value: value.clone(),
                        }),
                    }
                } else {
                    rewritten
                }
            };
            let rewritten_left = rewrite_operand(goal_left);
            let rewritten_right = rewrite_operand(goal_right);
            let condition = if let BitvectorComparisonOp::Compare(
                format @ (MachineIntegerType::Int32 | MachineIntegerType::UInt32),
                CompareRelation::Equal,
            ) = operator
                && MachineOperandView::from(&rewritten_left)
                    .written_word32()
                    .is_some()
                && MachineOperandView::from(&rewritten_right)
                    .written_word32()
                    .is_some()
                && (&rewritten_left != goal_left || &rewritten_right != goal_right)
            {
                // The outer rewrite already folds closed word equalities.
                // Use that constructor directly once substitution has closed
                // the goal, without building and exporting a predicate first.
                StoredConditionTerm::machine_compare(
                    format,
                    CompareRelation::Equal,
                    rewritten_left,
                    rewritten_right,
                )
            } else {
                rebuild_goal_machine_comparison(operator, rewritten_left, rewritten_right)
            };
            Proposition::condition_is(condition, *expected)
        }
        Proposition::ResourceSeparate {
            left: goal_left,
            right: goal_right,
        } => Proposition::ResourceSeparate {
            left: Box::new(rewrite_resource_term(goal_left)),
            right: Box::new(rewrite_resource_term(goal_right)),
        },
        Proposition::ResourceViewable {
            memory,
            point,
            resource,
        } => {
            crate::kernel::resource_viewable(memory, point.clone(), rewrite_resource_term(resource))
        }
        Proposition::ResourceContains { parent, child } => Proposition::ResourceContains {
            parent: Box::new(rewrite_resource_term(parent)),
            child: Box::new(rewrite_resource_term(child)),
        },
        Proposition::MemoryReadDefined {
            at,
            memory,
            pointer,
            value_type,
            point,
        } => Proposition::MemoryReadDefined {
            point: point.clone(),
            at: *at,
            memory: memory.clone(),
            pointer: pointer.with_offset(rewrite_offset_term(&pointer.offset, operands)),
            value_type: *value_type,
        },
        Proposition::MemoryLoadable {
            memory,
            base,
            bytes,
            wide,
            point,
        } => Proposition::MemoryLoadable {
            point: point.clone(),
            memory: memory.clone(),
            base: base.with_offset(rewrite_offset_term(&base.offset, operands)),
            bytes: rewrite_byte_count(bytes, *wide, operands[0], operands[1]),
            wide: *wide,
        },
        Proposition::Equal(Term::Algebraic(goal_left), Term::Algebraic(goal_right)) => {
            let [left, right] = written_pair();
            // A folded literal in a constructor field or call argument can
            // recover a widening just as in a word equality. Keep the cited
            // word's format so a signed replacement is converted before
            // zero extension, including inside retained machine arguments.
            let rewrite_term =
                |term: &OldMachineTerm| rewrite_term_as(term, left, right, Some(format));
            let rewrite_pointer = |pointer: &Address| {
                pointer.with_offset(rewrite_offset_term(&pointer.offset, operands))
            };
            let rewrite_shared = |value: &SharedMachineIntegerTerm| {
                rewrite_machine_argument(value, operands[0], operands[1], rewrite_term)
            };
            Proposition::Equal(
                Term::Algebraic(
                    rewrite_algebraic(
                        goal_left.old_form(),
                        &rewrite_term,
                        &rewrite_pointer,
                        &rewrite_shared,
                    )
                    .into(),
                ),
                Term::Algebraic(
                    rewrite_algebraic(
                        goal_right.old_form(),
                        &rewrite_term,
                        &rewrite_pointer,
                        &rewrite_shared,
                    )
                    .into(),
                ),
            )
        }
        _ => {
            return Err(AtomicRewriteRefusal::Absent(
                "`rewrite` int32 equality does not occur in this goal".to_string(),
            ));
        }
    };
    absent_unless_changed(goal, rewritten)
}

fn absent_unless_changed(
    goal: &Proposition,
    rewritten: Proposition,
) -> Result<Proposition, AtomicRewriteRefusal> {
    if &rewritten == goal {
        return Err(AtomicRewriteRefusal::Absent(
            "`rewrite` equality does not occur in the current goal".to_string(),
        ));
    }
    Ok(rewritten)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_rewritten_null_comparison_keeps_the_numeric_address_of_a_pure_call() {
        let _session = crate::kernel::VerificationSession::enter();
        let pointer = Address::new("p".into(), AddressOffset::constant(0));
        let null = Address::null();
        let call = Address::new(
            AddressBase::PureFunctionApplication(SharedPureApplication::intern(
                "tree_parent".into(),
                vec![],
            )),
            AddressOffset::constant(0),
        );
        let rewritten = rewrite_address_goal(
            [pointer.shared().clone(), null.shared().clone()],
            false,
            |address| {
                if address == &null {
                    call.clone()
                } else {
                    address.clone()
                }
            },
        );
        assert_eq!(
            rewritten.ok(),
            Some(Proposition::condition_is(
                StoredConditionTerm::numeric_pointer_address_equal(&pointer, &call),
                false,
            )),
        );
    }

    #[test]
    fn a_rewrite_source_is_null_only_for_a_null_pointer_source() {
        let _session = crate::kernel::VerificationSession::enter();
        let address = Address::new("p".into(), AddressOffset::constant(0));
        let pointers = |left: &Address, right: &Address| {
            Proposition::condition_is(
                StoredConditionTerm::written_address_equal(left, right),
                true,
            )
        };
        assert!(rewrite_source_is_null_pointer(&pointers(
            &Address::null(),
            &address
        )));
        assert!(!rewrite_source_is_null_pointer(&pointers(
            &address,
            &Address::null()
        )));

        // A word literal source replays, so it is not refused.
        let zero = crate::kernel::machine_integer::range::constant_word(
            MachineIntegerType::UInt64,
            &0.into(),
        )
        .unwrap();
        let word = OldMachineTerm::var(Variable(991_951));
        let equality = Proposition::condition_is(
            StoredConditionTerm::written_machine_comparison(
                MachineIntegerType::UInt64,
                CompareRelation::Equal,
                [(&zero).into(), (&word).into()],
            ),
            true,
        );
        assert!(!rewrite_source_is_null_pointer(&equality));
    }

    #[test]
    fn a_pointer_alignment_atom_has_no_reverse() {
        let _session = crate::kernel::VerificationSession::enter();
        let pointer = Address::symbolic(Variable(991_961));
        let aligned =
            Proposition::condition_is(StoredConditionTerm::pointer_aligned(pointer, 8), true);
        assert!(reverse_equality(&aligned).is_none());

        // A plain 64-bit word equality with zero keeps its reverse.
        let format = MachineIntegerType::Int64;
        let word = KernelTerm::variable(KernelType::Program(ProgramType::Int64), Variable(991_962));
        let zero = KernelTerm::written_machine_literal(format, 0);
        let equality = Proposition::condition_is(
            StoredConditionTerm::from_root(KernelTerm::boolean_comparison_raw(
                format,
                CompareRelation::Equal,
                [word, zero],
            ))
            .unwrap(),
            true,
        );
        assert!(reverse_equality(&equality).is_some());
    }

    #[test]
    fn exact_loadable_rewrite_uses_the_selected_machine_roots() {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let variable =
            |id| KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(id));
        let a = variable(991_941);
        let b = variable(991_942);
        let source =
            KernelTerm::machine_binary_shared(format, MachineBinaryOp::Add, [a.clone(), b.clone()]);
        let replacement =
            KernelTerm::machine_binary_shared(format, MachineBinaryOp::Multiply, [a, b]);
        let equality = Proposition::condition_is(
            StoredConditionTerm::from_root(KernelTerm::boolean_comparison_raw(
                format,
                CompareRelation::Equal,
                [source.clone(), replacement.clone()],
            ))
            .unwrap(),
            true,
        );
        let memory = SymbolicMemory::new();
        let point = ProgramPoint::starting_at(&memory).path_link().clone();
        let base = Address::symbolic(Variable(991_943));
        let goal = |root| Proposition::MemoryLoadable {
            memory: memory.clone(),
            point: point.clone(),
            base: base.clone(),
            bytes: StoredMachineTerm::from_root(root).unwrap(),
            wide: false,
        };
        let count = |selected| {
            KernelTerm::machine_binary_shared(
                format,
                MachineBinaryOp::Subtract,
                [selected, variable(991_944)],
            )
        };
        let input = goal(count(source));
        let expected = goal(count(replacement));
        let exports = KernelTermExport::machine_export_count();
        let rewritten = rewrite_atomic_proposition_by_exact_equality(&input, &equality).unwrap();
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert_eq!(rewritten, expected);
        let facts = PureFactStore::from_ordered(std::slice::from_ref(&equality));
        assert_eq!(
            facts
                .check_equality_rewrite(&input, &equality)
                .unwrap()
                .proposition(),
            &expected
        );
    }

    #[test]
    fn rewriting_an_index_read_keeps_its_selected_point_and_registered_width() {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::UInt64;
        let kind = LoadKind::of_type(format.program_type()).unwrap();
        let from = Address::symbolic(Variable(998_954));
        let other_base = Address::symbolic(Variable(998_955));
        let other_offset = from.with_offset(AddressOffset::constant(24));
        let point = ProgramPoint::starting_at(&SymbolicMemory::new()).for_exact_read();
        let bytes = 16;
        let read = crate::kernel::eval::select_exact_scalar_cell(&point, &from, kind, bytes)
            .written_read(kind);
        let root = KernelTerm::from_owned_machine_read(format, read.clone());
        let index = SharedMachineIntegerTerm::from_shared(format, root.clone()).unwrap();
        let exports = KernelTermExport::machine_export_count();
        for target in [&from, &other_base, &other_offset] {
            let mapped = rewrite_shared_pointer_reads(
                &index,
                &|pointer| {
                    assert_eq!(pointer, &from);
                    target.clone()
                },
                |_| panic!("the held read should bypass the native leaf callback"),
            )
            .unwrap();
            let mapped = mapped.shared_operand().unwrap();
            if target == &from {
                assert_eq!(mapped, &root);
            } else {
                let (selected_point, selected_address, selected_kind) =
                    mapped.borrowed_read_descriptor().unwrap();
                assert!(selected_point.written_read_key() == point.written_read_key());
                assert_eq!(selected_address, target);
                assert_eq!(selected_kind, kind);
                assert_eq!(
                    crate::kernel::eval::observed_scalar_read_width(selected_point, target, kind),
                    Some(bytes)
                );
                assert!(!mapped.has_cached_machine_leaf());
            }
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(
            matches!(
                root.integer_read_form(),
                Some(crate::kernel::IntegerReadForm::Descriptor { .. })
            ) && !root.has_cached_machine_leaf()
        );
        assert!(!root.has_cached_machine_leaf());

        // A different outer carrier keeps the established leaf rewrite.
        let mismatch = MachineIntegerType::UInt32;
        let mismatched = KernelTerm::from_owned_machine_read(mismatch, read.clone());
        let index_with_mismatch =
            SharedMachineIntegerTerm::from_shared(mismatch, mismatched.clone()).unwrap();
        let used_fallback = std::cell::Cell::new(false);
        let unchanged = rewrite_shared_pointer_reads(
            &index_with_mismatch,
            &|_| panic!("a different read carrier should use the native leaf callback"),
            |word| {
                used_fallback.set(true);
                word.clone()
            },
        )
        .unwrap();
        assert!(used_fallback.get());
        assert_eq!(unchanged.shared_operand(), Some(&mismatched));

        let source = read.into_word();
        let expected = rewrite_read_address(&source, other_offset.clone());
        let rewritten = rewrite_shared_pointer_reads(&index, &|_| other_offset.clone(), |_| {
            panic!("the held read should bypass the native leaf callback")
        })
        .unwrap();
        assert_eq!(
            KernelTermExport::machine(rewritten.shared_operand().unwrap()).unwrap(),
            expected
        );
    }

    #[test]
    fn pointer_rewrites_keep_written_comparison_and_selected_read() {
        use crate::kernel::MachineOperandView;

        let _session = VerificationSession::enter();
        let from = Address::symbolic(Variable(998_950));
        let other_base = Address::symbolic(Variable(998_951));
        let other_offset = from.offset_by_int32_elements(OldMachineTerm::var(Variable(998_953)));
        for (to, format, relation, kind, bytes) in [
            (
                &other_base,
                MachineIntegerType::Int32,
                CompareRelation::GreaterEqual,
                LoadKind::Int32,
                4,
            ),
            (
                &other_base,
                MachineIntegerType::UInt8,
                CompareRelation::LessThan,
                LoadKind::UInt8,
                1,
            ),
            (
                &other_offset,
                MachineIntegerType::UInt32,
                CompareRelation::Equal,
                LoadKind::Int32,
                4,
            ),
            (
                &other_offset,
                MachineIntegerType::Int64,
                CompareRelation::Equal,
                LoadKind::Bits64,
                8,
            ),
        ] {
            let memory = intern_memory(SymbolicMemory::new().store(
                to.clone(),
                ProgramValue::Int32(crate::kernel::RetainedInt32::from_written_word(7u32.into())),
            ));
            let point = ProgramPoint::at(&memory).for_exact_read();
            let load =
                crate::kernel::eval::scalar_read_for_exact_cell_at(&point, &from, kind, bytes);
            let bound = OldMachineTerm::var(Variable(998_952));
            let goal = Proposition::condition_is(
                StoredConditionTerm::written_machine_comparison_with_raw_reads(
                    format,
                    relation,
                    [&load, &bound].map(MachineOperandView::Old),
                ),
                false,
            );
            let cited = Proposition::condition_is(
                StoredConditionTerm::written_address_equal(&from, to),
                true,
            );
            let Proposition::ConditionIs(rewritten, false) =
                rewrite_atomic_proposition_by_exact_equality(&goal, &cited).unwrap()
            else {
                panic!("expected the rewritten comparison to retain false polarity");
            };
            let (written_format, written_relation, [read, written_bound]) =
                rewritten.producer_view().comparison().unwrap();
            assert_eq!((written_format, written_relation), (format, relation));
            assert_eq!(written_bound.written_predicate_operand().as_ref(), &bound);
            let selected = crate::kernel::eval::scalar_read_observation(read).unwrap();
            assert_eq!(selected.point, point);
            assert_eq!(&selected.pointer, to);
            assert_eq!((selected.kind, selected.bytes), (kind, bytes));
        }
    }

    #[test]
    fn rebuilt_overflow_goal_keeps_its_operands_and_operation() {
        use crate::kernel::OverflowOperation;
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let goal = rebuild_goal_machine_comparison(
            BitvectorComparisonOp::Overflows(format, OverflowOperation::Subtract),
            OldMachineTerm::constant(7),
            OldMachineTerm::constant(4),
        );
        let (width, op, [left, right]) = goal.producer_view().overflow().unwrap();
        assert_eq!(width, format);
        assert_eq!(op, OverflowOperation::Subtract);
        assert_eq!(left.word32_constant(), Some(7));
        assert_eq!(right.word32_constant(), Some(4));
    }

    #[test]
    fn checked_pointer_index_rewrite_preserves_shared_arithmetic() {
        for ty in [
            MachineIntegerType::Int32,
            MachineIntegerType::Int64,
            MachineIntegerType::UInt64,
        ] {
            let _session = VerificationSession::enter();
            let x = OldMachineTerm::var(Variable(1081001));
            let y = OldMachineTerm::var(Variable(1081002));
            let root = KernelTerm::retained_machine_operand(ty, MachineOperandView::Old(&x));
            let root =
                KernelTerm::machine_binary_shared(ty, MachineBinaryOp::Add, [root.clone(), root]);
            let index = SharedMachineIntegerTerm::from_shared(ty, root).unwrap();
            let pointer = Address::new(
                AddressBase::ExternalArgument,
                if ty == MachineIntegerType::Int32 {
                    AddressOffset::int32_scaled(index.clone(), 4)
                } else {
                    AddressOffset::int64_scaled(index.clone(), 4, ty == MachineIntegerType::UInt64)
                },
            );
            let goal = Proposition::condition_is(
                StoredConditionTerm::address_equal(
                    &pointer.clone(),
                    &Address::symbolic(Variable(1081003)),
                ),
                true,
            );
            let equality = Proposition::condition_is(
                StoredConditionTerm::machine_compare(
                    ty,
                    CompareRelation::Equal,
                    x.clone(),
                    y.clone(),
                ),
                true,
            );
            let facts = PureFactStore::default().with_fact(equality.clone());
            let exports = KernelTermExport::machine_export_count();
            let checked = facts.check_equality_rewrite(&goal, &equality).unwrap();
            assert_ne!(checked.proposition(), &goal);
            assert!(
                PureFactStore::default()
                    .check_equality_rewrite(&goal, &equality)
                    .is_err()
            );
            let substituted = crate::kernel::reasoning::substitute_bitvector_variable_in_pointer(
                &pointer,
                Variable(1081001),
                &y,
            );
            assert_ne!(substituted, pointer);
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert!(!index.has_boxed_operand());
        }
    }

    #[test]
    fn address_rewrite_preserves_the_registered_read_width_without_prior_target_reads() {
        for bytes in [4, 8] {
            let _session = VerificationSession::enter();
            let memory = intern_memory(SymbolicMemory::new());
            let index = OldMachineTerm::var(Variable(73_001));
            let base = Address::new(
                AddressBase::ExternalArgument,
                AddressOffset::scale_int32(OldMachineTerm::var(Variable(73_002)), 4),
            );
            let address = base.offset_by_int32_elements(index.clone());
            // The read's producer records that it accesses `bytes` bytes.
            let read = crate::kernel::eval::canonical_form_of_load_at_width(
                &ProgramPoint::at(&memory),
                address,
                LoadKind::Int32,
                bytes,
            );
            let goal = Proposition::condition_is(
                StoredConditionTerm::signed_less_equal(read, 7u32.into()),
                true,
            );
            let equality = Proposition::condition_is(
                StoredConditionTerm::int32_equal(index, 0u32.into()),
                true,
            );
            let rewritten = rewrite_with_admitted_equality(&goal, &equality).unwrap();
            let Some((_, _, [left, _], true)) = rewritten.written_machine_comparison() else {
                panic!("rewritten scalar comparison");
            };
            assert!(matches!(left, OldMachineTerm::MemoryLoad(..)));
            let observed = crate::kernel::eval::scalar_read_observation(
                crate::kernel::MachineOperandView::Old(left),
            )
            .unwrap();
            assert_eq!(observed.bytes, bytes);
            assert_eq!(observed.pointer, base);
        }
    }

    #[test]
    fn rewritten_pointer_carriers_select_the_last_write_to_their_bytes() {
        for scalar_bytes in [Some(4), Some(8), None] {
            let _session = VerificationSession::enter();
            let from = Address::new(AddressBase::Temporary(1), AddressOffset::constant(0));
            let to = Address::new(AddressBase::Temporary(2), AddressOffset::constant(0));
            let store = |state: &crate::kernel::ExecutionState, cell: Address| {
                state.clone().with_memory(state.memory().clone().store(
                    cell,
                    ProgramValue::Int32(crate::kernel::RetainedInt32::from_written_word(
                        1u32.into(),
                    )),
                ))
            };
            let low = store(&crate::kernel::ExecutionState::new(), to.clone());
            let high = store(&low, to.offset_by_bytes(4));
            let site = store(&high, from.clone()).program_point();
            let input = match scalar_bytes {
                Some(bytes) => Address::symbolic(crate::kernel::eval::mint_load_variable_at(
                    &site,
                    &from,
                    LoadKind::Int32,
                    &site,
                    bytes,
                )),
                None => crate::kernel::Load::at(site.for_exact_read(), &from).address(),
            };
            let moved = rewrite_through_loaded_address_base(
                &input,
                &|cell| {
                    if cell == &from {
                        to.clone()
                    } else {
                        cell.clone()
                    }
                },
                &PointerReadRewrites::default(),
            )
            .unwrap();
            let (point, address) = match &moved.base {
                AddressBase::Load(load) => (load.point().clone(), load.cell().clone()),
                AddressBase::Symbolic(variable) => {
                    crate::kernel::eval::registered_load_point_for_variable(variable).unwrap()
                }
                _ => panic!("expected a pointer read"),
            };
            let expected = if scalar_bytes == Some(4) { &low } else { &high };
            assert_eq!(point.read_version_id(), expected.program_point().id());
            assert_eq!(address, to);
        }
    }

    #[test]
    fn address_rewrite_reaches_legacy_pointer_reads_beyond_eight_levels() {
        let _session = VerificationSession::enter();
        let memory = crate::kernel::intern_memory(SymbolicMemory::new());
        let from = Address::symbolic(Variable(998_930));
        let to = Address::symbolic(Variable(998_931));
        let other = from.clone();
        let rewritten_other = to.clone();
        let cited = Proposition::condition_is(
            StoredConditionTerm::address_equal(&from.clone(), &to.clone()),
            true,
        );
        let facts = PureFactStore::default().with_fact(cited.clone());
        let point = crate::kernel::ProgramPoint::starting_at(memory.memory());
        let read = |address: &Address| {
            Address::symbolic(crate::kernel::eval::load_variable_for_exact_cell(
                &point,
                address,
                LoadKind::Int32,
                4,
            ))
        };
        let mut input = from;
        let mut expected = to;
        for depth in 1..=32 {
            input = read(&input);
            expected = read(&expected);
            let goal = Proposition::condition_is(
                StoredConditionTerm::address_equal(&input.clone(), &other.clone()),
                true,
            );
            let result = facts.check_equality_rewrite(&goal, &cited).unwrap();
            let wanted = Proposition::condition_is(
                StoredConditionTerm::address_equal(&expected.clone(), &rewritten_other.clone()),
                true,
            );
            assert_eq!(result.proposition(), &wanted, "read depth {depth}");
        }
    }

    #[test]
    fn address_rewrite_preserves_native_read_versions_beside_a_shallow_occurrence() {
        let _session = VerificationSession::enter();
        let from = Address::symbolic(Variable(998_940));
        let to = Address::symbolic(Variable(998_941));
        let stored = ProgramValue::pointer(Address::symbolic(Variable(998_942)));
        let memory = SymbolicMemory::new().store(to.clone(), stored);
        let state = crate::kernel::ExecutionState::new().with_memory(memory);
        let site = state.program_point();
        let read = |address: &Address| {
            let point = site
                .unchanged_since(address, crate::kernel::C_POINTER_BYTE_WIDTH)
                .unwrap();
            crate::kernel::Load::at(point, address).address()
        };
        let cited = Proposition::condition_is(
            StoredConditionTerm::address_equal(&from.clone(), &to.clone()),
            true,
        );
        let facts = PureFactStore::default().with_fact(cited.clone());
        let mut input = from.clone();
        let mut expected = to.clone();
        for depth in 1..=32 {
            input = read(&input);
            expected = read(&expected);
            let goal = Proposition::condition_is(
                StoredConditionTerm::address_equal(&input.clone(), &from.clone()),
                true,
            );
            let wanted = Proposition::condition_is(
                StoredConditionTerm::address_equal(&expected.clone(), &to.clone()),
                true,
            );
            assert_eq!(
                facts
                    .check_equality_rewrite(&goal, &cited)
                    .unwrap()
                    .proposition(),
                &wanted,
                "read depth {depth}"
            );
        }
        let later = state.memory().clone().store(
            to.clone(),
            ProgramValue::pointer(Address::symbolic(Variable(998_943))),
        );
        let _ = state
            .with_memory(later)
            .program_point()
            .symbolic_pointer_version_load(&to, ProgramType::Int32Pointer);
        let goal = Proposition::condition_is(
            StoredConditionTerm::address_equal(&input.offset_by_bytes(8), &from.clone()),
            true,
        );
        let wanted = Proposition::condition_is(
            StoredConditionTerm::address_equal(&expected.offset_by_bytes(8), &to.clone()),
            true,
        );
        assert_eq!(
            facts
                .check_equality_rewrite(&goal, &cited)
                .unwrap()
                .proposition(),
            &wanted,
            "the displaced read retains the original state"
        );
    }

    #[test]
    fn address_rewrite_keeps_legacy_reads_named_when_the_target_stores_bits() {
        let _session = VerificationSession::enter();
        let from = Address::symbolic(Variable(998_960));
        let to = Address::symbolic(Variable(998_961));
        let memory = crate::kernel::intern_memory(SymbolicMemory::new().store(
            to.clone(),
            ProgramValue::Int32(crate::kernel::RetainedInt32::from_written_word(7u32.into())),
        ));
        let read = |address: &Address| {
            let load = OldMachineTerm::read_named(
                ProgramPoint::at(&memory),
                Box::new(address.clone()),
                LoadKind::Int32,
            );
            let (variable, _) =
                crate::kernel::load_variable_for_term(&load).expect("legacy read adapter");
            Address::symbolic(variable)
        };
        let input = read(&from);
        let expected = read(&to);
        let cited = Proposition::condition_is(
            StoredConditionTerm::address_equal(&from.clone(), &to.clone()),
            true,
        );
        let facts = PureFactStore::default().with_fact(cited.clone());
        let goal =
            Proposition::condition_is(StoredConditionTerm::address_equal(&input, &from), true);
        let wanted =
            Proposition::condition_is(StoredConditionTerm::address_equal(&expected, &to), true);
        assert_eq!(
            facts
                .check_equality_rewrite(&goal, &cited)
                .unwrap()
                .proposition(),
            &wanted
        );
    }

    fn observed_native_bound(ty: MachineIntegerType) -> OldMachineTerm {
        match ty {
            MachineIntegerType::Int64 => OldMachineTerm::int64_constant(10),
            MachineIntegerType::UInt64 => OldMachineTerm::uint64_constant(10),
            _ => OldMachineTerm::constant(10),
        }
    }

    fn observed_old_condition(
        ty: MachineIntegerType,
        operation: usize,
        left: OldMachineTerm,
        right: OldMachineTerm,
    ) -> crate::kernel::StoredConditionTerm {
        use MachineIntegerType::{Int32, Int64, UInt32, UInt64};
        match (ty, operation) {
            (Int32 | UInt32, 0) => {
                crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                    MachineIntegerType::Int32,
                    CompareRelation::Equal,
                    [&left, &right],
                )
            }
            (Int64 | UInt64, 0) => {
                crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                    MachineIntegerType::Int64,
                    CompareRelation::Equal,
                    [&left, &right],
                )
            }
            (Int32, 1) => crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                MachineIntegerType::Int32,
                CompareRelation::LessEqual,
                [&left, &right],
            ),
            (Int64, 1) => crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                MachineIntegerType::Int64,
                CompareRelation::LessEqual,
                [&left, &right],
            ),
            (UInt32, 1) => StoredConditionTerm::unsigned_less_equal(left, right),
            (UInt64, 1) => crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                MachineIntegerType::UInt64,
                CompareRelation::LessEqual,
                [&left, &right],
            ),
            (Int32, 2) => crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                MachineIntegerType::Int32,
                CompareRelation::LessThan,
                [&left, &right],
            ),
            (Int64, 2) => crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                MachineIntegerType::Int64,
                CompareRelation::LessThan,
                [&left, &right],
            ),
            (UInt32, 2) => StoredConditionTerm::unsigned_less_than(left, right),
            (UInt64, 2) => crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                MachineIntegerType::UInt64,
                CompareRelation::LessThan,
                [&left, &right],
            ),
            _ => unreachable!(),
        }
    }

    #[test]
    fn integer_rewrite_reaches_observations_beside_an_already_rewritten_integer_leaf() {
        use MachineIntegerType::{Int32, Int64, UInt32, UInt64};
        let word = OldMachineTerm::var(Variable(74_001));
        let target: SharedIntegerTerm = IntegerTerm::var(Variable(74_002)).into();
        let bound: SharedIntegerTerm = IntegerTerm::constant_i64(10).into();
        for ty in [Int32, UInt32, Int64, UInt64] {
            let source: SharedIntegerTerm =
                IntegerTerm::from_machine(ty, word.clone()).unwrap().into();
            let cited = Proposition::condition_is(
                crate::kernel::IntegerComparisonOperator::Equal
                    .written(source.clone(), target.clone()),
                true,
            );
            let integer_leaf = Proposition::condition_is(
                crate::kernel::IntegerComparisonOperator::Equal
                    .written(source.clone(), bound.clone()),
                true,
            );
            let expected_integer_leaf = Proposition::condition_is(
                crate::kernel::IntegerComparisonOperator::Equal
                    .written(target.clone(), bound.clone()),
                true,
            );
            for operation in 0..3 {
                for reverse in [false, true] {
                    let (left, right, expected_left, expected_right) = if reverse {
                        (
                            observed_native_bound(ty),
                            word.clone(),
                            bound.clone(),
                            target.clone(),
                        )
                    } else {
                        (
                            word.clone(),
                            observed_native_bound(ty),
                            target.clone(),
                            bound.clone(),
                        )
                    };
                    for truth in [false, true] {
                        let native = Proposition::condition_is(
                            observed_old_condition(ty, operation, left.clone(), right.clone()),
                            truth,
                        );
                        let (operator, a, b, expected_truth) = match (operation, truth) {
                            (0, truth) => (
                                IntegerComparisonOperator::Equal,
                                &expected_left,
                                &expected_right,
                                truth,
                            ),
                            (1, true) => (
                                IntegerComparisonOperator::LessEqual,
                                &expected_left,
                                &expected_right,
                                true,
                            ),
                            (1, false) => (
                                IntegerComparisonOperator::LessThan,
                                &expected_right,
                                &expected_left,
                                true,
                            ),
                            (2, true) => (
                                IntegerComparisonOperator::LessThan,
                                &expected_left,
                                &expected_right,
                                true,
                            ),
                            (2, false) => (
                                IntegerComparisonOperator::LessEqual,
                                &expected_right,
                                &expected_left,
                                true,
                            ),
                            _ => unreachable!(),
                        };
                        let condition = operator.written(a.clone(), b.clone());
                        let goal =
                            Proposition::And(Box::new(integer_leaf.clone()), Box::new(native));
                        let expected = Proposition::And(
                            Box::new(expected_integer_leaf.clone()),
                            Box::new(Proposition::condition_is(condition, expected_truth)),
                        );
                        assert_eq!(
                            rewrite_with_admitted_equality(&goal, &cited).unwrap(),
                            expected,
                            "{ty:?} op {operation} reverse {reverse} truth {truth}"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn integer_rewrite_keeps_other_observation_formats_and_operands_in_compounds() {
        use MachineIntegerType::{Int32, Int64, UInt32, UInt64};
        let word = OldMachineTerm::var(Variable(74_101));
        let target: SharedIntegerTerm = IntegerTerm::var(Variable(74_102)).into();
        let bound: SharedIntegerTerm = IntegerTerm::constant_i64(10).into();
        for source_ty in [Int32, UInt32, Int64, UInt64] {
            let source: SharedIntegerTerm = IntegerTerm::from_machine(source_ty, word.clone())
                .unwrap()
                .into();
            let cited = Proposition::condition_is(
                crate::kernel::IntegerComparisonOperator::Equal
                    .written(source.clone(), target.clone()),
                true,
            );
            for goal_ty in [Int32, UInt32, Int64, UInt64] {
                if source_ty == goal_ty {
                    continue;
                }
                let native = Proposition::condition_is(
                    observed_old_condition(
                        goal_ty,
                        1,
                        word.clone(),
                        observed_native_bound(goal_ty),
                    ),
                    true,
                );
                let goal = Proposition::And(
                    Box::new(Proposition::condition_is(
                        crate::kernel::IntegerComparisonOperator::Equal
                            .written(source.clone(), bound.clone()),
                        true,
                    )),
                    Box::new(native.clone()),
                );
                let expected = Proposition::And(
                    Box::new(Proposition::condition_is(
                        crate::kernel::IntegerComparisonOperator::Equal
                            .written(target.clone(), bound.clone()),
                        true,
                    )),
                    Box::new(native),
                );
                assert_eq!(
                    rewrite_with_admitted_equality(&goal, &cited).unwrap(),
                    expected
                );
            }
            let native = Proposition::condition_is(
                observed_old_condition(
                    source_ty,
                    1,
                    OldMachineTerm::var(Variable(74_103)),
                    observed_native_bound(source_ty),
                ),
                true,
            );
            assert!(rewrite_with_admitted_equality(&native, &cited).is_err());
        }
    }

    #[test]
    fn integer_observation_rewrite_keeps_quantifier_capture_checks() {
        let variable = Variable(74_151);
        let word = OldMachineTerm::var(variable);
        let source = IntegerTerm::from_machine(MachineIntegerType::Int32, word.clone()).unwrap();
        let cited = integer_equality(source, IntegerTerm::var(Variable(74_152)));
        let goal = crate::kernel::quantifiers::test_forall(
            Default::default(),
            variable,
            Sort::ProgramInt32,
            Proposition::condition_is(
                observed_old_condition(
                    MachineIntegerType::Int32,
                    1,
                    word,
                    observed_native_bound(MachineIntegerType::Int32),
                ),
                true,
            ),
        );
        assert!(rewrite_with_admitted_equality(&goal, &cited).is_err());
    }

    #[test]
    fn modular_rewrite_substitutes_inside_a_signed_observation() {
        let _session = VerificationSession::enter();
        let ty = MachineIntegerType::Int32;
        let i = OldMachineTerm::var(Variable(1007180));
        let count = OldMachineTerm::var(Variable(1007181));
        let start = OldMachineTerm::var(Variable(1007182));
        let observe = |value| IntegerTerm::from_machine(ty, value).unwrap();
        let cited = integer_equality(
            observe(i.clone()),
            IntegerTerm::add(observe(start.clone()), observe(count.clone())),
        );
        let goal = integer_equality(
            observe(OldMachineTerm::subtract(i, count)),
            observe(start.clone()),
        );
        let before = KernelTermExport::machine_export_count();
        let result = rewrite_with_admitted_equality(&goal, &cited).unwrap();
        assert_ne!(result, goal);
        assert_eq!(KernelTermExport::machine_export_count(), before);
    }

    #[test]
    fn modular_rewrite_retains_shared_residue_operands() {
        let _session = VerificationSession::enter();
        let ty = MachineIntegerType::Int32;
        let x = KernelTerm::variable(KernelType::Program(ty.program_type()), Variable(1007190));
        let root = KernelTerm::machine_binary_shared(ty, MachineBinaryOp::Add, [x.clone(), x]);
        let observed = |format| {
            IntegerTerm::Machine(
                SharedMachineIntegerTerm::from_shared(
                    format,
                    root.with_machine_observation_type(format),
                )
                .unwrap(),
            )
        };
        let cited = integer_equality(observed(ty), IntegerTerm::constant_i64(-1));
        let goal = Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::Equal.condition(
                observed(MachineIntegerType::UInt32),
                IntegerTerm::constant_i64(4294967295),
            ),
            true,
        );
        let before = KernelTermExport::machine_export_count();
        assert!(rewrite_with_admitted_equality_as_written(&goal, &cited).is_err());
        let rewritten = rewrite_with_admitted_equality(&goal, &cited).unwrap();
        assert_ne!(rewritten, goal);
        assert_eq!(KernelTermExport::machine_export_count(), before);
    }

    fn equality(left: OldMachineTerm, right: OldMachineTerm) -> Proposition {
        Proposition::condition_is(
            crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                MachineIntegerType::Int32,
                CompareRelation::Equal,
                [&left, &right],
            ),
            true,
        )
    }

    fn integer_equality(a: IntegerTerm, b: IntegerTerm) -> Proposition {
        Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::Equal.written(a.into(), b.into()),
            true,
        )
    }

    #[test]
    fn shared_signed_byte_equality_preserves_the_selected_read() {
        let _session = VerificationSession::enter();
        let memory = crate::kernel::intern_memory(SymbolicMemory::new());
        let byte = OldMachineTerm::memory_read(
            memory,
            Address::symbolic(Variable(982855)),
            LoadKind::UInt8,
        );
        let (name, _) = crate::kernel::eval::load_variable_for_term(&byte).unwrap();
        let format = MachineIntegerType::Int32;
        let literal = OldMachineTerm::constant(u32::MAX);
        for operand in [byte, OldMachineTerm::var(name)] {
            let written = crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                format,
                CompareRelation::Equal,
                [&OldMachineTerm::signed_byte(operand.clone()), &literal],
            );
            let byte = match &operand {
                OldMachineTerm::RetainedVariable(var) => {
                    let var = var.variable();
                    KernelTerm::variable(KernelType::Program(ProgramType::UInt8), *var)
                }
                read => KernelTermImport::default().machine(MachineIntegerType::UInt8, read),
            };
            let cast = KernelTerm::machine_cast_shared(
                MachineCastSpelling::Generic,
                MachineIntegerType::UInt8,
                MachineIntegerType::Int8,
                byte,
            );
            let root = KernelTerm::boolean_comparison_raw(
                format,
                CompareRelation::Equal,
                [
                    cast.with_machine_observation_type(format),
                    KernelTermImport::default().machine(format, &literal),
                ],
            );
            let check = |premise| {
                let result = signed_byte_equality_as_byte_equality(&premise).unwrap();
                let Some((MachineIntegerType::Int32, CompareRelation::Equal, [left, right], true)) =
                    result.written_machine_comparison()
                else {
                    panic!("expected a 32-bit byte equality");
                };
                assert_eq!(*left, operand);
                assert_eq!(right.as_const(), Some(255));
            };
            check(Proposition::condition_is(
                StoredConditionTerm::from_root(root.clone()).unwrap(),
                true,
            ));
            assert!(!root.has_cached_native_argument());
            check(Proposition::condition_is(written, true));
        }
    }

    #[test]
    fn address_rewrite_of_pointer_goal_preserves_owner_and_rewrites_count_read() {
        let _session = VerificationSession::enter();
        let from = Address::symbolic(Variable(982891));
        let to = Address::symbolic(Variable(982892));
        let point = ProgramPoint::at(&crate::kernel::intern_memory(SymbolicMemory::new()));
        let count =
            crate::kernel::eval::scalar_read_for_exact_cell_at(&point, &from, LoadKind::Bits64, 8);
        let wide = Pointer::new(from.clone(), ProgramType::Int32Pointer)
            .with_provenance(from.clone())
            .with_bounds(Some(SubobjectBounds::constant(from.clone(), 32)))
            .with_bounds_owner(Some(from.clone()))
            .with_element_count(count);
        let other = Pointer::new(
            Address::symbolic(Variable(982893)),
            ProgramType::Int32Pointer,
        );
        let root = KernelTerm::pointer_equal_raw([wide.into_shared(), other.clone().into_shared()]);
        let premise = Proposition::condition_is(
            StoredConditionTerm::from_root(KernelTerm::address_equal_raw([
                from.shared().clone(),
                to.shared().clone(),
            ]))
            .unwrap(),
            true,
        );
        for polarity in [false, true] {
            let goal = Proposition::condition_is(
                StoredConditionTerm::from_root(root.clone()).unwrap(),
                polarity,
            );
            let Proposition::ConditionIs(result, truth) = rewrite_proposition_by_exact_equality(
                &goal,
                &premise,
                std::slice::from_ref(&premise),
            )
            .unwrap() else {
                panic!("expected pointer equality")
            };
            assert_eq!(truth, polarity);
            let [left, right] = result.operand_view().pointer_values().unwrap();
            let left = left.export().unwrap();
            assert_eq!(left.address(), &to);
            assert_eq!(left.provenance(), &from);
            assert_eq!(left.bounds_owner(), Some(&from));
            assert_eq!(left.bounds().unwrap().start(), &to);
            assert_eq!(
                left.written_element_count(),
                Some(&OldMachineTerm::read_named(
                    point.clone(),
                    to.clone(),
                    LoadKind::Bits64
                ))
            );
            assert_eq!(right.export().unwrap(), other);
            assert!(!root.has_cached_native_argument());
            assert!(!result.root().unwrap().has_cached_native_argument());
        }
    }

    #[test]
    fn an_address_rewrite_keeps_a_reflexive_thin_comparison_as_written() {
        let _session = VerificationSession::enter();
        let from = Address::symbolic(Variable(982894));
        let to = Address::symbolic(Variable(982895));
        let owner = Address::symbolic(Variable(982896));
        let pointer = |address: &Address| {
            Pointer::new(address.clone(), ProgramType::Int32Pointer)
                .with_provenance(owner.clone())
                .with_bounds_owner(Some(owner.clone()))
        };
        let equality =
            Proposition::condition_is(StoredConditionTerm::written_address_equal(&from, &to), true);
        for truth in [false, true] {
            let goal = Proposition::condition_is(
                StoredConditionTerm::written_pointer_equal(&pointer(&from), &pointer(&to)),
                truth,
            );
            let rewritten = rewrite_proposition_by_exact_equality(
                &goal,
                &equality,
                std::slice::from_ref(&equality),
            )
            .unwrap();
            assert_eq!(
                rewritten,
                Proposition::condition_is(
                    StoredConditionTerm::written_address_equal(&to, &to),
                    truth
                )
            );
        }
    }

    #[test]
    fn full_pointer_premise_preserves_provenance_and_count() {
        let _session = VerificationSession::enter();
        let wide = |id, count| {
            Pointer::new(Address::symbolic(Variable(id)), ProgramType::Int32Pointer)
                .with_provenance(Address::symbolic(Variable(id + 1)))
                .with_element_count(OldMachineTerm::uint64_constant(count))
        };
        let left = wide(982881, 3);
        let right = wide(982883, 7);
        let root = KernelTerm::pointer_equal_raw([left.shared().clone(), right.shared().clone()]);
        let condition = StoredConditionTerm::from_root(root.clone()).unwrap();
        let premise = Proposition::condition_is(condition.clone(), true);
        let reversed = reverse_equality(&premise).unwrap();
        let Proposition::ConditionIs(reverse, true) = &reversed else {
            panic!("expected a pointer equality");
        };
        assert_eq!(
            reverse.operand_view().pointer_values().unwrap(),
            [right.shared().clone(), left.shared().clone()]
        );
        assert!(reverse_equality(&Proposition::condition_is(condition, false)).is_none());
        let term = |p: &Pointer| Term::ProgramValue(ProgramValue::Pointer(p.clone()).into());
        let goal = Proposition::Equal(term(&left), term(&right));
        assert!(rewrite_proposition_by_exact_equality(&goal, &premise, &[]).is_err());
        let rewritten =
            rewrite_proposition_by_exact_equality(&goal, &premise, std::slice::from_ref(&premise))
                .unwrap();
        assert_eq!(rewritten, Proposition::Equal(term(&right), term(&right)));
        assert!(!root.has_cached_native_argument());
        assert!(!reverse.root().unwrap().has_cached_native_argument());
    }

    #[test]
    fn address_rewrite_keeps_goal_roots_and_polarity() {
        let _session = VerificationSession::enter();
        let a = Address::symbolic(Variable(982861));
        let b = Address::symbolic(Variable(982862));
        let c = Address::symbolic(Variable(982863));
        let x = AddressOffset::variable(Variable(982864));
        let seven = AddressOffset::constant(7);
        let address_eq = |a: &Address, b: &Address| {
            KernelTerm::address_equal_raw([a.shared().clone(), b.shared().clone()])
        };
        let offset_eq = |a: &AddressOffset, b: &AddressOffset| {
            KernelTerm::address_offset_equal_raw([a.shared().clone(), b.shared().clone()])
        };
        for (premise, goal, expected) in [
            (address_eq(&a, &b), address_eq(&a, &c), address_eq(&b, &c)),
            (
                address_eq(&a, &b),
                address_eq(&a, &b),
                KernelTerm::boolean_literal(true),
            ),
            (
                offset_eq(&x, &seven),
                address_eq(&a.with_offset(x.clone()), &b),
                address_eq(&a.with_offset(seven.clone()), &b),
            ),
            (
                offset_eq(&x, &seven),
                offset_eq(&x, &seven),
                offset_eq(&seven, &seven),
            ),
        ] {
            let premise =
                Proposition::condition_is(StoredConditionTerm::from_root(premise).unwrap(), true);
            for polarity in [true, false] {
                let written = Proposition::condition_is(
                    StoredConditionTerm::from_root(goal.clone()).unwrap(),
                    polarity,
                );
                let Proposition::ConditionIs(result, actual_polarity) =
                    rewrite_proposition_by_exact_equality(
                        &written,
                        &premise,
                        std::slice::from_ref(&premise),
                    )
                    .unwrap()
                else {
                    panic!("expected rewritten comparison");
                };
                assert_eq!(actual_polarity, polarity);
                assert_eq!(result.root(), Some(&expected));
                assert!(!goal.has_cached_native_argument());
                assert!(!expected.has_cached_native_argument());
            }
        }
    }

    #[test]
    fn reversing_stored_equalities_preserves_the_written_width_and_operand_order() {
        let _session = VerificationSession::enter();
        use MachineIntegerType::*;
        for format in [
            Int8, UInt8, Int16, UInt16, Int32, UInt32, Int64, UInt64, Int128, UInt128,
        ] {
            let words = [Variable(982861), Variable(982862)]
                .map(|v| KernelTerm::variable(KernelType::Program(format.program_type()), v));
            let root =
                KernelTerm::boolean_comparison_raw(format, CompareRelation::Equal, words.clone());
            let field = StoredConditionTerm::from_root(root.clone()).unwrap();
            assert!(reverse_equality(&Proposition::condition_is(field.clone(), false)).is_none());
            let reverse = reverse_equality(&Proposition::condition_is(field, true));
            if format.format().bits() <= 32 || format == Int64 {
                let [a, b] = words;
                let expected =
                    KernelTerm::boolean_comparison_raw(format, CompareRelation::Equal, [b, a]);
                let Some(Proposition::ConditionIs(result, true)) = reverse else {
                    panic!("missing reverse at {format:?}");
                };
                assert_eq!(result.root(), Some(&expected));
            } else {
                assert!(reverse.is_none());
            }
        }
    }

    #[test]
    fn nonreflexive_address_rewrite_uses_the_shared_premise() {
        let _session = VerificationSession::enter();
        let source = Address::symbolic(Variable(982851)).with_offset(AddressOffset::scale_int32(
            OldMachineTerm::var(Variable(982854)),
            1,
        ));
        let target = Address::symbolic(Variable(982852)).offset_by_bytes(7);
        let displaced = source.with_offset(target.offset.clone());
        let memory = SymbolicMemory::new();
        let goal_at = |address: &Address| Proposition::MemoryLoadable {
            point: Default::default(),
            memory: memory.clone(),
            base: address.clone(),
            bytes: OldMachineTerm::constant(1).into(),
            wide: false,
        };
        let other = Address::symbolic(Variable(982853));
        let other_source = other.with_offset(source.offset.clone());
        let other_target = other.with_offset(target.offset.clone());
        for (root, from, to) in [
            (
                KernelTerm::address_equal_raw([source.shared().clone(), target.shared().clone()]),
                &source,
                &target,
            ),
            (
                KernelTerm::address_equal_raw([
                    source.shared().clone(),
                    displaced.shared().clone(),
                ]),
                &other_source,
                &other_target,
            ),
            (
                KernelTerm::address_offset_equal_raw([
                    source.offset.shared().clone(),
                    target.offset.shared().clone(),
                ]),
                &other_source,
                &other_target,
            ),
        ] {
            let premise = Proposition::condition_is(
                StoredConditionTerm::from_root(root.clone()).unwrap(),
                true,
            );
            let goal = goal_at(from);
            let rewritten = rewrite_proposition_by_exact_equality(
                &goal,
                &premise,
                std::slice::from_ref(&premise),
            )
            .unwrap();
            assert_eq!(rewritten, goal_at(to));
            assert!(!root.has_cached_native_argument());
        }
    }

    /// `σ(x) == x` compares `x`'s bits with themselves (rule K6), at either
    /// orientation, and so does the residue of `to_integer(σ(x)) ==
    /// to_integer(x)`: rewriting by either leaves the goal as it is, so a
    /// rewrite search never stacks σ(σ(x)) or files `x` at `uint32`.
    #[test]
    fn a_sign_cast_equality_with_its_operand_is_a_vacuous_rewrite() {
        let x = OldMachineTerm::var(Variable(73_101));
        let tag = OldMachineTerm::var(Variable(73_102));
        let sigma_x = OldMachineTerm::sign_cast32(
            MachineIntegerType::Int32,
            MachineIntegerType::UInt32,
            x.clone(),
        );
        let goal = Proposition::condition_is(
            StoredConditionTerm::unsigned_less_equal(
                OldMachineTerm::add_at(MachineIntegerType::UInt32, tag, sigma_x.clone()),
                OldMachineTerm::uint32_constant(2000),
            ),
            true,
        );
        let observed = |ty, term: &OldMachineTerm| {
            IntegerTerm::from_machine(ty, term.clone()).expect("a symbolic observation")
        };
        for equality in [
            Proposition::condition_is(
                StoredConditionTerm::uint32_equal(sigma_x.clone(), x.clone()),
                true,
            ),
            Proposition::condition_is(
                StoredConditionTerm::uint32_equal(x.clone(), sigma_x.clone()),
                true,
            ),
            equality(x.clone(), sigma_x.clone()),
            integer_equality(
                observed(MachineIntegerType::UInt32, &sigma_x),
                observed(MachineIntegerType::Int32, &x),
            ),
        ] {
            assert!(!equality_rewrite_applies(&goal, &equality), "{equality:?}");
            assert_eq!(
                rewrite_with_admitted_equality(&goal, &equality).ok(),
                Some(goal.clone()),
                "{equality:?}"
            );
        }
    }

    #[test]
    fn integer_rewrite_presentation_accepts_only_the_same_normalized_claim() {
        let index = OldMachineTerm::var(Variable(9901));
        let value = IntegerTerm::from_machine(
            MachineIntegerType::UInt64,
            OldMachineTerm::var(Variable(9902)),
        )
        .unwrap();
        let other = IntegerTerm::from_machine(
            MachineIntegerType::UInt64,
            OldMachineTerm::var(Variable(9903)),
        )
        .unwrap();
        let observed = IntegerTerm::from_machine(MachineIntegerType::Int32, index.clone()).unwrap();
        let rhs = IntegerTerm::add(
            IntegerTerm::constant_i64(1),
            IntegerTerm::multiply(IntegerTerm::constant_i64(255), observed),
        );
        let goal = Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::LessEqual
                .written(value.clone().into(), rhs.into()),
            true,
        );
        let cited = equality(index, OldMachineTerm::constant(16));
        let facts = PureFactStore::default().with_fact(cited.clone());
        let mut rewrite = facts.check_equality_rewrite(&goal, &cited).unwrap();
        let raw = rewrite.proposition().clone();
        let folded = Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::LessEqual
                .written(value.clone().into(), IntegerTerm::constant_i64(4081).into()),
            true,
        );
        assert_ne!(
            raw, folded,
            "substitution retains constant-expression structure"
        );
        let wrong_bound = Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::LessEqual
                .written(value.clone().into(), IntegerTerm::constant_i64(4082).into()),
            true,
        );
        let wrong_atom = Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::LessEqual
                .written(other.into(), IntegerTerm::constant_i64(4081).into()),
            true,
        );
        let wrong_relation = Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::Equal
                .written(value.into(), IntegerTerm::constant_i64(4081).into()),
            true,
        );
        for forged in [wrong_bound, wrong_atom, wrong_relation] {
            assert!(!rewrite.try_present_as(&forged));
            assert_eq!(rewrite.proposition(), &raw);
        }
        assert!(rewrite.try_present_as(&folded));
        // An observation compared with a constant takes its one form.
        assert_eq!(
            rewrite.proposition(),
            &crate::kernel::assumptions::canonical_observation_form(&folded)
        );
    }

    #[test]
    fn native_equality_rewrite_retains_folded_literal_widening() {
        let source = OldMachineTerm::constant(u32::MAX);
        let replacement = OldMachineTerm::var(Variable(193_024));
        let value = OldMachineTerm::var(Variable(193_025));
        let cited = equality(source.clone(), replacement.clone());
        let facts = PureFactStore::default().with_fact(cited.clone());
        for (folded, lifted) in [
            (
                OldMachineTerm::int64_constant(-1),
                OldMachineTerm::int64_from_32(replacement.clone()),
            ),
            (
                OldMachineTerm::int64_constant(i64::from(u32::MAX)),
                OldMachineTerm::int64_from_uint32(replacement.clone()),
            ),
            (
                OldMachineTerm::uint64_constant(u64::MAX),
                OldMachineTerm::uint64_from_int32(replacement.clone()),
            ),
            (
                OldMachineTerm::uint64_constant(u64::from(u32::MAX)),
                OldMachineTerm::uint64_from_32(replacement.clone()),
            ),
        ] {
            let condition = |bound| {
                Proposition::condition_is(
                    crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                        MachineIntegerType::UInt64,
                        CompareRelation::LessThan,
                        [&value, &bound],
                    ),
                    true,
                )
            };
            assert_eq!(
                facts
                    .check_equality_rewrite(&condition(folded), &cited)
                    .unwrap()
                    .proposition(),
                &condition(lifted)
            );
        }
        // These full-width values have the same low bits as the source, but
        // no matching widening of it. The equality grants no substitution.
        for bound in [
            OldMachineTerm::uint64_constant(0x1_ffff_ffff),
            OldMachineTerm::int64_constant(0x1_ffff_ffff),
            OldMachineTerm::int64_constant(-0x1_0000_0001),
        ] {
            let goal = Proposition::condition_is(
                crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                    MachineIntegerType::UInt64,
                    CompareRelation::LessThan,
                    [&value, &bound],
                ),
                true,
            );
            assert!(facts.check_equality_rewrite(&goal, &cited).is_err());
        }
    }

    #[test]
    fn native_equality_rewrite_recovers_unsigned_32_bit_order_bias() {
        let value = OldMachineTerm::var(Variable(193_026));
        let divisor = OldMachineTerm::var(Variable(193_027));
        for source in [65521, 0x8000_0001, u32::MAX] {
            let source = OldMachineTerm::constant(source);
            let cited = equality(source.clone(), divisor.clone());
            let facts = PureFactStore::default().with_fact(cited.clone());
            for make in [
                StoredConditionTerm::unsigned_less_than
                    as fn(OldMachineTerm, OldMachineTerm) -> StoredConditionTerm,
                StoredConditionTerm::unsigned_less_equal,
            ] {
                for truth in [false, true] {
                    let condition = make(value.clone(), source.clone());
                    if condition.producer_view().constant().is_some() {
                        continue; // A fully folded bound contains no operand to rewrite.
                    }
                    let goal = Proposition::condition_is(condition, truth);
                    let expected =
                        Proposition::condition_is(make(value.clone(), divisor.clone()), truth);
                    assert_eq!(
                        facts
                            .check_equality_rewrite(&goal, &cited)
                            .unwrap()
                            .proposition(),
                        &expected
                    );
                    assert!(
                        PureFactStore::default()
                            .check_equality_rewrite(&goal, &cited)
                            .is_err()
                    );
                }
            }
        }
    }

    #[test]
    fn native_read_rewrite_preserves_literal_guards_of_integer_claims() {
        let _session = crate::kernel::VerificationSession::enter();
        let read = OldMachineTerm::read_named(
            ProgramPoint::at(&(intern_memory(SymbolicMemory::new()))),
            Box::new(Address::symbolic(Variable(193_024))),
            LoadKind::Int32,
        );
        let replacement = OldMachineTerm::logical_machine_binary(
            MachineIntegerType::Int32,
            MachineBinaryOp::Add,
            OldMachineTerm::var(Variable(193_025)),
            OldMachineTerm::constant(1),
        );
        let cited = equality(read.clone(), replacement.clone());
        let facts = PureFactStore::default().with_fact(cited.clone());
        for truth in [false, true] {
            let goal = |value| {
                Proposition::Implies(
                    Box::new(Proposition::condition_is(
                        crate::kernel::StoredConditionTerm::constant(truth),
                        true,
                    )),
                    Box::new(Proposition::condition_is(
                        crate::kernel::IntegerComparisonOperator::Equal.written(
                            IntegerTerm::from_machine(MachineIntegerType::Int32, value)
                                .unwrap()
                                .into(),
                            IntegerTerm::constant_i64(17).into(),
                        ),
                        true,
                    )),
                )
            };
            assert_eq!(
                facts
                    .check_equality_rewrite(&goal(read.clone()), &cited)
                    .unwrap()
                    .proposition(),
                &goal(replacement.clone())
            );
        }
        assert!(
            facts
                .check_equality_rewrite(
                    &Proposition::condition_is(
                        crate::kernel::StoredConditionTerm::constant(true),
                        true
                    ),
                    &cited,
                )
                .is_err()
        );
    }

    #[test]
    fn native_equality_rewrite_enters_integer_observation_bounds() {
        let x = OldMachineTerm::var(Variable(193_022));
        let y = OldMachineTerm::var(Variable(193_023));
        let cited = equality(x.clone(), y.clone());
        let observe = |value| IntegerTerm::from_machine(MachineIntegerType::UInt32, value).unwrap();
        use IntegerComparisonOperator as Op;
        for operator in [
            Op::LessThan,
            Op::LessEqual,
            Op::GreaterThan,
            Op::GreaterEqual,
            Op::NotEqual,
        ] {
            let term =
                |value| IntegerTerm::add(observe(value), IntegerTerm::constant_i64(4294967295i64));
            for truth in [false, true] {
                let goal = Proposition::condition_is(
                    operator.written(
                        term(x.clone()).into(),
                        IntegerTerm::constant_i64(8589934590i64).into(),
                    ),
                    truth,
                );
                let expected = Proposition::condition_is(
                    operator.written(
                        term(y.clone()).into(),
                        IntegerTerm::constant_i64(8589934590i64).into(),
                    ),
                    truth,
                );
                let facts = PureFactStore::default().with_fact(cited.clone());
                assert_eq!(
                    facts
                        .check_equality_rewrite(&goal, &cited)
                        .unwrap()
                        .proposition(),
                    &expected
                );
                assert!(
                    PureFactStore::default()
                        .check_equality_rewrite(&goal, &cited)
                        .is_err()
                );
            }
        }
    }

    #[test]
    fn integer_equality_rewrite_checks_exact_authority_direction_and_compound_terms() {
        let x = IntegerTerm::var(Variable(193_001));
        let y = IntegerTerm::var(Variable(193_002));
        let z = IntegerTerm::var(Variable(193_003));
        let source = IntegerTerm::truncating_quotient(x.clone(), z.clone());
        let cited = integer_equality(source.clone(), y.clone());
        let compound = |a| IntegerTerm::add(IntegerTerm::multiply(a, z.clone()), x.clone());
        let goal = integer_equality(compound(source.clone()), z.clone());
        let expected = integer_equality(compound(y.clone()), z.clone());
        let empty = PureFactStore::default();
        assert!(empty.check_equality_rewrite(&goal, &cited).is_err());
        for evidence in [cited.clone(), integer_equality(y.clone(), source.clone())] {
            let facts = empty.with_fact(evidence);
            let mut checked = facts.check_equality_rewrite(&goal, &cited).unwrap();
            assert_eq!(checked.proposition(), &expected);
            assert!(!checked.try_present_as(&integer_equality(compound(y.clone()), x.clone())));
            assert_eq!(checked.proposition(), &expected);
            let reverse = integer_equality(y.clone(), source.clone());
            assert_eq!(
                facts
                    .check_equality_rewrite(&expected, &reverse)
                    .unwrap()
                    .proposition(),
                &goal
            );
            assert!(
                facts
                    .check_equality_rewrite(&integer_equality(x.clone(), z.clone()), &cited)
                    .is_err()
            );
        }
        let false_cited = Proposition::Not(Box::new(cited.clone()));
        assert!(
            empty
                .with_fact(false_cited.clone())
                .check_equality_rewrite(&goal, &false_cited)
                .is_err()
        );
        let mut false_polarity = cited.clone();
        if let Proposition::ConditionIs(_, truth) = &mut false_polarity {
            *truth = false;
        }
        assert!(
            empty
                .with_fact(false_polarity.clone())
                .check_equality_rewrite(&goal, &false_polarity)
                .is_err()
        );
        assert_eq!(
            empty
                .check_equality_rewrite(&goal, &integer_equality(x.clone(), x.clone()))
                .unwrap()
                .proposition(),
            &goal
        );
        // Substitution preserves relation polarity rather than proving its result.
        let negative = Proposition::Not(Box::new(goal));
        assert_eq!(
            empty
                .with_fact(cited.clone())
                .check_equality_rewrite(&negative, &cited)
                .unwrap()
                .proposition(),
            &Proposition::Not(Box::new(expected))
        );
    }

    #[test]
    fn integer_equality_rewrite_preserves_scopes_and_machine_carriers() {
        let x = IntegerTerm::var(Variable(193_011));
        let y = IntegerTerm::var(Variable(193_012));
        let cited = integer_equality(x.clone(), y.clone());
        let facts = PureFactStore::default().with_fact(cited.clone());
        let goal = integer_equality(IntegerTerm::multiply(x.clone(), x.clone()), y.clone());
        // Quantifying `x` binds every occurrence the equality could rewrite.
        let over_x = crate::kernel::quantifiers::test_forall(
            Default::default(),
            Variable(193_011),
            Sort::Integer,
            goal.clone(),
        );
        assert!(facts.check_equality_rewrite(&over_x, &cited).is_err());
        // Quantifying `y` binds `y` as its own bound variable, so rewriting
        // the free `x` to `y` captures nothing.
        let over_y = crate::kernel::quantifiers::test_forall(
            Default::default(),
            Variable(193_012),
            Sort::Integer,
            goal.clone(),
        );
        assert!(facts.check_equality_rewrite(&over_y, &cited).is_ok());
        let unrelated = crate::kernel::quantifiers::test_forall(
            Default::default(),
            Variable(193_013),
            Sort::Integer,
            goal.clone(),
        );
        let expected = crate::kernel::quantifiers::test_forall(
            Default::default(),
            Variable(193_013),
            Sort::Integer,
            integer_equality(IntegerTerm::multiply(y.clone(), y.clone()), y.clone()),
        );
        assert_eq!(
            facts
                .check_equality_rewrite(&unrelated, &cited)
                .unwrap()
                .proposition(),
            &expected
        );
        let fold = IntegerTerm::range_fold(
            IntegerRangeFoldIndex::Integer {
                start: IntegerTerm::constant_i64(0).into(),
                end: IntegerTerm::constant_i64(2).into(),
            },
            IntegerTerm::constant_i64(0),
            Variable(193_012),
            Variable(193_014),
            x.clone(),
        );
        let refused =
            facts.check_equality_rewrite(&integer_equality(fold.clone(), y.clone()), &cited);
        // The fold's accumulator is `y`, which the replacement mentions.
        assert!(
            refused
                .err()
                .unwrap()
                .contains("mentions the fold's accumulator")
        );
        // A fold whose binders the equality does not mention is entered.
        let unrelated_fold = |body: IntegerTerm| {
            IntegerTerm::range_fold(
                IntegerRangeFoldIndex::Integer {
                    start: IntegerTerm::constant_i64(0).into(),
                    end: IntegerTerm::constant_i64(2).into(),
                },
                IntegerTerm::constant_i64(0),
                Variable(193_015),
                Variable(193_016),
                IntegerTerm::add(IntegerTerm::var(Variable(193_015)), body),
            )
        };
        assert_eq!(
            facts
                .check_equality_rewrite(
                    &integer_equality(unrelated_fold(x.clone()), y.clone()),
                    &cited
                )
                .unwrap()
                .proposition(),
            &integer_equality(unrelated_fold(y.clone()), y.clone())
        );
        // A whole fold is still a valid exact occurrence: no binder is entered.
        let fold_cited = integer_equality(fold.clone(), y.clone());
        assert_eq!(
            facts
                .with_fact(fold_cited.clone())
                .check_equality_rewrite(&integer_equality(fold, x.clone()), &fold_cited)
                .unwrap()
                .proposition(),
            &integer_equality(y.clone(), x.clone())
        );
        for destination in [
            MachineIntegerType::Int32,
            MachineIntegerType::Int64,
            MachineIntegerType::Int128,
        ] {
            let cast = |value: IntegerTerm| {
                Term::Bitvector32(
                    OldMachineTerm::IntegerToMachine {
                        value: value.into(),
                        destination,
                    }
                    .into(),
                )
            };
            let native_goal = Proposition::Equal(cast(x.clone()), cast(y.clone()));
            assert_eq!(
                facts
                    .check_equality_rewrite(&native_goal, &cited)
                    .unwrap()
                    .proposition(),
                &Proposition::Equal(cast(y.clone()), cast(y.clone()))
            );
        }
        let application = |value: IntegerTerm| {
            IntegerTerm::PureFunctionApplication(SharedPureApplication::intern(
                "opaque_integer".into(),
                vec![PureFunctionArgument::Integer(value.into())],
            ))
        };
        let application_goal = integer_equality(application(x.clone()), y.clone());
        assert_eq!(
            facts
                .check_equality_rewrite(&application_goal, &cited)
                .unwrap()
                .proposition(),
            &integer_equality(application(y.clone()), y.clone())
        );
        let expanded = IntegerTerm::add(x.clone(), x.clone());
        let self_reference = integer_equality(x.clone(), expanded.clone());
        assert_eq!(
            facts
                .with_fact(self_reference.clone())
                .check_equality_rewrite(&integer_equality(x.clone(), y.clone()), &self_reference)
                .unwrap()
                .proposition(),
            &integer_equality(expanded, y.clone())
        );
        // One bitvector carrier can be observed at several widths and signs.
        // Equalities between its int64 observations grant no cross-type match.
        let observe =
            |ty| IntegerTerm::from_machine(ty, OldMachineTerm::var(Variable(193_015))).unwrap();
        let wide = integer_equality(observe(MachineIntegerType::Int64), y.clone());
        for ty in [
            MachineIntegerType::Int32,
            MachineIntegerType::UInt64,
            MachineIntegerType::Int128,
        ] {
            let wrong_carrier =
                integer_equality(IntegerTerm::multiply(observe(ty), x.clone()), y.clone());
            assert!(
                facts
                    .with_fact(wide.clone())
                    .check_equality_rewrite(&wrong_carrier, &wide)
                    .is_err()
            );
        }
    }

    #[test]
    fn integer_equality_rewrite_keeps_state_identity_and_checks_work_budget() {
        let _session = VerificationSession::enter();
        let pointer = Address::new(
            "integer-rewrite-retained_state".into(),
            AddressOffset::constant(0),
        );
        let before = SymbolicMemory::new().with_block("integer-rewrite-retained_state", 8);
        let after = before
            .clone()
            .store(pointer.clone(), ProgramValue::int64_literal(9));
        let observe = |memory: SymbolicMemory| {
            IntegerTerm::from_machine(
                MachineIntegerType::Int64,
                OldMachineTerm::read_named(
                    ProgramPoint::at(&(crate::kernel::intern_memory(memory))),
                    Box::new(pointer.clone()),
                    LoadKind::Bits64,
                ),
            )
            .unwrap()
        };
        let x = observe(before);
        let changed = observe(after);
        let y = IntegerTerm::var(Variable(193_031));
        let cited = integer_equality(x.clone(), y.clone());
        let facts = PureFactStore::default().with_fact(cited.clone());
        let compound = |a| integer_equality(IntegerTerm::multiply(a, y.clone()), y.clone());
        assert!(
            facts
                .check_equality_rewrite(&compound(changed), &cited)
                .is_err()
        );
        assert_eq!(
            facts
                .check_equality_rewrite(&compound(x.clone()), &cited)
                .unwrap()
                .proposition(),
            &compound(y.clone())
        );
        let limits = crate::instrumentation::TacticWorkLimits {
            simple: 0,
            smart: 0,
            control: 0,
        };
        let result = crate::instrumentation::with_tactic_work_limits(limits, || {
            crate::instrumentation::collect(|| {
                let tactic = crate::instrumentation::TacticEvent {
                    source_tactic_path: None,
                    claim: "Integer equality rewrite".into(),
                    tactic_index: 0,
                    tactic_name: "rewrite".into(),
                    class: "simple".into(),
                    statement_index: 0,
                    source_index: 0,
                };
                crate::instrumentation::emit(
                    crate::instrumentation::VerificationEvent::TacticStarted(tactic.clone()),
                );
                let result = facts.check_equality_rewrite(&compound(x), &cited);
                crate::instrumentation::emit(
                    crate::instrumentation::VerificationEvent::TacticFailed(tactic),
                );
                result.err().unwrap()
            })
            .0
        });
        assert!(result.contains("work budget"), "{result}");
    }

    #[test]
    fn integer_equality_rewrite_preserves_unrelated_native_observation_syntax() {
        let x = IntegerTerm::var(Variable(193_041));
        let y = IntegerTerm::var(Variable(193_042));
        let cited = integer_equality(x.clone(), y.clone());
        let facts = PureFactStore::default().with_fact(cited.clone());
        // These raw native forms are valid opaque observation identities.
        // Congruence must not fold them while rewriting an unrelated Integer.
        let terms = [
            OldMachineTerm::Cast {
                spelling: MachineCastSpelling::Generic,
                value: Box::new(OldMachineTerm::constant(1)),
                from: MachineIntegerType::Int32,
                to: MachineIntegerType::Int64,
            },
            OldMachineTerm::legacy_cast(
                MachineCastSpelling::Int64FromUInt32,
                Box::new(OldMachineTerm::legacy_cast(
                    MachineCastSpelling::UInt32From64,
                    Box::new(OldMachineTerm::uint64_constant(1)),
                )),
            ),
            OldMachineTerm::If {
                condition: crate::kernel::StoredConditionTerm::constant(true),
                then_term: Box::new(OldMachineTerm::int64_constant(1)),
                else_term: Box::new(OldMachineTerm::int64_constant(2)),
            },
        ];
        for term in terms {
            let observed = IntegerTerm::Machine(SharedMachineIntegerTerm::intern(
                MachineIntegerType::Int64,
                OldMachineTerm::written_binary(
                    MachineIntegerType::Int64,
                    MachineBinaryOp::Add,
                    OldMachineTerm::var(Variable(193_043)),
                    term,
                ),
            ));
            let goal = integer_equality(observed.clone(), IntegerTerm::add(x.clone(), x.clone()));
            let expected =
                integer_equality(observed.clone(), IntegerTerm::add(y.clone(), y.clone()));
            assert_eq!(
                facts
                    .check_equality_rewrite(&goal, &cited)
                    .unwrap()
                    .proposition(),
                &expected
            );
            assert!(
                facts
                    .check_equality_rewrite(&integer_equality(observed.clone(), observed), &cited)
                    .is_err()
            );
        }
        // A payload that actually contains the cited Integer still rewrites,
        // while its surrounding native cast remains an exact cast node.
        let cast = |value: IntegerTerm| {
            IntegerTerm::Machine(SharedMachineIntegerTerm::intern(
                MachineIntegerType::Int64,
                OldMachineTerm::Cast {
                    spelling: MachineCastSpelling::Generic,
                    value: Box::new(OldMachineTerm::IntegerToMachine {
                        value: value.into(),
                        destination: MachineIntegerType::Int32,
                    }),
                    from: MachineIntegerType::Int32,
                    to: MachineIntegerType::Int64,
                },
            ))
        };
        assert_eq!(
            facts
                .check_equality_rewrite(&integer_equality(cast(x), y.clone()), &cited)
                .unwrap()
                .proposition(),
            &integer_equality(cast(y.clone()), y)
        );
    }

    #[test]
    fn checked_rewrite_requires_the_cited_equality_in_its_own_context() {
        let x = OldMachineTerm::var(Variable(901));
        let y = OldMachineTerm::var(Variable(902));
        let one = OldMachineTerm::constant(1);
        let cited = equality(x.clone(), y.clone());
        let goal = equality(x.clone(), one.clone());
        let empty = PureFactStore::default();
        let established = empty.with_fact(cited.clone());
        let sibling = empty.with_fact(equality(y.clone(), one.clone()));
        assert!(empty.check_equality_rewrite(&goal, &cited).is_err());
        assert!(sibling.check_equality_rewrite(&goal, &cited).is_err());
        let result = established.check_equality_rewrite(&goal, &cited).unwrap();
        let (obligation, facts) = result.into_obligation((), None::<()>);
        assert_eq!(obligation.proposition(), &equality(y.clone(), one.clone()));
        assert!(facts.materialization_available(&cited));
        let reversed = PureFactStore::from_ordered(&[equality(y.clone(), x)]);
        let (obligation, _) = reversed
            .check_equality_rewrite(&goal, &cited)
            .unwrap()
            .into_obligation((), None::<()>);
        assert_eq!(obligation.proposition(), &equality(y, one));
    }

    #[test]
    fn checked_rewrite_rejects_forged_presentation_without_changing_result() {
        let x = OldMachineTerm::var(Variable(911));
        let y = OldMachineTerm::var(Variable(912));
        let cited = equality(x.clone(), y.clone());
        let facts = PureFactStore::from_ordered(std::slice::from_ref(&cited));
        let goal = equality(x, OldMachineTerm::constant(3));
        let expected = equality(y, OldMachineTerm::constant(3));
        let mut result = facts.check_equality_rewrite(&goal, &cited).unwrap();
        let forged = equality(OldMachineTerm::constant(0), OldMachineTerm::constant(0));
        assert!(!result.try_present_as(&forged));
        assert!(result.try_present_as(&expected));
        let (obligation, retained) = result.into_obligation("display", None::<()>);
        assert_eq!(obligation.proposition(), &expected);
        assert!(retained.shares_premises_with(&facts));
    }

    // Native rewrites keep read identity, including version and width.
    #[test]
    fn compound_read_rewrite_checks_states_kinds_and_operators() {
        let _session = crate::kernel::VerificationSession::enter();
        for wide in [false, true] {
            let pointer = Address::new("compound-rewrite".into(), AddressOffset::constant(0));
            let before = SymbolicMemory::new().with_block("compound-rewrite", 16);
            let after = before.clone().with_block("local:compound-unrelated", 4);
            let changed = after.clone().store(
                pointer.clone(),
                if wide {
                    ProgramValue::uint64_literal(7)
                } else {
                    crate::kernel::test_terms::int32_literal_value(7)
                },
            );
            let kind = if wide {
                LoadKind::Bits64
            } else {
                LoadKind::Int32
            };
            let load = |memory: &SymbolicMemory, pointer: Address, kind| {
                OldMachineTerm::read_named(
                    ProgramPoint::at(&(crate::kernel::intern_memory_ref(memory))),
                    Box::new(pointer),
                    kind,
                )
            };
            let one = if wide {
                OldMachineTerm::uint64_constant(1)
            } else {
                OldMachineTerm::constant(1)
            };
            let mask = |value| {
                if wide {
                    OldMachineTerm::written_binary(
                        MachineIntegerType::UInt64,
                        MachineBinaryOp::BitwiseAnd,
                        value,
                        one.clone(),
                    )
                } else {
                    binary_node!(Int32, BitwiseAnd, value, one.clone())
                }
            };
            let eq = |a, b| {
                Proposition::condition_is(
                    if wide {
                        crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                            MachineIntegerType::Int64,
                            CompareRelation::Equal,
                            [&a, &b],
                        )
                    } else {
                        StoredConditionTerm::int32_equal(a, b)
                    },
                    true,
                )
            };
            let cited = eq(mask(load(&before, pointer.clone(), kind)), one.clone());
            let facts = PureFactStore::from_ordered(std::slice::from_ref(&cited));
            assert!(facts.check_equality_rewrite(&cited, &cited).is_ok());
            let later = eq(mask(load(&changed, pointer.clone(), kind)), one.clone());
            assert!(facts.check_equality_rewrite(&later, &cited).is_err());
            let later_facts = PureFactStore::from_ordered(std::slice::from_ref(&later));
            assert!(later_facts.check_equality_rewrite(&later, &later).is_ok());
            for wrong in [
                mask(load(&changed, pointer.clone(), kind)),
                mask(load(
                    &after,
                    pointer.clone(),
                    if wide {
                        LoadKind::Int32
                    } else {
                        LoadKind::Bits64
                    },
                )),
                mask(load(
                    &after,
                    pointer.with_offset(AddressOffset::constant(8)),
                    kind,
                )),
                if wide {
                    OldMachineTerm::written_binary(
                        MachineIntegerType::UInt64,
                        MachineBinaryOp::BitwiseOr,
                        load(&after, pointer.clone(), kind),
                        one.clone(),
                    )
                } else {
                    binary_node!(
                        Int32,
                        BitwiseOr,
                        load(&after, pointer.clone(), kind),
                        one.clone(),
                    )
                },
            ] {
                assert!(
                    facts
                        .check_equality_rewrite(&eq(wrong, one.clone()), &cited)
                        .is_err()
                );
            }
        }
    }

    /// A chain of `size` exclusive-ors over a read of the 8-byte block
    /// "canonical-scope" in `memory`.
    fn xor_chain_over_a_read(memory: &SymbolicMemory, size: u64) -> OldMachineTerm {
        let pointer = Address::new("canonical-scope".into(), AddressOffset::constant(0));
        let mut term = OldMachineTerm::read_named(
            ProgramPoint::at(&(crate::kernel::intern_memory_ref(memory))),
            Box::new(pointer),
            LoadKind::Bits64,
        );
        for index in 0..size {
            term = OldMachineTerm::written_binary(
                MachineIntegerType::UInt64,
                MachineBinaryOp::BitwiseXor,
                term,
                OldMachineTerm::var(Variable(934_000 + index)),
            );
        }
        term
    }

    /// Inside a scope, canonicalizing a subterm after its parent returns the
    /// form canonicalizing it alone does, and the rewrite that opens the
    /// scope drops it when it returns.
    #[test]
    fn scoped_canonical_forms_are_the_unscoped_forms_and_end_with_the_rewrite() {
        use crate::kernel::memory_history::CanonicalFormScope;
        let _session = crate::kernel::VerificationSession::enter();
        let pointer = Address::new("canonical-scope".into(), AddressOffset::constant(0));
        let before = SymbolicMemory::new().with_block("canonical-scope", 8);
        let after = before.clone().store(
            pointer,
            crate::kernel::wrap_exact_machine_value(
                MachineIntegerType::UInt64,
                OldMachineTerm::var(Variable(935_000)),
            )
            .expect("written UInt64 variable"),
        );
        for memory in [&before, &after] {
            let chain = xor_chain_over_a_read(memory, 6);
            let mut subterms = vec![chain.clone()];
            while let Some((_, left, _)) = subterms.last().unwrap().as_binary() {
                let left = left.clone();
                subterms.push(left);
            }
            let unscoped = subterms
                .iter()
                .map(|term| {
                    crate::kernel::eval::clear_load_canonicalization_caches();
                    crate::kernel::eval::canonical_term(term)
                })
                .collect::<Vec<_>>();
            crate::kernel::eval::clear_load_canonicalization_caches();
            let scope = CanonicalFormScope::enter();
            let scoped = subterms
                .iter()
                .map(crate::kernel::eval::canonical_term)
                .collect::<Vec<_>>();
            drop(scope);
            assert_eq!(scoped, unscoped);
            assert!(!CanonicalFormScope::is_open());
        }
        let eq = |a: OldMachineTerm| {
            Proposition::condition_is(
                crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                    MachineIntegerType::Int64,
                    CompareRelation::Equal,
                    [&a, &OldMachineTerm::uint64_constant(1)],
                ),
                true,
            )
        };
        let cited = eq(xor_chain_over_a_read(&before, 6));
        let facts = PureFactStore::from_ordered(std::slice::from_ref(&cited));
        assert!(
            facts
                .check_equality_rewrite(&eq(xor_chain_over_a_read(&after, 6)), &cited)
                .is_err()
        );
        assert!(!CanonicalFormScope::is_open());
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 2.5s in the parallel gate"]
    fn compound_read_rewrite_work_is_local_to_selected_expressions() {
        let _session = crate::kernel::VerificationSession::enter();
        let pointer = Address::new("compound-rewrite-work".into(), AddressOffset::constant(0));
        let before = SymbolicMemory::new().with_block("compound-rewrite-work", 8);
        let after = before.clone().store(
            pointer.clone(),
            crate::kernel::wrap_exact_machine_value(
                MachineIntegerType::UInt64,
                OldMachineTerm::var(Variable(933_000)),
            )
            .expect("written UInt64 variable"),
        );
        let expression = |memory: &SymbolicMemory, size| {
            let mut term = OldMachineTerm::read_named(
                ProgramPoint::at(&(crate::kernel::intern_memory_ref(memory))),
                Box::new(pointer.clone()),
                LoadKind::Bits64,
            );
            for index in 0..size {
                term = OldMachineTerm::written_binary(
                    MachineIntegerType::UInt64,
                    MachineBinaryOp::BitwiseXor,
                    term,
                    OldMachineTerm::var(Variable(931_000 + index)),
                );
            }
            term
        };
        let eq = |a, b| {
            Proposition::condition_is(
                crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                    MachineIntegerType::Int64,
                    CompareRelation::Equal,
                    [&a, &b],
                ),
                true,
            )
        };
        let mut costs = Vec::new();
        for size in [8, 32, 128] {
            let cited = eq(
                expression(&before, size),
                OldMachineTerm::uint64_constant(1),
            );
            let goal = eq(
                expression(&before, size),
                OldMachineTerm::uint64_constant(1),
            );
            let miss = eq(expression(&after, size), OldMachineTerm::uint64_constant(1));
            let mut context_costs = Vec::new();
            for ambient in [4, 16, 64, 256] {
                let mut facts = PureFactStore::from_ordered(std::slice::from_ref(&cited));
                for i in 0..ambient {
                    let other = OldMachineTerm::var(Variable(930_000 + i));
                    facts = facts.with_fact(equality(other, OldMachineTerm::constant(i as u32)));
                    facts = facts.with_fact(eq(
                        expression(&before, 0),
                        OldMachineTerm::var(Variable(932_000 + i)),
                    ));
                }
                crate::kernel::eval::clear_load_canonicalization_caches();
                let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
                    assert!(facts.check_equality_rewrite(&goal, &cited).is_ok());
                    assert!(facts.check_equality_rewrite(&miss, &cited).is_err());
                });
                context_costs.push(work);
            }
            assert!(
                context_costs
                    .iter()
                    .all(|work| *work <= context_costs[0] + 64),
                "{context_costs:?}"
            );
            costs.push(context_costs[0]);
        }
        eprintln!("compound read rewrite work at 8, 32 and 128 operations: {costs:?}");
        assert!(
            costs.windows(2).all(|pair| pair[1] <= 4 * pair[0]),
            "{costs:?}"
        );
    }

    #[test]
    fn comparison_replay_checks_the_written_machine_choice_without_export() {
        use crate::kernel::{KernelTermExport, KernelType, MachineCastSpelling as Cast};
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int64;
        let flag = KernelTerm::variable(KernelType::Bool, Variable(931_820));
        let value =
            KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(931_821));
        let yes = KernelTerm::machine_cast_shared(
            Cast::Int64From32,
            MachineIntegerType::Int32,
            format,
            value.clone(),
        );
        let no = KernelTerm::machine_cast_shared(
            Cast::Generic,
            MachineIntegerType::Int32,
            format,
            value,
        );
        let choice = KernelTerm::machine_if_shared(format, [flag.clone(), yes.clone(), no.clone()]);
        let wrong = KernelTerm::machine_if_shared(format, [flag, no, yes]);
        let native = KernelTermExport::machine(&choice).unwrap();
        let literal = OldMachineTerm::int64_constant(24);
        let proposition = |operand| {
            Proposition::condition_is(
                StoredConditionTerm::written_machine_comparison(
                    format,
                    CompareRelation::LessEqual,
                    [operand, MachineOperandView::Old(&literal)],
                ),
                true,
            )
        };
        let written = proposition(MachineOperandView::Old(&native));
        let retained = proposition(MachineOperandView::Shared(&choice));
        let other = proposition(MachineOperandView::Shared(&wrong));
        let exports = KernelTermExport::machine_export_count();
        assert!(same_comparison_with_named_store_reads(&written, &retained));
        assert!(same_comparison_with_named_store_reads(&retained, &written));
        assert!(!same_comparison_with_named_store_reads(&written, &other));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn checked_rewrite_presentation_keeps_the_read_identity() {
        let pointer = Address::new("rewrite-presentation".into(), AddressOffset::constant(0));
        // The load is an `int32` one. A stored value answers only for a read
        // of its own width, and a load whose width nobody recorded is taken
        // as the widest scalar access, which no `int32` store supplies.
        let memory = SymbolicMemory::new()
            .with_block("rewrite-presentation", 4)
            .store(
                pointer.clone(),
                crate::kernel::test_terms::int32_literal_value(42),
            );
        let changed = memory.clone().store(
            pointer.clone(),
            crate::kernel::test_terms::int32_literal_value(43),
        );
        let load = |memory| {
            OldMachineTerm::read_named(
                ProgramPoint::at(&(crate::kernel::intern_memory(memory))),
                Box::new(pointer.clone()),
                crate::kernel::LoadKind::Int32,
            )
        };
        let x = OldMachineTerm::var(Variable(931));
        let y = OldMachineTerm::var(Variable(932));
        let cited = equality(x.clone(), y.clone());
        let facts = PureFactStore::from_ordered(std::slice::from_ref(&cited));
        let mut result = facts
            .check_equality_rewrite(&equality(x, load(memory.clone())), &cited)
            .unwrap();
        assert!(!result.try_present_as(&equality(y.clone(), load(changed))));
        assert!(!result.try_present_as(&equality(y.clone(), OldMachineTerm::constant(42))));
        assert!(result.try_present_as(&equality(y.clone(), load(memory.clone()))));
        let (obligation, _) = result.into_obligation((), None::<()>);
        assert_eq!(obligation.proposition(), &equality(y, load(memory)));
    }

    #[test]
    fn equality_rewrite_does_not_capture_or_replace_a_quantifier_binder() {
        fn checked_rewrite(
            goal: &Proposition,
            equality: &Proposition,
            available: &[Proposition],
        ) -> Result<Proposition, String> {
            PureFactStore::from_ordered(available)
                .check_equality_rewrite(goal, equality)
                .map(|checked| checked.proposition)
        }
        let bound = Variable(2_000_000);
        let free = Variable(71);
        let atom = |left, right| {
            Proposition::condition_is(
                crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                    MachineIntegerType::Int32,
                    CompareRelation::Equal,
                    [&left, &right],
                ),
                true,
            )
        };
        let variable = |id| OldMachineTerm::var(id);
        let quantified = |body| {
            crate::kernel::quantifiers::test_forall(
                Default::default(),
                bound,
                Sort::ProgramInt32,
                body,
            )
        };

        let shadowed = atom(variable(bound), OldMachineTerm::constant(0));
        let shadowed_goal = quantified(atom(variable(bound), OldMachineTerm::constant(0)));
        assert!(
            checked_rewrite(&shadowed_goal, &shadowed, std::slice::from_ref(&shadowed),).is_err(),
            "an outer equality cannot replace the bound occurrence"
        );

        // The quantifier binds its own bound variable, never `bound`, so a
        // replacement that mentions `bound` cannot be captured: the rewrite
        // holds and `bound` stays free in it.
        let capturing = atom(variable(free), variable(bound));
        let capturing_goal = quantified(atom(variable(free), OldMachineTerm::constant(0)));
        let rewritten = checked_rewrite(
            &capturing_goal,
            &capturing,
            std::slice::from_ref(&capturing),
        )
        .expect("the replacement's free variable stays free");
        let Proposition::ForAll { var, body, .. } = &rewritten else {
            panic!("the quantifier survives the rewrite");
        };
        assert!(var.is_bound());
        assert!(crate::kernel::proposition_has_free_bitvector_variable(
            body, bound
        ));
        let existential = crate::kernel::quantifiers::test_exists(
            "witness".to_string(),
            bound,
            Sort::ProgramInt32,
            atom(variable(free), OldMachineTerm::constant(0)),
        );
        assert!(
            checked_rewrite(&existential, &capturing, std::slice::from_ref(&capturing),).is_ok(),
            "an existential's binder is not captured either"
        );

        let hidden_capture = atom(
            variable(free),
            OldMachineTerm::ClickFunctionApplication {
                name: "f".to_string(),
                arguments: vec![PureFunctionArgument::Value(crate::kernel::int32(variable(
                    bound,
                )))],
                declared: crate::kernel::DeclaredResultType::int32(),
            },
        );
        assert!(
            checked_rewrite(
                &capturing_goal,
                &hidden_capture,
                std::slice::from_ref(&hidden_capture),
            )
            .is_ok(),
            "a variable inside a pure-function argument stays free"
        );

        let safe = atom(variable(free), OldMachineTerm::constant(0));
        assert_eq!(
            checked_rewrite(&capturing_goal, &safe, std::slice::from_ref(&safe),)
                .expect("an unrelated equality may still rewrite under the binder"),
            quantified(Proposition::condition_is(
                crate::kernel::StoredConditionTerm::constant(true),
                true
            )),
        );
    }

    #[cfg(test)]
    mod scaling_tests {
        include!("../../scaling_tests/kernel/proof/equality_rewrite/tests.rs");
    }
}

#[cfg(test)]
mod wide_range_reader_tests {
    use super::*;
    // Both offset and scalar observation rewrites traverse native bounds
    // without changing their domain or replacing their high bits.
    #[test]
    fn wide_resource_bounds_survive_offset_and_scalar_rewriting() {
        let _session = crate::kernel::VerificationSession::enter();
        let offset = AddressOffset::scaled_int32_node(OldMachineTerm::var(Variable(984_700)), 4);
        let base = Address::new(
            crate::kernel::AddressBase::Symbolic(Variable(984_701)),
            offset.clone(),
        );
        let wide = MemoryRange::new_wide(
            base,
            OldMachineTerm::uint64_constant(0),
            OldMachineTerm::uint64_constant(1 << 33),
            4,
        );
        let goal = Proposition::ResourceContains {
            parent: Box::new(Resource::Memory(wide.clone())),
            child: Box::new(Resource::Memory(wide.clone())),
        };
        let equality = Proposition::condition_is(
            StoredConditionTerm::written_offset_equal(&offset, &AddressOffset::constant(0)),
            true,
        );
        let rewritten = rewrite_atomic_proposition_by_exact_equality(&goal, &equality).unwrap();
        let (_, range) = rewritten.memory_containment().unwrap();
        assert_eq!(range.kind(), crate::kernel::RangeIndexKind::UInt64);
        assert_eq!(range.bound_terms(), wide.bound_terms());
        let scalar_eq = Proposition::condition_is(
            StoredConditionTerm::int32_equal(OldMachineTerm::var(Variable(984_700)), 0u32.into()),
            true,
        );
        let rewritten = rewrite_atomic_proposition_by_exact_equality(&goal, &scalar_eq).unwrap();
        let (_, range) = rewritten.memory_containment().unwrap();
        assert_eq!(range.kind(), wide.kind());
        assert_eq!(range.bound_terms(), wide.bound_terms());
        assert_eq!(range.base().offset.as_const(), Some(0));
    }
}

#[cfg(test)]
mod wide_bound_equality_reader_tests {
    use super::*;

    #[test]
    fn wide_range_bound_substitution_requires_full_width_equality() {
        let _session = crate::kernel::VerificationSession::enter();
        let end = OldMachineTerm::var(Variable(985_900));
        let wide = MemoryRange::new_wide(
            Address::symbolic(Variable(985_901)),
            OldMachineTerm::uint64_constant(0),
            end.clone(),
            1,
        );
        let goal = Proposition::ResourceContains {
            parent: Box::new(Resource::Memory(wide.clone())),
            child: Box::new(Resource::Memory(wide.clone())),
        };
        // Equality of a low word cannot turn a full native endpoint into zero.
        let narrow = Proposition::condition_is(
            crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                MachineIntegerType::Int32,
                CompareRelation::Equal,
                [&end, &0u32.into()],
            ),
            true,
        );
        assert!(rewrite_atomic_proposition_by_exact_equality(&goal, &narrow).is_err());
        let high = OldMachineTerm::uint64_constant(1 << 33);
        let full =
            Proposition::condition_is(StoredConditionTerm::uint64_equal(end, high.clone()), true);
        let rewritten = rewrite_atomic_proposition_by_exact_equality(&goal, &full).unwrap();
        let (_, range) = rewritten.memory_containment().unwrap();
        assert_eq!(range.kind(), wide.kind());
        assert_eq!(range.bound_terms().1, &high);
    }
}

#[cfg(test)]
mod numeric_address_annotation_tests {
    use super::*;

    fn check(p: Address, q: Address) {
        let class = crate::kernel::effective_type::CAccessClass::Struct(
            crate::kernel::effective_type::CStructClass::opaque("node"),
        );
        let observed = |pointer: &Address| {
            OldMachineTerm::object_pointer_address(pointer.clone(), Some(class.clone()))
        };
        let equality = Proposition::condition_is(
            StoredConditionTerm::uint64_equal(observed(&p), observed(&q)),
            true,
        );
        let mask = |pointer: &Address| {
            Proposition::condition_is(
                StoredConditionTerm::uint64_equal(
                    OldMachineTerm::uint64_bitwise_and(
                        observed(pointer),
                        OldMachineTerm::uint64_constant(1),
                    ),
                    OldMachineTerm::uint64_constant(0),
                ),
                true,
            )
        };
        let goal = mask(&p);
        let expected = mask(&q);
        let facts = PureFactStore::from_ordered(std::slice::from_ref(&equality));
        let checked = facts.check_equality_rewrite(&goal, &equality).unwrap();
        assert_eq!(checked.proposition(), &expected);
        assert_eq!(
            rewrite_proposition_by_exact_equality(
                &goal,
                &equality,
                std::slice::from_ref(&equality)
            )
            .unwrap(),
            expected
        );
        let nested = Proposition::condition_is(
            StoredConditionTerm::uint64_equal(
                observed(&p),
                OldMachineTerm::uint64_add(
                    observed(&q),
                    OldMachineTerm::uint64_bitwise_and(
                        observed(&p),
                        OldMachineTerm::uint64_constant(1),
                    ),
                ),
            ),
            true,
        );
        let masked = mask(&p);
        let mask_facts = PureFactStore::from_ordered(std::slice::from_ref(&masked));
        assert_eq!(
            mask_facts
                .check_equality_rewrite(&nested, &masked)
                .unwrap()
                .proposition(),
            &equality,
        );
        let left = Pointer::new(p.clone(), ProgramType::Int32Pointer)
            .with_bounds(Some(SubobjectBounds::constant(p, 4)));
        for width in [4, 8] {
            let right = Pointer::new(q.clone(), ProgramType::Int32Pointer)
                .with_bounds(Some(SubobjectBounds::constant(q.clone(), width)));
            assert!(!facts.assumptions().pointer_provenance_match(&left, &right));
        }
    }
    #[test]
    fn address_equality_rewrites_canonical_alignment_masks_without_pointer_authority() {
        let _session = VerificationSession::enter();
        let p = Address::symbolic(Variable(998_821));
        let q = Address::symbolic(Variable(998_822));
        let format = MachineIntegerType::UInt64;
        let left = KernelTerm::rewritten_integer_address(format, &p, None);
        let right = KernelTerm::rewritten_integer_address(format, &q, None);
        let native = OldMachineTerm::IntegerAddress(
            Box::new(p.clone()),
            crate::kernel::primitives::AddressObjectClass::NONE,
        );
        let left_view = MachineOperandView::Shared(&left);
        assert!(left_view.is_written_integer_address());
        assert!(same_address_observation(
            left_view,
            MachineOperandView::Old(&native)
        ));
        assert!(!same_address_observation(
            left_view,
            MachineOperandView::Shared(&right)
        ));
        assert!(!left.has_cached_machine_leaf());
        assert!(!right.has_cached_machine_leaf());
        check(p, q);
        check(
            Address::from_integer_address(OldMachineTerm::var(Variable(998_823)))
                .expect("numeric test address"),
            Address::from_integer_address(OldMachineTerm::var(Variable(998_824)))
                .expect("numeric test address"),
        );
    }
}

#[cfg(test)]
mod numeric_pointer_rewrite_tests {
    use super::*;

    #[test]
    fn unsigned_word_equality_rewrites_a_pointer_goal() {
        let _session = VerificationSession::enter();
        let source = OldMachineTerm::var(Variable(998_830));
        let replacement = OldMachineTerm::var(Variable(998_831));
        let masked = |word| {
            Address::from_integer_address(OldMachineTerm::uint64_bitwise_and(
                word,
                OldMachineTerm::uint64_constant(!3),
            ))
            .expect("numeric test address")
        };
        let left = Pointer::new(masked(source.clone()), ProgramType::Int32Pointer)
            .with_provenance(Address::symbolic(Variable(998_833)));
        let right = Pointer::new(
            Address::symbolic(Variable(998_832)),
            ProgramType::Int32Pointer,
        );
        let goal = Proposition::condition_is(
            StoredConditionTerm::written_pointer_equal(&left, &right),
            false,
        );
        let equality = Proposition::condition_is(
            StoredConditionTerm::uint64_equal(source, replacement.clone()),
            true,
        );
        let rewritten = rewrite_atomic_proposition_by_exact_equality(&goal, &equality).unwrap();
        let ([actual, other], false) = rewritten.written_pointer_equality().unwrap() else {
            panic!("the pointer goal must keep its false polarity");
        };
        assert_eq!(actual.address(), &masked(replacement));
        assert_eq!(actual.provenance(), left.provenance());
        assert_eq!(other, right);
    }
}

#[cfg(test)]
#[test]
fn float_conversion_equality_rewrite_normalizes_the_rebuilt_conversion() {
    let variable = OldMachineTerm::var(Variable(999952));
    let source = OldMachineTerm::opaque_conversion("c_int32_to_float32", variable.clone());
    assert_eq!(
        rewrite_term(&source, &variable, &OldMachineTerm::constant(1)),
        OldMachineTerm::constant(0x3f800000)
    );
    let ordinary = OldMachineTerm::opaque_conversion("ordinary_call", variable.clone());
    assert_eq!(
        rewrite_term(&ordinary, &variable, &OldMachineTerm::constant(1)),
        OldMachineTerm::PureFunctionApplication {
            name: "ordinary_call".into(),
            arguments: vec![OldMachineTerm::constant(1)]
        }
    );
}
