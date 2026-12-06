use super::*;

use crate::kernel::{CompareRelation, MachineIntegerType, WrittenPointerEquality};
use crate::kernel::{MachineCastSpelling, cast_term};

impl PureFactContext {
    /// Selects exact premises for two terms pinned to the same signed constant.
    /// This query reads the constant-equality index, never the connected facts
    /// of either term. The caller must still check a derivation from the result.
    pub(crate) fn indexed_constant_equality_premises(
        &self,
        proposition: &Proposition,
    ) -> Option<Vec<Proposition>> {
        use crate::kernel::machine_integer::{Relation, comparison::comparison_field_view};
        let Proposition::ConditionIs(condition, value) = proposition else {
            return None;
        };
        let view = comparison_field_view(condition.producer_view(), *value)?;
        if !matches!(
            view.format,
            MachineIntegerType::Int32 | MachineIntegerType::UInt32
        ) || view.relation != Relation::Equal
        {
            return None;
        }
        let pinned = |term: crate::kernel::MachineOperandView<'_>| {
            if solve_reasoning_interrupted() {
                return None;
            }
            if let Some(bits) = term.word32_constant() {
                Some((i64::from(bits as i32), None))
            } else {
                self.indexed_exact_int32_constant_view(term)
                    .map(|(value, source)| (value, Some(*source)))
            }
        };
        let (left_value, left_source) = pinned(view.operands[0].operand_view())?;
        let (right_value, right_source) = pinned(view.operands[1].operand_view())?;
        (left_value == right_value).then(|| left_source.into_iter().chain(right_source).collect())
    }

    pub(super) fn decide_algebraic_equality(
        &self,
        left: &AlgebraicTerm,
        right: &AlgebraicTerm,
    ) -> Option<bool> {
        if self.equality_graph.are_algebraic_equal(left, right) {
            return Some(true);
        }
        // Values known to be constructors of different variants differ.
        if let (Some(left), Some(right)) = (
            self.known_algebraic_constructor(left),
            self.known_algebraic_constructor(right),
        ) && let (
            AlgebraicTermNode::Constructor { variant: left, .. },
            AlgebraicTermNode::Constructor { variant: right, .. },
        ) = (&left.node, &right.node)
            && left != right
        {
            return Some(false);
        }
        self.exact_stored_condition_value(&StoredConditionTerm::algebraic_equal(left, right))
    }
    pub(in crate::kernel) fn direct_bitvector_equality_evidence(
        &self,
        left: &OldMachineTerm,
        right: &OldMachineTerm,
    ) -> Option<DirectBitvectorEqualityEvidence> {
        self.direct_bitvector_equality_evidence_views(
            MachineOperandView::Old(left),
            MachineOperandView::Old(right),
        )
    }

    pub(in crate::kernel) fn direct_bitvector_equality_evidence_views(
        &self,
        left: MachineOperandView<'_>,
        right: MachineOperandView<'_>,
    ) -> Option<DirectBitvectorEqualityEvidence> {
        if let Some(evidence) = self.direct_bitvector_equality_leaf_evidence(left, right) {
            return Some(evidence);
        }
        // Inspect native inputs directly. Retain endpoints only after a
        // cancellation succeeds, rather than importing every failed query.
        let mut current = shared_bitvector_equality_cancellation(left, right)?;
        let mut reductions = Vec::new();
        loop {
            reductions.push(current.clone());
            if let Some(mut evidence) = self.direct_bitvector_equality_leaf_evidence(
                current.0.operand_view(),
                current.1.operand_view(),
            ) {
                for (left, right) in reductions.into_iter().rev() {
                    evidence = DirectBitvectorEqualityEvidence::AdditiveCancellation {
                        left,
                        right,
                        equality: Box::new(evidence),
                    };
                }
                return Some(evidence);
            }
            let reduced = shared_bitvector_equality_cancellation(
                current.0.operand_view(),
                current.1.operand_view(),
            )?;
            if reduced == current {
                return None;
            }
            current = reduced;
        }
    }

    fn direct_bitvector_equality_leaf_evidence(
        &self,
        left: MachineOperandView<'_>,
        right: MachineOperandView<'_>,
    ) -> Option<DirectBitvectorEqualityEvidence> {
        if let Some(((left_value, left), (_right_value, right))) = self
            .signed_constant_evidence_view(left)
            .zip(self.signed_constant_evidence_view(right))
            .filter(|((left, _), (right, _))| left == right)
        {
            return Some(DirectBitvectorEqualityEvidence::EqualSignedConstants {
                value: left_value,
                left,
                right,
            });
        }
        let less_equal = Proposition::condition_is(
            crate::kernel::machine_integer::comparison::condition_for_operand_views(
                MachineIntegerType::Int32,
                CompareRelation::LessEqual,
                [left, right],
            ),
            true,
        );
        let not_less_than = Proposition::condition_is(
            crate::kernel::machine_integer::comparison::condition_for_operand_views(
                MachineIntegerType::Int32,
                CompareRelation::LessThan,
                [left, right],
            ),
            false,
        );
        if self.contains_assumed_exact(&less_equal) && self.contains_assumed_exact(&not_less_than) {
            return Some(DirectBitvectorEqualityEvidence::LeAndNotLt(Box::new(
                Int32LeAndNotLtEqualityEvidence {
                    less_equal,
                    not_less_than,
                },
            )));
        }
        let greater_equal = Proposition::condition_is(
            crate::kernel::machine_integer::comparison::condition_for_operand_views(
                MachineIntegerType::Int32,
                CompareRelation::GreaterEqual,
                [left, right],
            ),
            true,
        );
        let not_greater_than = Proposition::condition_is(
            crate::kernel::machine_integer::comparison::condition_for_operand_views(
                MachineIntegerType::Int32,
                CompareRelation::GreaterThan,
                [left, right],
            ),
            false,
        );
        (self.contains_assumed_exact(&greater_equal)
            && self.contains_assumed_exact(&not_greater_than))
        .then_some(DirectBitvectorEqualityEvidence::GeAndNotGt(Box::new(
            Int32GeAndNotGtEqualityEvidence {
                greater_equal,
                not_greater_than,
            },
        )))
    }

    fn indexed_exact_int32_constant(
        &self,
        term: &OldMachineTerm,
    ) -> Option<(i64, Box<Proposition>)> {
        self.indexed_exact_int32_constant_view(crate::kernel::MachineOperandView::Old(term))
    }

    pub(super) fn indexed_exact_int32_constant_view(
        &self,
        term: crate::kernel::MachineOperandView<'_>,
    ) -> Option<(i64, Box<Proposition>)> {
        let (condition, truth) = self.checked_scalar_facts.literal_equality(term)?;
        let source = Proposition::condition_is(condition.clone(), *truth);
        let value = SignedConstantEvidence::exact_equality_value_view(term, &source)?;
        Some((value, Box::new(source)))
    }

    fn signed_constant_evidence(
        &self,
        term: &OldMachineTerm,
    ) -> Option<(i64, SignedConstantEvidence)> {
        self.signed_constant_evidence_view(MachineOperandView::Old(term))
    }

    fn signed_constant_evidence_view(
        &self,
        term: MachineOperandView<'_>,
    ) -> Option<(i64, SignedConstantEvidence)> {
        if let Some(value) = term.word32_constant().map(|n| i64::from(n as i32)) {
            return Some((value, SignedConstantEvidence::Constant));
        }
        if let Some((value, source)) = self.indexed_exact_int32_constant_view(term) {
            return Some((value, SignedConstantEvidence::ExactEquality(source)));
        }
        let variable = *term.variable()?;
        let mut lower: Option<(i64, IndexedSignedOrderBoundEvidence)> = None;
        let mut upper: Option<(i64, IndexedSignedOrderBoundEvidence)> = None;
        for source in self
            .checked_order_bounds
            .constant_evidence_sources(&OldMachineTerm::var(variable))
            .into_iter()
            .flatten()
        {
            let Proposition::ConditionIs(condition, value) = &source else {
                continue;
            };
            let view =
                order_view_at_format(condition.producer_view(), *value, MachineIntegerType::Int32)?;
            let strict = view.relation == crate::kernel::machine_integer::Relation::Less;
            let [left, right] = view
                .operands
                .each_ref()
                .map(|operand| operand.operand_view());
            let (other, forward) = if left.variable() == Some(&variable) {
                (right, true)
            } else if right.variable() == Some(&variable) {
                (left, false)
            } else {
                continue;
            };
            let pinned = self.indexed_exact_int32_constant_view(other);
            let other_value = other
                .word32_constant()
                .map(|bits| i64::from(bits as i32))
                .or_else(|| pinned.as_ref().map(|(value, _)| *value));
            let evidence = IndexedSignedOrderBoundEvidence {
                other_equality: pinned.map(|(_, source)| source),
                forward,
                source: Box::new(source),
            };
            if !forward
                && let Some(bound) = other_value
                && let Some(bound) = if strict {
                    bound.checked_add(1)
                } else {
                    Some(bound)
                }
                && lower.as_ref().is_none_or(|(current, _)| bound > *current)
            {
                lower = Some((bound, evidence.clone()));
            }
            if forward
                && let Some(bound) = other_value
                && let Some(bound) = if strict {
                    bound.checked_sub(1)
                } else {
                    Some(bound)
                }
                && upper.as_ref().is_none_or(|(current, _)| bound < *current)
            {
                upper = Some((bound, evidence));
            }
        }
        let ((lower_value, lower), (upper_value, upper)) = lower.zip(upper)?;
        (lower_value == upper_value).then_some((
            lower_value,
            SignedConstantEvidence::SingletonBounds {
                variable,
                lower,
                upper,
            },
        ))
    }

    pub(crate) fn singleton_constant_equality_evidence(
        &self,
        variable: Variable,
    ) -> Option<(i64, DirectBitvectorEqualityEvidence)> {
        let term = OldMachineTerm::var(variable);
        let (value, variable_evidence) = self.signed_constant_evidence(&term)?;
        Some((
            value,
            DirectBitvectorEqualityEvidence::EqualSignedConstants {
                value,
                left: variable_evidence,
                right: SignedConstantEvidence::Constant,
            },
        ))
    }

    /// Decides a condition against this fact set, memoizing results by the
    /// fact set's content identity.
    ///
    /// A `Some` answer is evidence found in the facts and stays valid no
    /// matter how the search was pruned. A `None` computed under an ambient
    /// interruption (verification limits or exact cycle cuts — see
    /// [`note_incomplete_reasoning`]) is path-dependent and is not cached.
    ///
    /// One outermost decision, with every decision nested in it, spends at
    /// most [`crate::instrumentation::DECISION_FUEL_LIMIT`] units; past that it ends undecided
    /// (`docs/internals/verification-efficiency.md`).
    pub(crate) fn decide(&self, condition: &StoredConditionTerm) -> Option<bool> {
        self.decide_boolean_operand(condition.operand_view())
    }

    pub(super) fn decide_unrecorded(&self, condition: BooleanOperandView<'_>) -> Option<bool> {
        if solve_reasoning_interrupted() {
            return None;
        }
        // The difference graph is read first: what it decides follows from
        // these facts, including a fact it showed implied and so was never
        // added (`docs/internals/verification-efficiency.md`). Only a graph already built
        // is read, so a context that withdrew a fact does not rebuild one.
        if let Some(graph) = self.difference_graph.built()
            && let Some(value) = graph.decide_stored(&condition.stored_field())
        {
            return Some(value);
        }
        if let Some((format, op, operands)) = condition.overflow() {
            let written = operands.map(MachineOperandView::written_predicate_operand);
            let operands = written.each_ref().map(|operand| operand.as_ref());
            return self.memoized_condition_decision(
                ConditionDecisionKey::Overflow(format, op, operands.map(NumericWordKey::written)),
                None,
                || {
                    let input = condition.stored_field();
                    self.decide_overflow_as_written(&input, format, op, operands)
                        .or_else(|| {
                            let resolved = condition_after_read(&input)?;
                            if resolved.matches_written_field(&input) {
                                return None;
                            }
                            self.decide_after_read(&resolved)
                        })
                },
            );
        }
        if condition.is_value_predicate() {
            let field = condition.stored_field();
            let key = ConditionDecisionKey::SharedBoolean(condition.root().id());
            return self.memoized_condition_decision(key, None, || {
                self.decide_value_predicate_as_written(&field).or_else(|| {
                    let resolved = condition_after_read(&field)?;
                    (!resolved.matches_written_field(&field))
                        .then(|| self.decide_after_read(&resolved))
                        .flatten()
                })
            });
        }
        if condition.written_address_operands().is_some()
            || condition.written_offset_operands().is_some()
            || condition.pointer_values().is_some()
        {
            let field = condition.stored_field();
            return self.memoized_condition_decision(
                ConditionDecisionKey::Pointer(field.clone()),
                None,
                || {
                    field
                        .with_written_pointer_equality(|pair| {
                            self.decide_pointer_as_written(&field, pair)
                        })?
                        .or_else(|| {
                            let resolved = condition_after_read(&field)?;
                            if resolved.matches_written_field(&field) {
                                return None;
                            }
                            self.decide_after_read(&resolved)
                        })
                },
            );
        }
        None
    }

    fn memoized_condition_decision(
        &self,
        condition: ConditionDecisionKey,
        comparison_format: Option<MachineIntegerType>,
        read: impl FnOnce() -> Option<bool>,
    ) -> Option<bool> {
        // Resolve the memo identity from an enclosing scope, or establish
        // one when this is the outermost decision. Nested decisions on other
        // fact sets (intrinsic decisions on fresh empty sets) run unmemoized.
        let scope = if inside_condition_decision() {
            None
        } else {
            Some(PureFactContextIdScope::enter(self))
        };
        let memo_id = scope
            .as_ref()
            .map(|scope| scope.id)
            .or_else(|| ambient_assumptions_memo_id(self));
        let Some(memo_id) = memo_id else {
            let _decision_guard = ConditionDecisionGuard::enter_key(&condition, comparison_format)?;
            return read();
        };
        let key = (memo_id, condition);
        if let Some(hit) = DECIDE_MEMO.with(|memo| memo.borrow().get(&key).copied()) {
            return hit;
        }
        let _decision_guard = ConditionDecisionGuard::enter_key(&key.1, comparison_format)?;
        let epoch_before = INCOMPLETE_REASONING_EPOCH.with(Cell::get);
        let result = read();
        if result.is_some() || INCOMPLETE_REASONING_EPOCH.with(Cell::get) == epoch_before {
            DECIDE_MEMO.with(|memo| {
                let mut memo = memo.borrow_mut();
                if memo.len() >= DECIDE_MEMO_LIMIT {
                    memo.clear();
                }
                memo.insert(key, result);
            });
        }
        result
    }

    fn decide_after_read(&self, field: &StoredConditionTerm) -> Option<bool> {
        let view = field.producer_view();
        if let Some(value) = view.constant() {
            return Some(value);
        }
        if let Some((format, op, operands)) = view.overflow() {
            let written = operands.map(MachineOperandView::written_predicate_operand);
            return self.decide_overflow_as_written(
                field,
                format,
                op,
                written.each_ref().map(|operand| operand.as_ref()),
            );
        }
        if let Some((format, relation, operands)) = view.comparison() {
            return self.decide_machine_as_written(view, format, relation, operands);
        }
        if view.is_value_predicate() {
            return self.decide_value_predicate_as_written(field);
        }
        if let Some(result) =
            field.with_written_pointer_equality(|pair| self.decide_pointer_as_written(field, pair))
        {
            return result;
        }
        None
    }

    pub(in crate::kernel) fn known_overflow_as_written(
        &self,
        field: &StoredConditionTerm,
        format: MachineIntegerType,
        op: OverflowOperation,
        [left, right]: [&OldMachineTerm; 2],
    ) -> Option<bool> {
        if let Some(value) = self.exact_overflow_value(format, op, left, right) {
            return Some(value);
        }
        self.overflow_from_written_graph(
            field,
            format,
            op,
            [left, right].map(MachineOperandView::Old),
        )
    }

    pub(super) fn known_selected_overflow(&self, field: &StoredConditionTerm) -> Option<bool> {
        let (format, op, operands) = field.producer_view().overflow()?;
        self.exact_stored_overflow(field, format, op, operands)
            .or_else(|| self.overflow_from_written_graph(field, format, op, operands))
    }

    fn overflow_from_written_graph(
        &self,
        field: &StoredConditionTerm,
        format: MachineIntegerType,
        op: OverflowOperation,
        operands: [MachineOperandView<'_>; 2],
    ) -> Option<bool> {
        let value = [true, false]
            .into_iter()
            .find(|&value| self.knows_overflow_in_equality_graph(format, op, operands, value))?;
        record_implicit_consulted_premises(self, &Proposition::condition_is(field.clone(), value));
        Some(value)
    }

    fn decide_overflow_as_written(
        &self,
        field: &StoredConditionTerm,
        format: MachineIntegerType,
        op: OverflowOperation,
        [left, right]: [&OldMachineTerm; 2],
    ) -> Option<bool> {
        if let Some(value) = self.known_overflow_as_written(field, format, op, [left, right]) {
            return Some(value);
        }
        let operands = [left, right].map(MachineOperandView::Old);
        let [a, b] = [left, right].map(|value| self.simplify_bitvector_under_assumptions(value));
        let simplified = StoredConditionTerm::machine_overflows(format, op, a, b);
        if let Some(value) = simplified.producer_view().constant() {
            return Some(value);
        }
        if !simplified.matches_written_field(field) {
            if let Some(value) = self
                .condition_facts
                .written_overflow_value(format, op, left, right)
                .or_else(|| self.condition_facts.stored_value(&simplified))
            {
                return Some(value);
            }
            let (format, op, reduced) = simplified.producer_view().overflow()?;
            let [a, b] = reduced.map(MachineOperandView::written_predicate_operand);
            return self.exact_overflow_value(format, op, &a, &b).or_else(|| {
                self.decide_overflow_operands(
                    format,
                    op,
                    [a.as_ref(), b.as_ref()].map(MachineOperandView::Old),
                )
            });
        }
        self.exact_overflow_value(format, op, left, right)
            .or_else(|| self.decide_overflow_operands(format, op, operands))
    }

    fn decide_value_predicate_as_written(&self, field: &StoredConditionTerm) -> Option<bool> {
        let view = field.operand_view();
        if let Some([a, b]) = view.written_algebraic_equality() {
            return self.decide_algebraic_equality(a, b);
        }
        let predicate = view.float_predicate()?;
        if let FloatCondition::Comparison {
            operator,
            left,
            right,
        } = predicate
            && let (Some(a), Some(b)) = (left.literal_bits(), right.literal_bits())
        {
            return Some(left.format().compare_bits(a, b, operator));
        }
        if let Some(value) = self
            .exact_stored_condition_value(field)
            .or_else(|| self.decide_reflexive_float_comparison(view))
        {
            return Some(value);
        }
        if let FloatCondition::Classification {
            value: crate::kernel::FloatOperandView::Shared(root),
            ..
        } = predicate
            && matches!(root.node(), crate::kernel::KernelTermNode::Match(_))
            && self.equality_graph.admitted.scalar_evidence_keys.is_empty()
        {
            // The written scalar simplifier treats matches as opaque once
            // it has ruled out a direct equality to a literal.
            return None;
        }
        let simplified =
            predicate.map_evaluated(|term| self.simplify_bitvector_under_assumptions(term));
        simplified
            .operand_view()
            .constant()
            .or_else(|| self.condition_facts.stored_value(&simplified))
    }

    fn decide_pointer_as_written(
        &self,
        field: &StoredConditionTerm,
        pair: WrittenPointerEquality<'_>,
    ) -> Option<bool> {
        if self.has_numeric_pointer_source(field) {
            return Some(true);
        }
        match pair {
            WrittenPointerEquality::Address([a, b]) if a == b => return Some(true),
            WrittenPointerEquality::Offset([a, b]) if a == b => return Some(true),
            _ => {}
        }
        if let Some(value) = self.known_stored_condition_value(field) {
            return Some(value);
        }
        if let WrittenPointerEquality::Pointer([left, right]) = pair {
            for (cast, other) in [(left, right), (right, left)] {
                if let Some(value) =
                    crate::kernel::spec::pointer_word_cast::checked_value(cast, self)
                    && self.pointer_provenance_match(&value, other)
                    && (self.pointers_known_equal(value.address(), other.address())
                        || self
                            .equality_graph
                            .numeric_pointer_words_equal(value.address(), other.address()))
                {
                    return Some(true);
                }
            }
            // Below, equal addresses decide the equality only for values
            // whose metadata is known equal, which the provenance match
            // includes (`pointer_metadata_known_equal`).
            if self.pointer_provenance_match(left, right)
                && (crate::kernel::reasoning::pointers_proven_equal_for_memory_resolution(
                    left.address(),
                    right.address(),
                    self,
                ) || crate::kernel::memory_history::pointer_read_has_recorded_value(
                    left.address(),
                    right.address(),
                    self,
                ))
            {
                return Some(true);
            }
            let address = self.decide_boolean_operand(
                StoredConditionTerm::address_equal(left.address(), right.address()).producer_view(),
            );
            return match address {
                Some(false) => Some(false),
                Some(true) if self.pointer_provenance_match(left, right) => Some(true),
                _ => None,
            };
        }
        if let WrittenPointerEquality::Address([left, right]) = pair
            && (crate::kernel::memory_history::pointer_read_has_stored_value(left, right, self)
                || crate::kernel::memory_history::pointer_read_has_stored_value(right, left, self))
        {
            return Some(true);
        }
        let view = field.operand_view();
        self.decide_pointer_disequality(view)
            .or_else(|| self.decide_from_order_facts(view))
    }

    fn decide_machine_as_written(
        &self,
        view: BooleanOperandView<'_>,
        format: MachineIntegerType,
        relation: CompareRelation,
        operands: [MachineOperandView<'_>; 2],
    ) -> Option<bool> {
        if operands[0].same_predicate_operand(operands[1]) {
            return Some(relation.holds(0, 0));
        }
        if let Some(value) = self.decide_masked_order(view) {
            return Some(value);
        }
        if let Some(value) = self.decide_widened_sum_bound(view) {
            return Some(value);
        }
        if let Some(value) = self.decide_indexed_greater_equal(view) {
            return Some(value);
        }
        if let Some(value) = self.decide_signed_constant_offset_order(view) {
            return Some(value);
        }
        if let Some(value) = self.decide_shared_conditional_comparison(view) {
            return Some(value);
        }
        if let Some(value) = self.decide_shared_signed_constant_order(view) {
            return Some(value);
        }
        if let Some(value) = self
            .shared_word_checking_form(view)
            .and_then(|read| read.producer_view().reflexive_machine_comparison())
        {
            return Some(value);
        }
        if let Some(value) = self.decide_wide_integer_equality(view) {
            return Some(value);
        }
        if let Some(widened) =
            crate::kernel::machine_integer::comparison::narrow_comparison_as_int32(view)
            && let Some(value) = self.decide_boolean_operand(widened.producer_view())
        {
            return Some(value);
        }
        if let Some(value) = self.decide_uint64_constant_order_bounds(view) {
            return Some(value);
        }
        if let Some(value) = self.decide_small_uint64_index_order(view) {
            return Some(value);
        }
        if let Some(value) = self.decide_wide_order_chain(view) {
            return Some(value);
        }
        if let Some(value) = self.decide_unsigned_order_of_nonnegative_signed(view) {
            return Some(value);
        }
        if let Some(value) = self.decide_by_sign_bit(view) {
            return Some(value);
        }
        if let Some(value) = self.decide_by_sign_cast_division(view) {
            return Some(value);
        }
        if let Some(value) = self.decide_wide_constant_comparison(view) {
            return Some(value);
        }
        // The remaining rules still need native operands. Read them only
        // after the retained rules have had a chance to decide the predicate.
        let written = operands.map(MachineOperandView::written_predicate_operand);
        let [left, right] = written.each_ref().map(|operand| operand.as_ref());
        if let Some(value) =
            self.known_machine_comparison_value(view, format, relation, [left, right])
        {
            return Some(value);
        }
        if let Some(value) = self.decide_exact_signed_constant_order(view) {
            return Some(value);
        }
        if let Some(value) = self.decide_exact_unsigned32_constant_order(view) {
            return Some(value);
        }
        if relation == CompareRelation::Equal {
            match format {
                MachineIntegerType::Int32 | MachineIntegerType::UInt32 => {
                    if let Some(value) =
                        self.decide_byte_equality_from_constant_class([left, right])
                    {
                        return Some(value);
                    }
                    if self.int32_values_known_equal(left, right)
                        || super::super::super::reasoning::bitvector_terms_proven_equal_for_memory_resolution(
                            left, right, self,
                        )
                    {
                        return Some(true);
                    }
                }
                MachineIntegerType::Int64
                    if crate::kernel::memory_history::wide_loads_have_same_canonical_value(
                        left, right,
                    ) =>
                {
                    return Some(true);
                }
                _ => {}
            }
        }
        let simplified = self.shared_word_checking_form(view).unwrap_or_else(|| {
            StoredConditionTerm::machine_compare(
                format,
                relation,
                self.simplify_bitvector_under_assumptions(left),
                self.simplify_bitvector_under_assumptions(right),
            )
        });
        if let Some(value) = simplified.producer_view().constant() {
            return Some(value);
        }
        let direct_value = || {
            self.condition_facts
                .written_comparison_fact(format, relation, left, right)
                .map(|(_, truth)| truth)
        };
        let view_of_simplified = simplified.producer_view();
        let unchanged = simplified.matches_written_field(&view.stored_field());
        if !unchanged {
            if view_of_simplified.comparison().is_some() {
                return self.decide_simplified_machine_comparison(&simplified, direct_value);
            }
            if let Some(written) = simplified.is_pointer_equality().then_some(&simplified) {
                return written
                    .reflexive_value()
                    .or_else(direct_value)
                    .or_else(|| self.condition_facts.get(written).copied())
                    .or_else(|| self.decide_from_overflow_facts(written))
                    .or_else(|| self.decide_from_order_facts(written.operand_view()));
            }
        }
        direct_value()
            .or_else(|| self.exact_machine_comparison_value(view, format, relation, [left, right]))
            .or_else(|| self.decide_positive_decrement(view))
            .or_else(|| {
                self.decide_from_written_machine_order_facts(view, format, relation, [left, right])
            })
    }

    fn decide_simplified_machine_comparison(
        &self,
        simplified: &StoredConditionTerm,
        original_value: impl FnOnce() -> Option<bool>,
    ) -> Option<bool> {
        let view = simplified.producer_view();
        let (format, relation, operands) = view.comparison()?;
        let written = operands.map(MachineOperandView::written_predicate_operand);
        let [left, right] = written.each_ref().map(|operand| operand.as_ref());
        (left == right)
            .then(|| relation.holds(0, 0))
            .or_else(original_value)
            .or_else(|| self.condition_facts.stored_value(simplified))
            .or_else(|| self.exact_machine_comparison_value(view, format, relation, [left, right]))
            .or_else(|| self.decide_positive_decrement(view))
            .or_else(|| {
                self.decide_from_written_machine_order_facts(view, format, relation, [left, right])
            })
    }

    /// Decides a pointer comparison false from what the context already
    /// states about the two pointers themselves: that one is null and the
    /// other is not, or that each holds the first element of one of two
    /// separated memory ranges.
    ///
    /// Both routes are keyed lookups on the pointers in the query, never a
    /// search: null-ness is indexed by the offset term a null test named,
    /// and separation by the pair of anchor offsets. Neither ever answers
    /// `Some(true)`; two pointers may be equal for reasons no index holds.
    pub(in crate::kernel) fn decide_pointer_disequality<'a>(
        &self,
        condition: impl Into<BooleanOperandView<'a>>,
    ) -> Option<bool> {
        let view = condition.into();
        if self.addresses_separated_by_class(view) {
            return Some(false);
        }
        if let Some([a, b]) = view.written_address_operands() {
            self.pointers_distinct_by_nullness(a, b)
                .or_else(|| self.pointers_distinct_by_stated_separation(a, b))
        } else {
            let [a, b] = view.written_offset_operands()?;
            self.offsets_distinct_by_nullness(a, b)
                .or_else(|| self.offsets_distinct_by_stated_separation(a, b))
        }
    }

    /// The explicitly stated separation consequence shared by C conditions
    /// and proof-side known-fact lookup. It only reads the selected anchor
    /// index and records the exact separation premise; it never searches
    /// owned compositions or resolves aliases.
    pub(in crate::kernel) fn stated_pointer_disequality(
        &self,
        view: BooleanOperandView<'_>,
    ) -> Option<bool> {
        if let Some([a, b]) = view.written_address_operands() {
            self.pointers_distinct_by_stated_separation(a, b)
        } else {
            let [a, b] = view.written_offset_operands()?;
            self.offsets_distinct_by_stated_separation(a, b)
        }
    }

    /// Explicit separation uses exactly the comparison's two anchors. Do not
    /// route a missing pointer query through the offset consumer's legacy
    /// composition scan: unrelated ownership is not a candidate for this index.
    fn pointers_distinct_by_stated_separation(
        &self,
        left: &Address,
        right: &Address,
    ) -> Option<bool> {
        if left == right {
            return None;
        }
        if left.base == right.base {
            return self.offsets_distinct_by_stated_separation(&left.offset, &right.offset);
        }
        let key = Self::separated_pointer_key(left.clone(), right.clone());
        let separation = self.separated_anchor_pointers.get(&key)?.iter().next()?;
        record_implicit_consulted_premises(self, separation);
        Some(false)
    }

    fn offsets_distinct_by_stated_separation(
        &self,
        left: &AddressOffset,
        right: &AddressOffset,
    ) -> Option<bool> {
        if left == right {
            return None;
        }
        let key = Self::separated_anchor_key(left.clone(), right.clone());
        let separation = self.separated_anchor_offsets.get(&key)?.iter().next()?;
        record_implicit_consulted_premises(self, separation);
        Some(false)
    }

    fn pointers_distinct_by_nullness(&self, left: &Address, right: &Address) -> Option<bool> {
        let left = self.pointer_nullness(left)?;
        let right = self.pointer_nullness(right)?;
        (left != right).then_some(false)
    }

    /// The spellings exact equalities give one pointer: itself and every
    /// pointer the alias indexes connect it to, through block aliases and
    /// same-block offset aliases alike. Each spelling is paired with the
    /// spelling it was reached from, so the equalities a conclusion rests
    /// on can be taken back through the exact check. Evidence-producing
    /// consumers retain this output-sensitive enumeration; Boolean equality
    /// queries use `pointers_known_equal` instead. Each adjacency is keyed,
    /// and the walk visits only the component reachable from `start`.
    pub(in crate::kernel) fn pointer_equality_component(
        &self,
        start: &Address,
    ) -> Vec<(Address, Option<Address>)> {
        let mut seen = std::collections::BTreeSet::from([start.clone()]);
        let mut reached = vec![(start.clone(), None)];
        let mut frontier = vec![start.clone()];
        while let Some(current) = frontier.pop() {
            let aliases = self
                .exact_pointer_aliases(&current)
                .cloned()
                .chain(self.exact_pointer_offset_aliases(&current))
                .collect::<Vec<_>>();
            for alias in aliases {
                crate::instrumentation::record_deterministic_work(1);
                if seen.insert(alias.clone()) {
                    reached.push((alias.clone(), Some(current.clone())));
                    frontier.push(alias);
                }
            }
        }
        reached
    }

    /// Whether an exact fact settles this pointer's null-ness.
    ///
    /// The null pointer is null intrinsically, and a pointer whose block is
    /// proven distinct from the null block is not null by the same rule that
    /// decides any other block disequality.
    fn pointer_nullness(&self, pointer: &Address) -> Option<bool> {
        let null = Address::null();
        if *pointer == null {
            return Some(true);
        }
        if let Some(value) = self
            .exact_written_pointer_equality_value(WrittenPointerEquality::Address([pointer, &null]))
        {
            return Some(value);
        }
        pointer.blocks_proven_distinct(&null).then_some(false)
    }

    /// Two offsets differ when one names a null pointer of some block and
    /// the other names a non-null pointer of that same block: if the offsets
    /// were equal the two pointers would be one pointer.
    fn offsets_distinct_by_nullness(
        &self,
        left: &AddressOffset,
        right: &AddressOffset,
    ) -> Option<bool> {
        let left_blocks = self.null_pointer_offsets.get(left)?;
        let right_blocks = self.null_pointer_offsets.get(right)?;
        // One entry per block a null test named for this exact offset term,
        // which in practice is the single block the pointer came from.
        for (block, value) in left_blocks.iter() {
            if !right_blocks.contains(&(block.clone(), !*value)) {
                continue;
            }
            // The index only nominates the block. Both premises are then
            // taken through the exact check, so they are recorded exactly
            // and a stale entry can never decide anything on its own.
            let pointer_at = |offset: &AddressOffset| Address::new(block.clone(), offset.clone());
            if self.pointer_nullness(&pointer_at(left)) == Some(*value)
                && self.pointer_nullness(&pointer_at(right)) == Some(!*value)
            {
                return Some(false);
            }
        }
        None
    }

    fn decide_reflexive_float_comparison(&self, condition: BooleanOperandView<'_>) -> Option<bool> {
        let (format, operator, [left, right]) = condition.float_comparison()?;
        let (left, right) = (left.written_operand()?, right.written_operand()?);
        if left != right
            && !super::super::super::reasoning::bitvector_terms_proven_equal_for_memory_resolution(
                left, right, self,
            )
        {
            return None;
        }
        let [finite_left, finite_right] = [left, right]
            .map(|operand| format.classification(operand.clone(), FloatClassification::Finite));
        let left_is_finite = self.decide_boolean_operand(finite_left.producer_view());
        let right_is_finite = self.decide_boolean_operand(finite_right.producer_view());
        if left_is_finite != Some(true) && right_is_finite != Some(true) {
            return None;
        }
        Some(match operator {
            ComparisonOperator::Equal
            | ComparisonOperator::LessEqual
            | ComparisonOperator::GreaterEqual => true,
            ComparisonOperator::NotEqual
            | ComparisonOperator::LessThan
            | ComparisonOperator::GreaterThan => false,
        })
    }

    /// Decide a `Bool` value that is not a comparison
    /// (`design/machine-integers.md`, Stage 5): by its own fact, by its
    /// class in the e-graph (rule L-Eq), or by its parts.
    ///
    /// A conditional is opened here, on demand (rule L-If): a decided
    /// condition selects its branch, and branches decided alike decide it
    /// whatever the condition. An equality is decided by its decided
    /// operands. Each part is decided once, through the memo, so the work
    /// is the value's size; nothing is filed.
    fn decide_bool_parts(&self, view: BooleanOperandView<'_>) -> Option<bool> {
        let structural = if let Some([guard, yes, no]) = view.conditional() {
            match self.decide_boolean_operand(guard) {
                Some(true) => self.decide_boolean_operand(yes),
                Some(false) => self.decide_boolean_operand(no),
                None => {
                    let yes = self.decide_boolean_operand(yes)?;
                    (self.decide_boolean_operand(no)? == yes).then_some(yes)
                }
            }
        } else if let Some([left, right]) = view.equality() {
            Some(self.decide_boolean_operand(left)? == self.decide_boolean_operand(right)?)
        } else {
            None
        };
        structural.or_else(|| self.decide_by_bool_equation_partners(view))
    }

    /// Rule L-Eq read through a `Bool` equality fact: when `a == b` has
    /// truth `t` and `b` is decided, `a` is `b`'s truth if `t` and its
    /// negation otherwise. One lookup of the operand's partners.
    fn decide_by_bool_equation_partners(&self, query: BooleanOperandView<'_>) -> Option<bool> {
        let partners = self
            .bool_equation_partners
            .get_by(|key| query.cmp_written(key.view()))?;
        partners.iter().find_map(|(partner, equal)| {
            let truth = self.decide_boolean_operand(partner.view())?;
            Some(truth == *equal)
        })
    }

    fn decide_wide_integer_equality(&self, condition: BooleanOperandView<'_>) -> Option<bool> {
        if let Some(value) = self.decide_shared_mask_zero(condition, &mut Default::default()) {
            return Some(value);
        }
        // Wide tagged-address reasoning reads the original retained operands.
        if let Some(view) =
            crate::kernel::machine_integer::comparison::native_comparison_view(condition, true)
            && view.format.format().bits() == 64
            && matches!(
                view.relation,
                crate::kernel::machine_integer::Relation::Equal
                    | crate::kernel::machine_integer::Relation::NotEqual
            )
            && let Some(value) = self.decide_uint64_equality_extras_views(
                view.operands[0].operand_view(),
                view.operands[1].operand_view(),
                &mut Default::default(),
            )
        {
            return Some(
                value == (view.relation == crate::kernel::machine_integer::Relation::Equal),
            );
        }
        None
    }

    fn decide_stored_integer_comparison(
        &self,
        field: &StoredConditionTerm,
        view: BooleanOperandView<'_>,
    ) -> Option<bool> {
        use crate::kernel::IntegerComparisonOperator as Op;
        use crate::kernel::machine_integer::{comparison, definedness};
        let (op, [left, right]) = comparison::written_integer_comparison(view)?;
        if let Some(value) = self
            .known_stored_condition_value(field)
            .or_else(|| comparison::closed_condition_value(view))
        {
            return Some(value);
        }
        // A nonoverflowing operation satisfies each endpoint of its range.
        if matches!(op, Op::LessEqual | Op::GreaterEqual)
            && let Some(query) = definedness::overflow_query_of_integer_bound(
                &Proposition::condition_is(field.clone(), true),
                definedness::defined_formats(),
            )
            && self.decide_overflow_query(&query) == Some(false)
        {
            return Some(true);
        }
        self.decide_masked_order(view)
            .or_else(|| self.decide_widened_sum_bound(view))
            .or_else(|| self.decide_indexed_greater_equal(view))
            .or_else(|| super::super::observation_comparisons::constant_observation_value(view))
            .or_else(|| self.difference_graph.built()?.decide_stored(field))
            .or_else(|| self.decide_signed_constant_offset_order(view))
            .or_else(|| self.decide_shared_conditional_comparison(view))
            .or_else(|| self.decide_shared_signed_constant_order(view))
            .or_else(|| self.decide_from_order_facts(view))
            .or_else(|| {
                comparison::structural_native_comparison_view(view, true)?
                    .widened()
                    .and_then(|widened| {
                        self.decide_boolean_operand(widened.integer_condition().producer_view())
                    })
            })
            .or_else(|| self.decide_uint64_constant_order_bounds(view))
            .or_else(|| self.decide_small_uint64_index_order(view))
            .or_else(|| self.decide_wide_order_chain(view))
            .or_else(|| self.decide_unsigned_order_of_nonnegative_signed(view))
            .or_else(|| self.decide_by_sign_bit(view))
            .or_else(|| self.decide_by_sign_cast_division(view))
            .or_else(|| self.decide_wide_integer_equality(view))
            .or_else(|| self.decide_wide_constant_comparison(view))
            .or_else(|| self.decide_exact_signed_constant_order(view))
            .or_else(|| self.decide_exact_unsigned32_constant_order(view))
            .or_else(|| {
                let read = self.shared_word_checking_form(view)?;
                let normalized = read.producer_view();
                if comparison::structural_native_comparison_view(view, true)?
                    .format
                    .format()
                    .bits()
                    == 32
                {
                    // The word32 simplifier checks the reduced order once. Restarting
                    // the whole decision pipeline would also apply mask-range rules
                    // to constants introduced by substitution.
                    if let Some(value) = normalized.reflexive_machine_comparison() {
                        return Some(value);
                    }
                    return comparison::closed_condition_value(normalized)
                        .or_else(|| self.condition_facts.stored_value(&read))
                        .or_else(|| self.decide_from_order_facts(normalized));
                }
                self.decide_boolean_operand(normalized)
            })
            .or_else(|| {
                (op == Op::Equal
                    && crate::kernel::reasoning::integer_range_fold_terms_alpha_equivalent(
                        &left, &right, self,
                    ))
                .then_some(true)
            })
    }

    pub(crate) fn decide_boolean_operand(&self, view: BooleanOperandView<'_>) -> Option<bool> {
        if let Some(value) = view.constant() {
            return Some(value);
        }
        let root = view.root();
        if let Some((format, relation, operands)) = view.comparison() {
            let result = crate::instrumentation::with_decision_fuel(
                crate::instrumentation::DECISION_FUEL_LIMIT,
                || self.decide_machine_comparison(view, format, relation, operands),
            );
            if let Some(value) = result
                && implicit_consulted_premises_capturing()
            {
                record_implicit_consulted_premises(
                    self,
                    &Proposition::condition_is(view.stored_field(), value),
                );
            }
            return result;
        }
        let is_pointer = view.pointer_equality().is_some();
        let is_integer = view.is_integer_comparison();
        let is_overflow = view.overflow().is_some();
        let value_predicate = view.is_value_predicate();
        let result = crate::instrumentation::with_decision_fuel(
            crate::instrumentation::DECISION_FUEL_LIMIT,
            || {
                if is_overflow || is_pointer || value_predicate {
                    return self.decide_unrecorded(view);
                }
                if solve_reasoning_interrupted() {
                    return None;
                }
                self.memoized_condition_decision(
                    ConditionDecisionKey::SharedBoolean(root.id()),
                    None,
                    || {
                        let field = view.stored_field();
                        if is_integer {
                            return self.decide_stored_integer_comparison(&field, view);
                        }
                        if let Some(value) = self.condition_facts.stored_value(&field) {
                            return Some(value);
                        }
                        if let Some(value) = [true, false]
                            .into_iter()
                            .find(|v| self.equality_graph.knows_bool_value(view, *v))
                        {
                            return Some(value);
                        }
                        self.decide_bool_parts(view)
                    },
                )
            },
        );
        if let Some(value) = result
            && implicit_consulted_premises_capturing()
        {
            record_implicit_consulted_premises(
                self,
                &Proposition::condition_is(view.stored_field(), value),
            );
        }
        result
    }

    fn decide_machine_comparison(
        &self,
        view: BooleanOperandView<'_>,
        format: MachineIntegerType,
        relation: CompareRelation,
        operands: [MachineOperandView<'_>; 2],
    ) -> Option<bool> {
        if solve_reasoning_interrupted() {
            return None;
        }
        if let Some(graph) = self.difference_graph.built()
            && let Some(value) = graph.decide_comparison_operands(format, relation, operands)
        {
            return Some(value);
        }
        self.memoized_machine_comparison(view, format, relation, operands)
    }

    fn memoized_machine_comparison(
        &self,
        view: BooleanOperandView<'_>,
        format: MachineIntegerType,
        relation: CompareRelation,
        operands: [MachineOperandView<'_>; 2],
    ) -> Option<bool> {
        let key = ConditionDecisionKey::from_comparison(format, relation, operands);
        self.memoized_condition_decision(key, Some(format), || {
            let field = view.stored_field();
            let decide_written = || {
                if literal_machine_match_operand(format, CompareRelation::Equal, operands)
                    .is_some_and(has_symbolic_machine_match_scrutinee)
                {
                    if operands[0].same_predicate_operand(operands[1]) {
                        return Some(relation.holds(0, 0));
                    }
                    return self.condition_facts.stored_value(&field).or_else(|| {
                        self.decide_symbolic_match_comparison(view, format, relation, operands)
                    });
                }
                self.decide_machine_as_written(view, format, relation, operands)
            };
            decide_written().or_else(|| {
                let resolved = condition_after_read(&field)?;
                if resolved.matches_written_field(&field) {
                    return None;
                }
                self.decide_after_read(&resolved)
            })
        })
    }

    fn decide_symbolic_match_comparison(
        &self,
        view: BooleanOperandView<'_>,
        format: MachineIntegerType,
        relation: CompareRelation,
        operands: [MachineOperandView<'_>; 2],
    ) -> Option<bool> {
        if let Some(value) = self
            .shared_word_checking_form(view)
            .and_then(|read| read.producer_view().constant())
        {
            return Some(value);
        }
        if self.execution_fact_projection.is_empty()
            && self.condition_facts.is_empty()
            && self.resource_compositions.is_empty()
            && relation == CompareRelation::Equal
        {
            return None;
        }
        let known = self.known_stored_condition_value(&view.stored_field());
        if format.format().bits() == 64 {
            return known
                .or_else(|| {
                    (relation == CompareRelation::Equal
                        && self
                            .equality_graph
                            .are_uint64_equal(operands[0], operands[1]))
                    .then_some(true)
                })
                .or_else(|| self.decide_uint64_constant_order_bounds(view));
        }
        known
            .or_else(|| self.decide_exact_signed_constant_order(view))
            .or_else(|| self.decide_exact_unsigned32_constant_order(view))
            .or_else(|| self.decide_match_order_facts(view, format, relation, operands))
    }

    pub(in crate::kernel) fn decide_intrinsically(condition: &StoredConditionTerm) -> Option<bool> {
        Self::intrinsic_context().decide(condition)
    }

    pub(in crate::kernel) fn decide_intrinsic_operand(
        operand: BooleanOperandView<'_>,
    ) -> Option<bool> {
        Self::intrinsic_context().decide_boolean_operand(operand)
    }

    /// [`Self::decide_intrinsic_operand`] with each read kept as written,
    /// as lowering decides ([`with_reads_as_written`]).
    pub(in crate::kernel) fn decide_intrinsic_operand_as_written(
        operand: BooleanOperandView<'_>,
    ) -> Option<bool> {
        with_reads_as_written(|| Self::intrinsic_context().decide_boolean_operand(operand))
    }

    pub(super) fn intrinsic_context() -> std::rc::Rc<Self> {
        // Drop the thread-local borrow before deciding: compound guards can
        // ask another intrinsic question recursively.
        INTRINSIC_CONTEXT.with(|slot| {
            slot.borrow_mut()
                .get_or_insert_with(|| std::rc::Rc::new(Self::new()))
                .clone()
        })
    }

    /// A byte read compared with a constant, decided by the constant its
    /// shared equality class carries. One byte has one name, so
    /// its signed and unsigned reads share that class's evidence in both
    /// directions: `int8(u) == 7` settles `u` to 7 and `u == 200` settles
    /// `int8(u)` to -56 (see `equality_graph::terms::constants`). The queried side must be a
    /// byte read, an unsigned byte load or the signed conversion of one, so
    /// this answers only the byte questions the index was extended for; it
    /// is one memoized class lookup, not a walk over the facts.
    fn decide_byte_equality_from_constant_class(
        &self,
        [left, right]: [&OldMachineTerm; 2],
    ) -> Option<bool> {
        let (term, constant) = match (
            signed_bitvector_constant(left),
            signed_bitvector_constant(right),
        ) {
            (None, Some(constant)) => (left, constant),
            (Some(constant), None) => (right, constant),
            _ => return None,
        };
        let byte = term.signed_byte_operand().unwrap_or(term);
        if !matches!(
            crate::kernel::eval::viewed_as_memory_load(byte),
            Some(OldMachineTerm::MemoryLoad(_, _, LoadKind::UInt8))
        ) {
            return None;
        }
        self.signed_constant_after_equality_normalization(term)
            .map(|known| known == constant)
    }

    /// Decide a signed byte comparison from the exact equality bucket of
    /// its unsigned read. Frozen execution cites that original equality;
    /// exact membership and arbitrary cast operands remain unchanged.
    pub(in crate::kernel) fn decide_signed_byte_equality_from_exact_fact(
        &self,
        condition: &StoredConditionTerm,
    ) -> Option<bool> {
        if condition
            .producer_view()
            .comparison()
            .is_some_and(|(format, relation, operands)| {
                literal_machine_match_operand(format, relation, operands).is_some()
            })
        {
            return None;
        }
        let [left, right] = condition.written_word32_equality_operands()?;
        let (byte, target) = if let Some(byte) = left.signed_byte_operand() {
            (byte, right)
        } else {
            (right.signed_byte_operand()?, left)
        };
        if !matches!(
            crate::kernel::eval::viewed_as_memory_load(byte),
            Some(OldMachineTerm::MemoryLoad(_, _, LoadKind::UInt8))
        ) {
            return None;
        }
        let target = signed_bitvector_constant(target)?;
        let (unsigned, source) = self.indexed_exact_int32_constant(byte)?;
        let unsigned = u8::try_from(unsigned).ok()?;
        let signed = OldMachineTerm::signed_byte(OldMachineTerm::constant(u32::from(unsigned)))
            .as_const()? as i32;
        record_implicit_consulted_premises(self, &source);
        Some(i64::from(signed) == target)
    }

    /// Integer strict and inclusive bounds differ by one. Keep the frozen
    /// bounded term intact and look up only the equivalent recorded bound.
    /// The signed endpoints are handled before incrementing or decrementing.
    pub(super) fn decide_exact_signed_constant_order<'a>(
        &self,
        condition: impl Into<BooleanOperandView<'a>>,
    ) -> Option<bool> {
        self.decide_exact_word_constant_order(condition, MachineIntegerType::Int32)
    }

    /// The same adjacent-bound rule at the unsigned word's endpoints.
    pub(super) fn decide_exact_unsigned32_constant_order<'a>(
        &self,
        condition: impl Into<BooleanOperandView<'a>>,
    ) -> Option<bool> {
        self.decide_exact_word_constant_order(condition, MachineIntegerType::UInt32)
    }

    fn decide_exact_word_constant_order<'a>(
        &self,
        condition: impl Into<BooleanOperandView<'a>>,
        format: MachineIntegerType,
    ) -> Option<bool> {
        use crate::kernel::machine_integer::{
            Relation,
            comparison::{comparison_field_view, condition_for_operand_views},
        };
        let view = comparison_field_view(condition.into(), true)?;
        if view.format != format {
            return None;
        }
        let strict = match view.relation {
            Relation::Less => true,
            Relation::LessEqual => false,
            _ => return None,
        };
        let [left, right] = view
            .operands
            .each_ref()
            .map(|operand| operand.operand_view());
        let (term, bits, greater) = if let Some(bound) = right.word32_constant() {
            (left, bound, false)
        } else {
            (right, left.word32_constant()?, true)
        };
        let (bound, minimum, maximum) = if format == MachineIntegerType::Int32 {
            (
                i64::from(bits as i32),
                i64::from(i32::MIN),
                i64::from(i32::MAX),
            )
        } else {
            (i64::from(bits), 0, i64::from(u32::MAX))
        };
        let shifted = bound + if greater == strict { 1 } else { -1 };
        if shifted < minimum || shifted > maximum {
            return Some(!strict);
        }
        let bound = KernelTerm::machine_word(MachineIntegerType::Int32, u128::from(shifted as u32));
        let relation = match (greater, strict) {
            (true, true) => CompareRelation::GreaterEqual,
            (true, false) => CompareRelation::GreaterThan,
            (false, true) => CompareRelation::LessEqual,
            (false, false) => CompareRelation::LessThan,
        };
        self.known_stored_condition_value(&condition_for_operand_views(
            format,
            relation,
            [term, MachineOperandView::Shared(&bound)],
        ))
    }

    /// Look up a stored guard using exact facts and the equality graph.
    pub(in crate::kernel) fn known_stored_condition_value(
        &self,
        equivalent: &StoredConditionTerm,
    ) -> Option<bool> {
        if let Some(answer) = equivalent.with_written_pointer_equality(|pair| {
            self.exact_written_pointer_equality_value(pair).or_else(|| {
                let value = [true, false]
                    .into_iter()
                    .find(|truth| self.equality_graph.knows_pointer_equation(pair, *truth))?;
                record_implicit_consulted_premises(
                    self,
                    &Proposition::condition_is(equivalent.clone(), value),
                );
                Some(value)
            })
        }) {
            return answer;
        }
        let view = equivalent.producer_view();
        if let Some((op, operands)) =
            crate::kernel::machine_integer::comparison::written_integer_comparison(view)
        {
            return self.exact_written_condition_value(equivalent).or_else(|| {
                let truth = [true, false].into_iter().find(|&truth| {
                    self.equality_graph
                        .knows_integer_comparison(op, operands.each_ref(), truth)
                })?;
                record_implicit_consulted_premises(
                    self,
                    &Proposition::condition_is(equivalent.clone(), truth),
                );
                Some(truth)
            });
        }
        if let Some((format, operation, operands)) = view.overflow() {
            return self.exact_written_condition_value(equivalent).or_else(|| {
                let value = [true, false].into_iter().find(|&value| {
                    self.knows_overflow_in_equality_graph(format, operation, operands, value)
                })?;
                record_implicit_consulted_premises(
                    self,
                    &Proposition::condition_is(equivalent.clone(), value),
                );
                Some(value)
            });
        }
        if let Some((format, relation, operands)) = view.comparison() {
            if literal_machine_match_operand(format, CompareRelation::Equal, operands).is_some() {
                return self
                    .exact_retained_match_comparison(equivalent, format, relation, operands)
                    .or_else(|| {
                        self.known_machine_comparison_graph_value(view, format, relation, operands)
                    });
            }
            let written = operands.map(MachineOperandView::written_predicate_operand);
            return self.known_machine_comparison_value(
                view,
                format,
                relation,
                written.each_ref().map(|operand| operand.as_ref()),
            );
        }
        // Float predicates have exact fact keys. Neither the machine observation
        // index nor the equality graph supplies additional float comparisons.
        if view.float_comparison().is_some() || view.float_classification().is_some() {
            return self.exact_stored_condition_value(equivalent);
        }
        if let Some(sides) = view.written_algebraic_equality() {
            return self.exact_stored_condition_value(equivalent).or_else(|| {
                let value = [true, false]
                    .into_iter()
                    .find(|&value| self.equality_graph.knows_algebraic_condition(sides, value))?;
                record_implicit_consulted_premises(
                    self,
                    &Proposition::condition_is(equivalent.clone(), value),
                );
                Some(value)
            });
        }
        if let Some(written) = equivalent.is_pointer_equality().then_some(equivalent) {
            return self.known_condition_value(written);
        }
        self.exact_stored_condition_value(equivalent).or_else(|| {
            let value = [true, false]
                .into_iter()
                .find(|value| self.equality_graph.knows_bool_value(view, *value))?;
            record_implicit_consulted_premises(
                self,
                &Proposition::condition_is(equivalent.clone(), value),
            );
            Some(value)
        })
    }

    fn known_machine_comparison_value(
        &self,
        view: BooleanOperandView<'_>,
        format: MachineIntegerType,
        relation: CompareRelation,
        operands: [&OldMachineTerm; 2],
    ) -> Option<bool> {
        self.exact_machine_comparison_value(view, format, relation, operands)
            .or_else(|| {
                self.known_machine_comparison_graph_value(
                    view,
                    format,
                    relation,
                    operands.map(MachineOperandView::Old),
                )
            })
    }

    fn known_machine_comparison_graph_value(
        &self,
        view: BooleanOperandView<'_>,
        format: MachineIntegerType,
        relation: CompareRelation,
        operands: [MachineOperandView<'_>; 2],
    ) -> Option<bool> {
        let value = [true, false].into_iter().find(|&value| {
            self.equality_graph
                .knows_machine_comparison(format, relation, operands, value)
        })?;
        record_implicit_consulted_premises(
            self,
            &Proposition::condition_is(view.stored_field(), value),
        );
        Some(value)
    }

    pub(in crate::kernel) fn has_condition_fact(
        &self,
        field: impl Into<StoredConditionTerm>,
        value: bool,
    ) -> bool {
        let field = field.into();
        if let Some(known) = self.exact_written_condition_value(&field) {
            return known == value;
        }
        let view = field.producer_view();
        let overflow = view.overflow();
        let comparison = view.comparison();
        let graph_knows = if let Some((format, operation, operands)) = overflow {
            self.knows_overflow_in_equality_graph(format, operation, operands, value)
        } else if let Some((op, operands)) =
            crate::kernel::machine_integer::comparison::written_integer_comparison(view)
        {
            self.equality_graph
                .knows_integer_comparison(op, operands.each_ref(), value)
        } else if let Some((format, relation, operands)) = comparison {
            self.equality_graph
                .knows_machine_comparison(format, relation, operands, value)
        } else if let Some(condition) = field.is_pointer_equality().then_some(&field) {
            self.equality_graph.knows_condition(condition, value)
        } else {
            self.equality_graph.knows_bool_value(view, value)
        };
        if graph_knows {
            record_implicit_consulted_premises(self, &Proposition::condition_is(field, value));
            return true;
        }
        let key = match overflow {
            Some((format, operation, operands)) => {
                crate::kernel::assumptions::overflow_condition_match_key(
                    format, operation, operands,
                )
            }
            None if let Some((format, relation, operands)) = comparison => {
                crate::kernel::assumptions::machine_comparison_match_key(format, relation, operands)
            }
            None => {
                let written = field.is_pointer_equality().then_some(&field);
                if written.is_none() && !view.is_integer_comparison() {
                    return false;
                }
                written.and_then(crate::kernel::assumptions::condition_match_key)
            }
        };
        // Exact canonical shape, then at most one source per explicitly
        // mentioned variable. Neither equality classes nor crowded buckets
        // are implicit premise lists.
        let matched = key.and_then(|key| self.condition_facts_by_sides.get(&key))
            .filter(|facts| facts.len() == 1)
            .and_then(|facts| facts.iter().next())
            .filter(|(fact, fact_value)| {
                crate::instrumentation::record_deterministic_work(1);
                **fact_value == value && self.stored_condition_matches(&fact.0, view)
            })
            .map(|(fact, fact_value)| Proposition::condition_is(fact.0.clone(), *fact_value))
            .or_else(|| {
                let mut variables = BTreeSet::new();
                let _ = crate::kernel::reasoning::variable_collection::collect_stored_condition_index_variables(
                    &field, &mut variables,
                );
                variables.iter().find_map(|variable| {
                    crate::instrumentation::record_deterministic_work(1);
                    let (fact, fact_value) = self.singleton_condition_variable(*variable)?;
                    (fact_value == value && self.stored_condition_matches(fact, view))
                        .then(|| Proposition::condition_is(fact.clone(), fact_value))
                })
            });
        if let Some(proposition) = matched {
            record_implicit_consulted_premises(self, &proposition);
            true
        } else {
            false
        }
    }

    /// The same scoped fact through the shared condition application index.
    /// Address-origin annotations do not alter a numeric condition's truth.
    pub(in crate::kernel) fn known_condition_value(
        &self,
        condition: &StoredConditionTerm,
    ) -> Option<bool> {
        self.exact_condition_value(condition).or_else(|| {
            let value = [true, false]
                .into_iter()
                .find(|value| self.equality_graph.knows_condition(condition, *value))?;
            record_implicit_consulted_premises(
                self,
                &Proposition::condition_is(condition.clone(), value),
            );
            Some(value)
        })
    }

    /// Look up a stored field using the same equivalent spellings as its native predicate.
    pub(in crate::kernel) fn exact_written_condition_value(
        &self,
        condition: &StoredConditionTerm,
    ) -> Option<bool> {
        if let Some(answer) = condition
            .with_written_pointer_equality(|pair| self.exact_written_pointer_equality_value(pair))
        {
            return answer;
        }
        let view = condition.producer_view();
        if let Some((operator, operands)) =
            crate::kernel::machine_integer::comparison::written_integer_comparison(view)
        {
            return self.exact_stored_condition_value(condition).or_else(|| {
                [true, false].into_iter().find(|truth| {
                    let Some(source) = self.observation_comparisons.integer_source(
                        operator,
                        operands.each_ref(),
                        *truth,
                    ) else {
                        return false;
                    };
                    record_implicit_consulted_premises(self, source);
                    true
                })
            });
        }
        if let Some((format, op, operands)) = view.overflow() {
            return self.exact_stored_overflow(condition, format, op, operands);
        }
        if let Some((format, relation, operands)) = view.comparison()
            && literal_machine_match_operand(format, CompareRelation::Equal, operands).is_some()
        {
            return self.exact_retained_match_comparison(condition, format, relation, operands);
        }
        if let Some((format, relation, operands)) = condition.written_comparison_operands() {
            return self.exact_machine_comparison_value(view, format, relation, operands);
        }
        if view.is_value_predicate() {
            return self.exact_stored_condition_value(condition);
        }
        self.exact_stored_condition_value(condition)
    }

    pub(in crate::kernel) fn exact_stored_condition_value(
        &self,
        condition: &StoredConditionTerm,
    ) -> Option<bool> {
        if let Some(literal) = condition.producer_view().constant() {
            return self.exact_literal_value(literal);
        }
        let value = self.condition_facts.stored_value(condition)?;
        if implicit_consulted_premises_capturing() {
            record_implicit_consulted_premises(
                self,
                &Proposition::condition_is(condition.clone(), value),
            );
        }
        Some(value)
    }

    /// The exact recorded value of `condition` (or of its mirrored form),
    /// recording the fact as a consulted premise when a collection is
    /// active: an exact lookup is a premise like any other.
    pub(in crate::kernel) fn exact_condition_value(
        &self,
        condition: &StoredConditionTerm,
    ) -> Option<bool> {
        self.exact_written_condition_value(condition)
    }

    /// A literal match shares the native comparison buckets. Leave its arms
    /// in storage while selecting the original premise or its equivalent ordering.
    fn exact_retained_match_comparison(
        &self,
        condition: &StoredConditionTerm,
        format: MachineIntegerType,
        relation: CompareRelation,
        operands: [MachineOperandView<'_>; 2],
    ) -> Option<bool> {
        if let Some((source, value)) = self
            .condition_facts
            .retained_comparison_fact(format, relation, operands)
        {
            if implicit_consulted_premises_capturing() {
                record_implicit_consulted_premises(
                    self,
                    &Proposition::condition_is(source.clone(), value),
                );
            }
            return Some(value);
        }
        for truth in [true, false] {
            if let Some(source) = self
                .observation_comparisons
                .source(condition.producer_view(), truth)
            {
                record_implicit_consulted_premises(self, source);
                return Some(truth);
            }
        }
        if format.format().bits() == 64 {
            return None;
        }
        let signed_literal = operands.map(|operand| {
            (format == MachineIntegerType::Int32 || relation == CompareRelation::Equal)
                .then(|| operand.written_word32().map(OldMachineTerm::constant))
                .flatten()
        });
        let [left, right] = std::array::from_fn(|index| {
            signed_literal[index]
                .as_ref()
                .map_or(operands[index], MachineOperandView::Old)
        });
        let read = |format, relation, operands| {
            self.condition_facts
                .retained_comparison_fact(format, relation, operands)
                .map(|(_, value)| value)
        };
        let value = match relation {
            CompareRelation::Equal => read(MachineIntegerType::Int32, relation, [right, left]),
            relation => {
                let (mirrored, converse) = comparison_mirror_and_converse(relation);
                read(format, mirrored, [right, left])
                    .or_else(|| read(format, converse, [left, right]).map(|value| !value))
            }
        }?;
        if implicit_consulted_premises_capturing() {
            record_implicit_consulted_premises(
                self,
                &Proposition::condition_is(condition.clone(), value),
            );
        }
        Some(value)
    }

    /// A written or observed premise retains its admitted spelling.
    fn exact_machine_comparison_value(
        &self,
        view: BooleanOperandView<'_>,
        format: MachineIntegerType,
        relation: CompareRelation,
        [left, right]: [&OldMachineTerm; 2],
    ) -> Option<bool> {
        let value = match self
            .condition_facts
            .written_comparison_fact(format, relation, left, right)
        {
            Some((source, value)) => {
                if implicit_consulted_premises_capturing() {
                    record_implicit_consulted_premises(
                        self,
                        &Proposition::condition_is(source.clone(), value),
                    );
                }
                return Some(value);
            }
            None => {
                for truth in [true, false] {
                    if let Some(source) = self.observation_comparisons.written_machine_source(
                        format,
                        relation,
                        [left, right],
                        truth,
                    ) {
                        record_implicit_consulted_premises(self, source);
                        return Some(truth);
                    }
                }
                self.exact_word_comparison_alternate(format, relation, [left, right])?
            }
        };
        if implicit_consulted_premises_capturing() {
            record_implicit_consulted_premises(
                self,
                &Proposition::condition_is(view.stored_field(), value),
            );
        }
        Some(value)
    }

    pub(in crate::kernel) fn exact_address_equality_value(
        &self,
        left: &Address,
        right: &Address,
    ) -> Option<bool> {
        self.exact_folded_pointer_equality_value(WrittenPointerEquality::Address([left, right]))
    }

    pub(in crate::kernel) fn exact_address_offset_equality_value(
        &self,
        left: &AddressOffset,
        right: &AddressOffset,
    ) -> Option<bool> {
        self.exact_folded_pointer_equality_value(WrittenPointerEquality::Offset([left, right]))
    }

    fn exact_folded_pointer_equality_value(
        &self,
        pair: WrittenPointerEquality<'_>,
    ) -> Option<bool> {
        if let Some(literal) = pair.written_constant() {
            return self.exact_literal_value(literal);
        }
        self.exact_written_pointer_equality_value(pair)
    }

    /// Look up the written equation first, even when its operands would fold.
    fn exact_written_pointer_equality_value(
        &self,
        pair: WrittenPointerEquality<'_>,
    ) -> Option<bool> {
        let value = pair
            .exact_value(&self.condition_facts)
            .or_else(|| pair.reversed_exact_value(&self.condition_facts))?;
        if implicit_consulted_premises_capturing() {
            let condition = pair.stored();
            record_implicit_consulted_premises(self, &Proposition::condition_is(condition, value));
        }
        Some(value)
    }

    fn exact_literal_value(&self, literal: bool) -> Option<bool> {
        if let Some(value) = self.condition_facts.literal_value(literal) {
            if implicit_consulted_premises_capturing() {
                let fact = Proposition::ConditionIs(
                    crate::kernel::StoredConditionTerm::constant(literal),
                    value,
                );
                record_implicit_consulted_premises(self, &fact);
            }
            return Some(value);
        }
        for truth in [true, false] {
            if let Some(source) = self.observation_comparisons.literal_source(literal, truth) {
                record_implicit_consulted_premises(self, source);
                return Some(truth);
            }
        }
        None
    }

    /// Use the literal condition's exact lookup when both signed words fold.
    /// A symbolic sum is looked up with its written operand ordering.
    pub(in crate::kernel) fn exact_signed_add_overflow(
        &self,
        left: &OldMachineTerm,
        right: &OldMachineTerm,
    ) -> Option<bool> {
        let words = [left, right].map(OldMachineTerm::constant32);
        if let [Some(a), Some(b)] = words {
            return self.exact_literal_value((a as i32).overflowing_add(b as i32).1);
        }
        let literals = words.map(|word| word.map(OldMachineTerm::constant));
        self.exact_overflow_value(
            MachineIntegerType::Int32,
            OverflowOperation::Add,
            literals[0].as_ref().unwrap_or(left),
            literals[1].as_ref().unwrap_or(right),
        )
    }

    pub(in crate::kernel) fn exact_overflow_as_written(
        &self,
        field: &StoredConditionTerm,
    ) -> Option<bool> {
        let (format, op, operands) = field.producer_view().overflow()?;
        self.exact_stored_overflow(field, format, op, operands)
    }

    fn exact_stored_overflow(
        &self,
        field: &StoredConditionTerm,
        format: MachineIntegerType,
        op: OverflowOperation,
        operands: [MachineOperandView<'_>; 2],
    ) -> Option<bool> {
        let direct = self.condition_facts.stored_value(field);
        self.exact_overflow_reading(format, op, operands, direct, Some(field))
    }

    fn exact_overflow_value(
        &self,
        format: MachineIntegerType,
        op: OverflowOperation,
        left: &OldMachineTerm,
        right: &OldMachineTerm,
    ) -> Option<bool> {
        let direct = self
            .condition_facts
            .written_overflow_value(format, op, left, right);
        self.exact_overflow_reading(
            format,
            op,
            [left, right].map(MachineOperandView::Old),
            direct,
            None,
        )
    }

    fn exact_overflow_reading(
        &self,
        format: MachineIntegerType,
        op: OverflowOperation,
        operands: [MachineOperandView<'_>; 2],
        direct: Option<bool>,
        written: Option<&StoredConditionTerm>,
    ) -> Option<bool> {
        use crate::kernel::machine_integer::{Operation, definedness, representation};
        let bounds = Operation::from_overflow(op)
            .filter(|_| representation::has_overflow_test(format))
            .and_then(|operation| definedness::bounds_for_operation(format, operation, operands));
        let from_bounds = bounds.as_ref().is_some_and(|bounds| {
            bounds.iter().all(|bound| {
                let Proposition::ConditionIs(condition, true) = bound else {
                    return false;
                };
                Self::decide_intrinsic_operand(condition.producer_view()) == Some(true)
                    || integer_order_spellings(condition).any(|condition| {
                        self.contains_known(&Proposition::condition_is(condition, true))
                    })
            })
        });
        let value = if from_bounds { false } else { direct? };
        if implicit_consulted_premises_capturing() {
            if direct.is_some() {
                let written = written
                    .cloned()
                    .unwrap_or_else(|| StoredConditionTerm::written_overflow(format, op, operands));
                record_implicit_consulted_premises(self, &Proposition::ConditionIs(written, value));
            } else if let Some(bounds) = bounds {
                for bound in bounds {
                    record_implicit_consulted_premises(self, &bound);
                }
            }
        }
        Some(value)
    }

    fn exact_word_comparison_alternate(
        &self,
        format: MachineIntegerType,
        relation: CompareRelation,
        [left, right]: [&OldMachineTerm; 2],
    ) -> Option<bool> {
        if !matches!(
            format,
            MachineIntegerType::Int32 | MachineIntegerType::UInt32
        ) {
            return None;
        }
        if relation == CompareRelation::Equal {
            return self
                .condition_facts
                .signed_word_comparison_fact(CompareRelation::Equal, right, left)
                .map(|(_, value)| value);
        }
        let spelled = |relation, left: &OldMachineTerm, right: &OldMachineTerm| {
            if format == MachineIntegerType::Int32 {
                self.condition_facts
                    .signed_word_comparison_fact(relation, left, right)
            } else {
                self.condition_facts
                    .written_comparison_fact(format, relation, left, right)
            }
            .map(|(_, value)| value)
        };
        let (mirrored, converse) = comparison_mirror_and_converse(relation);
        spelled(mirrored, right, left)
            .or_else(|| spelled(converse, left, right).map(|value| !value))
    }

    #[cfg(test)]
    pub(in crate::kernel) fn decide_bitvector_equality_shallow(
        &self,
        left: &OldMachineTerm,
        right: &OldMachineTerm,
    ) -> Option<bool> {
        self.decide_bitvector_equality_shallow_views(
            MachineOperandView::Old(left),
            MachineOperandView::Old(right),
        )
    }

    pub(in crate::kernel) fn decide_bitvector_equality_shallow_views(
        &self,
        left: MachineOperandView<'_>,
        right: MachineOperandView<'_>,
    ) -> Option<bool> {
        if self.equality_graph.are_int32_equal(left, right) {
            return Some(true);
        }
        if let Some(value) = self.exact_int32_equality_value_views(left, right) {
            return Some(value);
        }
        // Purely structural arithmetic: terms whose affine difference is a
        // constant that is nonzero mod 2^32 are unequal in every model
        // (x + c wraps back to x only when c is a multiple of 2^32). No
        // facts are consulted, so the verdict is identical in smart
        // execution and pinned check.
        if let Some(difference) = affine_bitvector_difference_constant_views(left, right)
            && difference.rem_euclid(1i64 << 32) != 0
        {
            return Some(false);
        }
        match (
            self.equality_graph.direct_scalar_constant(left),
            self.equality_graph.direct_scalar_constant(right),
        ) {
            (Some(left), Some(right)) => Some(left == right),
            _ => None,
        }
    }

    pub(in crate::kernel) fn bitvector_constant_from_direct_equalities(
        &self,
        term: &OldMachineTerm,
    ) -> Option<u32> {
        self.equality_graph
            .direct_scalar_constant(MachineOperandView::Old(term))
    }

    /// Preserve the existing wide constant rules on borrowed operand roots.
    fn decide_wide_constant_comparison<'a>(
        &self,
        condition: impl Into<BooleanOperandView<'a>>,
    ) -> Option<bool> {
        use crate::kernel::machine_integer::{Relation, comparison::comparison_field_view};
        let view = comparison_field_view(condition.into(), true)?;
        if !matches!(
            view.format,
            MachineIntegerType::Int64 | MachineIntegerType::UInt64
        ) {
            return None;
        }
        let [left, right] = view
            .operands
            .each_ref()
            .map(|operand| operand.operand_view());
        let equality = matches!(view.relation, Relation::Equal | Relation::NotEqual);
        let negate = view.relation == Relation::NotEqual;
        if equality {
            let a = self.bitvector64_identity_base_view(left);
            let b = self.bitvector64_identity_base_view(right);
            let same_root = |a, b| match (a, b) {
                (MachineOperandView::Old(a), MachineOperandView::Old(b)) => std::ptr::eq(a, b),
                (MachineOperandView::Shared(a), MachineOperandView::Shared(b)) => a == b,
                _ => false,
            };
            if (!same_root(a, left) || !same_root(b, right))
                && let Some(answer) =
                    self.decide_operand_comparison(MachineIntegerType::Int64, Relation::Equal, a, b)
            {
                return Some(answer != negate);
            }
        }
        let left_constant = self.wide_constant_from_equalities_view(left);
        let right_constant = self.wide_constant_from_equalities_view(right);
        if equality {
            let bounded = match (left_constant, right_constant) {
                (None, Some(value)) => self
                    .int64_interval_view(left)
                    .map(|bounds| (bounds, value as i64)),
                (Some(value), None) => self
                    .int64_interval_view(right)
                    .map(|bounds| (bounds, value as i64)),
                _ => None,
            };
            if bounded.is_some_and(|((lower, upper), value)| value < lower || value > upper) {
                return Some(negate);
            }
        }
        if let (Some(a), Some(b)) = (left_constant, right_constant) {
            let order = if view.format == MachineIntegerType::Int64 {
                (a as i64).cmp(&(b as i64))
            } else {
                a.cmp(&b)
            };
            return Some(match view.relation {
                Relation::Equal => a == b,
                Relation::NotEqual => a != b,
                Relation::Less => order.is_lt(),
                Relation::LessEqual => !order.is_gt(),
            });
        }
        // Replace only an endpoint that was not already a literal. Retain
        // the other operand's DAG handle instead of exporting its subtree.
        let replacement = |term: MachineOperandView<'_>, value: Option<u64>| {
            if term.uint64_constant().is_some() || term.int64_constant().is_some() {
                None
            } else {
                value.map(|value| {
                    if view.format == MachineIntegerType::Int64 && !equality {
                        OldMachineTerm::int64_constant(value as i64)
                    } else {
                        OldMachineTerm::uint64_constant(value)
                    }
                })
            }
        };
        let a = replacement(left, left_constant);
        let b = replacement(right, right_constant);
        if a.is_none() && b.is_none() {
            return None;
        }
        self.decide_operand_comparison(
            view.format,
            view.relation,
            a.as_ref().map(MachineOperandView::Old).unwrap_or(left),
            b.as_ref().map(MachineOperandView::Old).unwrap_or(right),
        )
    }

    /// Build a checking consequence without exporting shared operands. Native
    /// inputs keep their existing native condition and constructor behavior.
    pub(super) fn decide_operand_comparison(
        &self,
        format: MachineIntegerType,
        relation: crate::kernel::machine_integer::Relation,
        left: MachineOperandView<'_>,
        right: MachineOperandView<'_>,
    ) -> Option<bool> {
        use crate::kernel::machine_integer::comparison::{ComparisonOperand, NativeComparisonView};
        if let (MachineOperandView::Old(left), MachineOperandView::Old(right)) = (left, right) {
            let (condition, truth) = crate::kernel::machine_integer::representation::comparison(
                format,
                relation,
                left.clone(),
                right.clone(),
            )?;
            self.decide_boolean_operand(condition.producer_view())
                .map(|answer| answer == truth)
        } else {
            self.decide_boolean_operand(
                NativeComparisonView {
                    format,
                    relation,
                    operands: [left, right]
                        .map(|operand| ComparisonOperand::Observation(operand.retain(format))),
                }
                .integer_condition()
                .operand_view(),
            )
        }
    }

    pub(super) fn has_written_operand_comparison(
        &self,
        format: MachineIntegerType,
        relation: CompareRelation,
        left: MachineOperandView<'_>,
        right: MachineOperandView<'_>,
        truth: bool,
    ) -> bool {
        self.has_condition_fact(
            crate::kernel::machine_integer::comparison::condition_for_operand_views(
                format,
                relation,
                [left, right],
            ),
            truth,
        )
    }

    pub(super) fn decide_written_operand_comparison(
        &self,
        format: MachineIntegerType,
        relation: CompareRelation,
        left: MachineOperandView<'_>,
        right: MachineOperandView<'_>,
    ) -> Option<bool> {
        self.decide_boolean_operand(
            crate::kernel::machine_integer::comparison::condition_for_operand_views(
                format,
                relation,
                [left, right],
            )
            .producer_view(),
        )
    }

    pub(super) fn has_operand_comparison(
        &self,
        format: MachineIntegerType,
        relation: crate::kernel::machine_integer::Relation,
        left: MachineOperandView<'_>,
        right: MachineOperandView<'_>,
    ) -> bool {
        use crate::kernel::machine_integer::comparison::{ComparisonOperand, NativeComparisonView};
        if let (MachineOperandView::Old(left), MachineOperandView::Old(right)) = (left, right) {
            crate::kernel::machine_integer::representation::comparison(
                format,
                relation,
                left.clone(),
                right.clone(),
            )
            .is_some_and(|(condition, truth)| self.has_condition_fact(condition, truth))
        } else {
            let view = NativeComparisonView {
                format,
                relation,
                operands: [left, right]
                    .map(|operand| ComparisonOperand::Observation(operand.retain(format))),
            };
            let Proposition::ConditionIs(condition, truth) = view.integer_proposition() else {
                unreachable!()
            };
            self.has_condition_fact(condition.clone(), truth)
        }
    }

    /// Strip bit-preserving conversions and signed additive identities by
    /// inspecting each root and querying only its selected operand.
    fn bitvector64_identity_base_view<'a>(
        &self,
        mut term: MachineOperandView<'a>,
    ) -> MachineOperandView<'a> {
        loop {
            if let Some((MachineIntegerType::Int64, op, [a, b])) = term.binary() {
                if matches!(op, MachineBinaryOp::Add | MachineBinaryOp::Subtract)
                    && self.wide_constant_from_equalities_view(b) == Some(0)
                {
                    term = a;
                    continue;
                }
                if op == MachineBinaryOp::Add
                    && self.wide_constant_from_equalities_view(a) == Some(0)
                {
                    term = b;
                    continue;
                }
            }
            if let Some((MachineCastSpelling::UInt64FromInt64, _, _, operand)) = term.cast() {
                term = operand;
                continue;
            }
            return term;
        }
    }

    pub(in crate::kernel) fn wide_constant_from_equalities(
        &self,
        term: &OldMachineTerm,
    ) -> Option<u64> {
        self.equality_graph
            .wide_constant(self, MachineOperandView::Old(term))
    }

    pub(in crate::kernel) fn wide_constant_from_equalities_view(
        &self,
        term: MachineOperandView<'_>,
    ) -> Option<u64> {
        self.equality_graph.wide_constant(self, term)
    }

    /// Query wrapping int32 value equality maintained by the trusted graph.
    /// This performs no fact-component walk, arithmetic search, or state
    /// transport. `false` means unknown. Equal residues establish exact byte
    /// offsets only through the separate offset judgment's no-wrap guards.
    pub(in crate::kernel) fn int32_values_known_equal(
        &self,
        left: &OldMachineTerm,
        right: &OldMachineTerm,
    ) -> bool {
        self.int32_values_known_equal_views(
            MachineOperandView::Old(left),
            MachineOperandView::Old(right),
        )
    }

    pub(in crate::kernel) fn int32_values_known_equal_views(
        &self,
        left: MachineOperandView<'_>,
        right: MachineOperandView<'_>,
    ) -> bool {
        self.equality_graph.are_int32_equal(left, right)
    }

    /// The other terms exact equality facts join to `term`: its equality
    /// component in the exact-premise adjacency index, less `term` itself,
    /// in canonical form. This enumerates evidence spellings; Boolean value
    /// equality uses `int32_values_known_equal`. Empty when no fact mentions it.
    ///
    /// Work is the class the search reaches and the edges inside it, never
    /// the whole fact set once the graph is built, so an index keyed by
    /// syntactic endpoints can also look an endpoint up under the spellings
    /// the premises make equal to it.
    pub(in crate::kernel) fn bitvector_equality_class_view(
        &self,
        term: &OldMachineTerm,
    ) -> Vec<SharedMachineIntegerTerm> {
        self.equality_graph
            .scalar_evidence_class_view(MachineOperandView::Old(term))
    }

    /// Retain one deterministic path made only from exact int32 equality
    /// conditions. SymbolicMemory-canonicalized and pointer-offset-derived graph
    /// edges deliberately remain for their own typed evidence kinds.
    pub(in crate::kernel) fn exact_bitvector_equality_path_evidence(
        &self,
        left: &OldMachineTerm,
        right: &OldMachineTerm,
    ) -> Option<Vec<BitvectorEqualityDerivationStep>> {
        self.exact_bitvector_equality_path_evidence_views(
            MachineOperandView::Old(left),
            MachineOperandView::Old(right),
        )
    }

    pub(in crate::kernel) fn exact_bitvector_equality_path_evidence_views(
        &self,
        left: MachineOperandView<'_>,
        right: MachineOperandView<'_>,
    ) -> Option<Vec<BitvectorEqualityDerivationStep>> {
        self.equality_graph.exact_scalar_evidence_path(left, right)
    }

    pub(in crate::kernel) fn pointer_offset_congruence_evidence(
        &self,
        left: &AddressOffset,
        right: &AddressOffset,
    ) -> Option<PointerOffsetCongruenceEvidence> {
        if left == right {
            return Some(PointerOffsetCongruenceEvidence::Exact);
        }
        for (a, b) in [(left, right), (right, left)] {
            let premise =
                Proposition::condition_is(StoredConditionTerm::address_offset_equal(a, b), true);
            if self.contains_assumed_exact(&premise) {
                return Some(PointerOffsetCongruenceEvidence::ExactPremise(Box::new(
                    premise,
                )));
            }
        }
        if let Some(premise) = self
            .equality_graph
            .exact_address_offset_equality_source(left, right)
        {
            return Some(PointerOffsetCongruenceEvidence::ExactPremise(Box::new(
                premise.clone(),
            )));
        }
        if let (Some(left), Some(right)) = (
            super::super::exact_wide_scaled_offset_constant(left, self),
            super::super::exact_wide_scaled_offset_constant(right, self),
        ) && left == right
        {
            return Some(PointerOffsetCongruenceEvidence::WideScaledConstant { value: left });
        }
        if let Some(evidence) = self.pointer_offset_element_index_evidence(left, right) {
            return Some(evidence);
        }
        match (left.view(), right.view()) {
            (OffsetView::Add(left_a, left_b), OffsetView::Add(right_a, right_b)) => {
                if let Some((first, second)) = self
                    .pointer_offset_congruence_evidence(left_a, right_a)
                    .zip(self.pointer_offset_congruence_evidence(left_b, right_b))
                {
                    return Some(PointerOffsetCongruenceEvidence::Add {
                        first: Box::new(first),
                        second: Box::new(second),
                        swapped: false,
                    });
                }

                self.pointer_offset_congruence_evidence(left_a, right_b)
                    .zip(self.pointer_offset_congruence_evidence(left_b, right_a))
                    .map(|(first, second)| PointerOffsetCongruenceEvidence::Add {
                        first: Box::new(first),
                        second: Box::new(second),
                        swapped: true,
                    })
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
            ) if left_width == right_width => self
                .exact_bitvector_equality_path_evidence_views(
                    left.operand_view(),
                    right.operand_view(),
                )
                .map(|path| PointerOffsetCongruenceEvidence::Int32Scaled {
                    byte_width: left_width,
                    path,
                })
                .or_else(|| {
                    self.direct_bitvector_equality_evidence_views(
                        left.operand_view(),
                        right.operand_view(),
                    )
                    .map(|equality| {
                        PointerOffsetCongruenceEvidence::Int32ScaledDerived {
                            byte_width: left_width,
                            equality,
                        }
                    })
                }),
            (
                OffsetView::Int64Scaled {
                    index: left,
                    byte_width: left_width,
                    unsigned: left_unsigned,
                },
                OffsetView::Int64Scaled {
                    index: right,
                    byte_width: right_width,
                    unsigned: right_unsigned,
                },
            ) if left_width == right_width && left_unsigned == right_unsigned => {
                Some(PointerOffsetCongruenceEvidence::Int64Scaled {
                    byte_width: left_width,
                    unsigned: left_unsigned,
                    path: self.exact_bitvector_equality_path_evidence_views(
                        left.operand_view(),
                        right.operand_view(),
                    )?,
                })
            }
            _ => None,
        }
    }

    fn pointer_offset_element_index_evidence(
        &self,
        left: &AddressOffset,
        right: &AddressOffset,
    ) -> Option<PointerOffsetCongruenceEvidence> {
        let byte_width = common_pointer_offset_element_width(left, right)?;
        let (left_index, right_index) = (
            shared_element_index_from_offset(left, byte_width)?,
            shared_element_index_from_offset(right, byte_width)?,
        );
        self.exact_bitvector_equality_path_evidence_views(
            left_index.operand_view(),
            right_index.operand_view(),
        )
        .map(|path| PointerOffsetCongruenceEvidence::ElementIndex { byte_width, path })
        .or_else(|| {
            self.direct_bitvector_equality_evidence_views(
                left_index.operand_view(),
                right_index.operand_view(),
            )
            .map(
                |equality| PointerOffsetCongruenceEvidence::ElementIndexDerived {
                    byte_width,
                    equality,
                },
            )
        })
    }

    pub(in crate::kernel) fn load_address_congruence_evidence(
        &self,
        left: &OldMachineTerm,
        right: &OldMachineTerm,
    ) -> Option<LoadAddressCongruenceEvidence> {
        let left = crate::kernel::eval::scalar_read_observation(MachineOperandView::Old(left))?;
        let right = crate::kernel::eval::scalar_read_observation(MachineOperandView::Old(right))?;
        let (left_point, left_pointer, left_kind) = (left.point, left.pointer, left.kind);
        let (right_point, right_pointer, right_kind) = (right.point, right.pointer, right.kind);
        // Congruence retains the exact state and read kind.
        if left_point != right_point
            || left_kind != right_kind
            || left_pointer.base != right_pointer.base
        {
            return None;
        }
        Some(LoadAddressCongruenceEvidence {
            offset: self
                .pointer_offset_congruence_evidence(&left_pointer.offset, &right_pointer.offset)?,
            left_pointer,
            right_pointer,
        })
    }

    pub(super) fn checking_word32_shared_root(
        &self,
        root: &crate::kernel::KernelTerm,
    ) -> crate::kernel::KernelTerm {
        self.equality_graph.checking_word32_root(root, |child| {
            self.indexed_exact_int32_constant_view(MachineOperandView::Shared(child))
                .map(|(value, _)| value as u32)
        })
    }

    fn shared_word_checking_form(
        &self,
        condition: BooleanOperandView<'_>,
    ) -> Option<StoredConditionTerm> {
        // Preserve written cast roots here, as the native simplifier does.
        // Reading sigma away before substituting a child constant would enable
        // a different subsequent mask-range rule.
        if let Some(view) =
            crate::kernel::machine_integer::comparison::structural_native_comparison_view(
                condition, true,
            )
            && matches!(
                view.format,
                MachineIntegerType::Int32
                    | MachineIntegerType::UInt32
                    | MachineIntegerType::Int64
                    | MachineIntegerType::UInt64
            )
            && matches!(
                view.relation,
                crate::kernel::machine_integer::Relation::Less
                    | crate::kernel::machine_integer::Relation::LessEqual
                    | crate::kernel::machine_integer::Relation::Equal
            )
        {
            let operands = view
                .operands
                .each_ref()
                .map(|operand| match operand.operand_view() {
                    MachineOperandView::Shared(root) => {
                        Some(if view.format.format().bits() == 64 {
                            crate::kernel::proof::term_rewrite::TermRewrite::checking_wide_syntax(
                                root,
                            )
                        } else {
                            self.checking_word32_shared_root(root)
                        })
                    }
                    MachineOperandView::Old(_) => None,
                });
            let changed = operands
                .iter()
                .zip(view.operands.iter())
                .any(|(read, written)| match written.operand_view() {
                    MachineOperandView::Shared(root) => {
                        read.as_ref().is_some_and(|read| read != root)
                    }
                    MachineOperandView::Old(_) => false,
                });
            if changed {
                let normalized =
                    crate::kernel::machine_integer::comparison::condition_for_operand_views(
                        view.format,
                        match view.relation {
                            crate::kernel::machine_integer::Relation::Less => {
                                CompareRelation::LessThan
                            }
                            crate::kernel::machine_integer::Relation::LessEqual => {
                                CompareRelation::LessEqual
                            }
                            crate::kernel::machine_integer::Relation::Equal => {
                                CompareRelation::Equal
                            }
                            crate::kernel::machine_integer::Relation::NotEqual => unreachable!(),
                        },
                        std::array::from_fn(|i| {
                            operands[i]
                                .as_ref()
                                .map(MachineOperandView::Shared)
                                .unwrap_or_else(|| view.operands[i].operand_view())
                        }),
                    );
                return Some(normalized);
            }
        }
        None
    }

    /// Simplify a retained word through its shared root. When the facts leave
    /// the root unchanged, the written word is already the result, so no
    /// compatibility form is exported for it.
    fn simplified_retained_word(
        &self,
        written: &OldMachineTerm,
        root: &crate::kernel::KernelTerm,
        format: MachineIntegerType,
    ) -> OldMachineTerm {
        let simplified = self
            .simplify_machine_operand_under_assumptions(MachineOperandView::Shared(root), format);
        if simplified.shared_operand() == Some(root) {
            return written.clone();
        }
        simplified.structural_value().clone()
    }

    pub(in crate::kernel) fn simplify_bitvector_under_assumptions(
        &self,
        term: &OldMachineTerm,
    ) -> OldMachineTerm {
        if let Some(value) = self.bitvector_constant_from_direct_equalities(term) {
            return OldMachineTerm::constant(value);
        }
        match term {
            OldMachineTerm::SharedLeaf(_) => term.clone(),
            OldMachineTerm::RetainedLiteral(_) => term.clone(),
            OldMachineTerm::RetainedVariable(variable) => OldMachineTerm::var(*variable.variable()),
            cast_term!(UInt32From64, value) => match self.wide_constant_from_equalities(value) {
                Some(bits) => OldMachineTerm::constant(bits as u32),
                None => {
                    OldMachineTerm::uint32_from_64(self.simplify_bitvector_under_assumptions(value))
                }
            },
            // A narrowing conversion inside its destination range is its
            // operand's carrier (`narrowed_casts`); otherwise it stays the
            // conversion of its simplified operand.
            OldMachineTerm::Cast {
                spelling: MachineCastSpelling::Generic,
                value,
                from: source,
                to: destination,
            } => match self.narrowed_cast_carrier(term) {
                Some(carrier) => self.simplify_bitvector_under_assumptions(&carrier),
                None => OldMachineTerm::machine_integer_cast(
                    *source,
                    *destination,
                    self.simplify_bitvector_under_assumptions(value),
                ),
            },
            OldMachineTerm::If {
                condition,
                then_term,
                else_term,
            } => match self.decide_boolean_operand(condition.producer_view()) {
                Some(true) => self.simplify_bitvector_under_assumptions(then_term),
                Some(false) => self.simplify_bitvector_under_assumptions(else_term),
                None => OldMachineTerm::if_then_else_stored(
                    condition.clone(),
                    self.simplify_bitvector_under_assumptions(then_term),
                    self.simplify_bitvector_under_assumptions(else_term),
                ),
            },
            OldMachineTerm::RetainedUnary(unary) => {
                let root = unary.root();
                self.simplified_retained_word(term, &root, unary.parts().0)
            }
            OldMachineTerm::RetainedBinary { format, .. } => {
                let root =
                    crate::kernel::KernelTerm::retained_machine_operand(*format, term.into());
                self.simplified_retained_word(term, &root, *format)
            }
            OldMachineTerm::RangeFold { .. } => {
                let root = crate::kernel::KernelFold::import_machine(term)
                    .expect("machine range fold")
                    .into_term();
                self.simplified_retained_word(term, &root, MachineIntegerType::Int32)
            }
            OldMachineTerm::PureFunctionApplication { name, arguments } => {
                OldMachineTerm::rebuild_pure_application(
                    name.clone(),
                    arguments
                        .iter()
                        .map(|argument| self.simplify_bitvector_under_assumptions(argument))
                        .collect(),
                )
            }
            // Rule C1: a decided `Bool` casts to 1 or 0.
            OldMachineTerm::BoolCast { value, .. } => {
                match self.decide_boolean_operand(value.producer_view()) {
                    Some(value) => OldMachineTerm::constant(u32::from(value)),
                    None => term.clone(),
                }
            }
            OldMachineTerm::ClickFunctionApplication { .. }
            | OldMachineTerm::PureApplicationCount(_)
            | OldMachineTerm::AlgebraicMatch { .. }
            | OldMachineTerm::IntegerToMachine { .. } => term.clone(),
            OldMachineTerm::MemoryLoad(..) => term.clone(),
            OldMachineTerm::IntegerAddress(_, _) => term.clone(),
            OldMachineTerm::FloatArithmetic(operation) => {
                if let Some((op, left, right)) = operation.binary_spelling() {
                    op.build(
                        self.simplify_bitvector_under_assumptions(left),
                        self.simplify_bitvector_under_assumptions(right),
                    )
                } else {
                    let (op, child) = operation.unary_spelling().expect("float negation");
                    op.build(self.simplify_bitvector_under_assumptions(child))
                }
            }
            OldMachineTerm::Cast { .. } => {
                let (op, child) = term.as_unary().expect("legacy conversion operand");
                op.build(self.simplify_bitvector_under_assumptions(child))
            }
        }
    }

    pub(in crate::kernel) fn order_facts_force_equal(
        &self,
        left: &OldMachineTerm,
        right: &OldMachineTerm,
    ) -> bool {
        self.order_facts_force_equal_views(
            MachineOperandView::Old(left),
            MachineOperandView::Old(right),
        )
    }

    pub(super) fn order_facts_force_equal_views(
        &self,
        left: MachineOperandView<'_>,
        right: MachineOperandView<'_>,
    ) -> bool {
        self.has_written_operand_comparison(
            MachineIntegerType::Int32,
            CompareRelation::LessEqual,
            left,
            right,
            true,
        ) && self.has_written_operand_comparison(
            MachineIntegerType::Int32,
            CompareRelation::LessThan,
            left,
            right,
            false,
        ) || self.has_written_operand_comparison(
            MachineIntegerType::Int32,
            CompareRelation::LessEqual,
            right,
            left,
            true,
        ) && self.has_written_operand_comparison(
            MachineIntegerType::Int32,
            CompareRelation::LessThan,
            right,
            left,
            false,
        ) || self.has_written_operand_comparison(
            MachineIntegerType::Int32,
            CompareRelation::GreaterEqual,
            left,
            right,
            true,
        ) && self.has_written_operand_comparison(
            MachineIntegerType::Int32,
            CompareRelation::GreaterThan,
            left,
            right,
            false,
        ) || self.has_written_operand_comparison(
            MachineIntegerType::Int32,
            CompareRelation::GreaterEqual,
            right,
            left,
            true,
        ) && self.has_written_operand_comparison(
            MachineIntegerType::Int32,
            CompareRelation::GreaterThan,
            right,
            left,
            false,
        )
    }

    pub(in crate::kernel) fn range_facts_force_equal(
        &self,
        left: &OldMachineTerm,
        right: &OldMachineTerm,
    ) -> bool {
        self.range_facts_force_equal_views(
            MachineOperandView::Old(left),
            MachineOperandView::Old(right),
        )
    }

    pub(super) fn range_facts_force_equal_views(
        &self,
        left: MachineOperandView<'_>,
        right: MachineOperandView<'_>,
    ) -> bool {
        let pair = |a: MachineOperandView<'_>, b: MachineOperandView<'_>| {
            a.variable().copied().zip(b.word32_constant())
        };
        let Some((variable, constant)) = pair(left, right).or_else(|| pair(right, left)) else {
            return false;
        };
        let term = OldMachineTerm::var(variable);
        let Some((lower, upper)) = self.indexed_constant_interval(&term) else {
            return false;
        };
        let (lower, upper) =
            self.checked_scalar_facts
                .past_exclusions(MachineOperandView::Old(&term), lower, upper);
        lower == upper && lower == i64::from(constant as i32)
    }

    #[cfg(test)]
    pub(in crate::kernel) fn signed_constant_known_equal(
        &self,
        term: &OldMachineTerm,
    ) -> Option<i64> {
        self.signed_constant_known_equal_view(MachineOperandView::Old(term))
    }

    pub(in crate::kernel) fn signed_constant_known_equal_view(
        &self,
        term: MachineOperandView<'_>,
    ) -> Option<i64> {
        if let Some(value) = term.word32_constant() {
            return Some(i64::from(value as i32));
        }
        if let Some(value) = self.equality_graph.known_atom_constant(term) {
            return Some(value);
        }
        match self.equality_graph.scalar_normalization_class_view(term)?.1 {
            SignedConstantResolution::Known(value) => Some(value),
            _ => None,
        }
    }

    pub(in crate::kernel) fn signed_constant_after_equality_normalization(
        &self,
        term: &OldMachineTerm,
    ) -> Option<i64> {
        // The walk re-resolves the same subterms across goals and claims;
        // memoize by fact-set content identity exactly like `decide`.
        let _scope = PureFactContextIdScope::enter(self);
        let key = (_scope.id, NumericWordKey::written(term));
        if let Some(hit) = CONSTANT_NORMALIZATION_MEMO.with(|memo| memo.borrow().get(&key).copied())
        {
            return hit;
        }
        let epoch_before = INCOMPLETE_REASONING_EPOCH.with(Cell::get);
        let result = self.signed_constant_after_equality_normalization_unmemoized(term);
        if result.is_some() || INCOMPLETE_REASONING_EPOCH.with(Cell::get) == epoch_before {
            CONSTANT_NORMALIZATION_MEMO.with(|memo| {
                let mut memo = memo.borrow_mut();
                if memo.len() >= DECIDE_MEMO_LIMIT {
                    memo.clear();
                }
                memo.insert(key, result);
            });
        }
        result
    }

    fn signed_constant_after_equality_normalization_unmemoized(
        &self,
        term: &OldMachineTerm,
    ) -> Option<i64> {
        match self.constant_class_resolution(term, &mut BTreeSet::new()) {
            SignedConstantResolution::Known(value) => Some(value),
            SignedConstantResolution::Unknown | SignedConstantResolution::Ambiguous => None,
        }
    }

    /// Read a settled constant from the equality class, or resolve its
    /// conditional members. Unregistered arithmetic folds from its operands.
    /// Do not search other states for equal loads here: a missing relation
    /// must be established before this fast checking query.
    fn constant_class_resolution(
        &self,
        term: &OldMachineTerm,
        visiting: &mut BTreeSet<u64>,
    ) -> SignedConstantResolution {
        self.constant_class_resolution_view(MachineOperandView::Old(term), visiting)
    }

    pub(in crate::kernel) fn known_signed_constant_after_normalization_view(
        &self,
        term: MachineOperandView<'_>,
    ) -> Option<i64> {
        match term {
            MachineOperandView::Old(term) => self.known_signed_constant_after_normalization(term),
            _ => match self.constant_class_resolution_view(term, &mut BTreeSet::new()) {
                SignedConstantResolution::Known(value) => Some(value),
                _ => None,
            },
        }
    }

    fn constant_class_resolution_view(
        &self,
        term: MachineOperandView<'_>,
        visiting: &mut BTreeSet<u64>,
    ) -> SignedConstantResolution {
        crate::instrumentation::record_deterministic_work(1);
        if let Some(value) = term.word32_constant().map(|value| i64::from(value as i32)) {
            return SignedConstantResolution::Known(value);
        }
        let classes = &self.equality_graph;
        if let Some((id, constant)) = classes.scalar_normalization_class_view(term) {
            if constant != SignedConstantResolution::Unknown || !visiting.insert(id) {
                return constant;
            }
            let mut result = SignedConstantResolution::Unknown;
            for conditional in classes.scalar_conditional_members(id) {
                result = result.merge(
                    self.conditional_constant_resolution_view(conditional.operand_view(), visiting),
                );
            }
            visiting.remove(&id);
            return result;
        }
        if term.conditional_view().is_some() {
            return self.conditional_constant_resolution_view(term, visiting);
        }
        let MachineOperandView::Old(term) = term else {
            return SignedConstantResolution::Unknown;
        };
        match term {
            OldMachineTerm::If { .. } => self.conditional_constant_resolution(term, visiting),
            _ => crate::kernel::equality_graph::fold_arithmetic(term, |operand| {
                self.constant_class_resolution(operand, visiting)
            }),
        }
    }

    fn conditional_constant_resolution(
        &self,
        term: &OldMachineTerm,
        visiting: &mut BTreeSet<u64>,
    ) -> SignedConstantResolution {
        self.conditional_constant_resolution_view(MachineOperandView::Old(term), visiting)
    }

    fn conditional_constant_resolution_view(
        &self,
        term: MachineOperandView<'_>,
        visiting: &mut BTreeSet<u64>,
    ) -> SignedConstantResolution {
        let Some((condition, [left, right])) = term.conditional_view() else {
            return SignedConstantResolution::Unknown;
        };
        match self.decide_boolean_operand(condition) {
            Some(condition) => {
                self.constant_class_resolution_view(if condition { left } else { right }, visiting)
            }
            None => SignedConstantResolution::Unknown,
        }
    }

    /// Apply the existing guard/arm and fold reductions before comparing
    /// retained results. Unscoped roots keep their existing dispatch and work.
    fn decide_shared_conditional_comparison(
        &self,
        condition: BooleanOperandView<'_>,
    ) -> Option<bool> {
        use crate::kernel::machine_integer::comparison::{
            condition_for_operand_views, structural_boolean_comparison_view,
        };
        let view = structural_boolean_comparison_view(condition)?;
        let operands = view
            .operands
            .each_ref()
            .map(|operand| operand.operand_view());
        let contains_fold = |operand: MachineOperandView<'_>| matches!(operand, MachineOperandView::Shared(root) if root.has_machine_folds());
        if !operands.iter().any(|operand| {
            (matches!(operand, MachineOperandView::Shared(_))
                && operand.conditional_view().is_some())
                || contains_fold(*operand)
        }) {
            return None;
        }
        let original = operands.map(|operand| operand.retain(view.format));
        let reduced = operands.map(|mut operand| {
            // Consume the selected chain once. Re-entering comparison dispatch
            // at every arm would re-key every remaining suffix quadratically.
            while let Some((guard, arms)) = operand.conditional_view() {
                let selected = self.decide_boolean_operand(guard).or_else(|| {
                    (arms[0].retain(view.format) == arms[1].retain(view.format)).then_some(true)
                });
                let Some(value) = selected else { break };
                crate::instrumentation::record_deterministic_work(1);
                operand = arms[if value { 0 } else { 1 }];
            }
            if contains_fold(operand) {
                self.simplify_machine_operand_under_assumptions(operand, view.format)
            } else {
                operand.retain(view.format)
            }
        });
        if reduced == original {
            return None;
        }
        let reduced_condition = condition_for_operand_views(
            view.format,
            view.relation,
            reduced.each_ref().map(|operand| operand.operand_view()),
        );
        self.decide_boolean_operand(reduced_condition.producer_view())
            .map(|value| value != view.negated)
    }

    fn decide_shared_signed_constant_order<'a>(
        &self,
        condition: impl Into<BooleanOperandView<'a>>,
    ) -> Option<bool> {
        use crate::kernel::machine_integer::{Relation, comparison::native_comparison_view};
        let view = native_comparison_view(condition.into(), true)?;
        if view.format != MachineIntegerType::Int32 {
            return None;
        }
        let left = self.signed_constant_known_equal_view(view.operands[0].operand_view())?;
        let right = self.signed_constant_known_equal_view(view.operands[1].operand_view())?;
        Some(match view.relation {
            Relation::Equal => left == right,
            Relation::NotEqual => left != right,
            Relation::Less => left < right,
            Relation::LessEqual => left <= right,
        })
    }

    pub(super) fn decide_signed_comparison_from_equal_constants_views(
        &self,
        left: MachineOperandView<'_>,
        right: MachineOperandView<'_>,
        compare: impl FnOnce(i64, i64) -> bool,
    ) -> Option<bool> {
        Some(compare(
            self.signed_constant_known_equal_view(left)?,
            self.signed_constant_known_equal_view(right)?,
        ))
    }
}

fn has_symbolic_machine_match_scrutinee(matched: &crate::kernel::KernelMatch) -> bool {
    matches!(
        matched.arguments[0].node(),
        KernelTermNode::Variable(_)
            | KernelTermNode::AlgebraicCall(_)
            | KernelTermNode::AlgebraicRead(_)
            | KernelTermNode::AlgebraicIf { .. }
            | KernelTermNode::Match(_)
    )
}

fn comparison_mirror_and_converse(relation: CompareRelation) -> (CompareRelation, CompareRelation) {
    match relation {
        CompareRelation::LessThan => (CompareRelation::GreaterThan, CompareRelation::GreaterEqual),
        CompareRelation::LessEqual => (CompareRelation::GreaterEqual, CompareRelation::GreaterThan),
        CompareRelation::GreaterThan => (CompareRelation::LessThan, CompareRelation::LessEqual),
        CompareRelation::GreaterEqual => (CompareRelation::LessEqual, CompareRelation::LessThan),
        CompareRelation::Equal => unreachable!("equality handled above"),
    }
}

/// `condition` with each read of a stored cell replaced by its stored value
/// (`eval::comparison_form`).
///
/// While reads are kept as written ([`with_reads_as_written`]), only reads of
/// a string literal's bytes are replaced, by the bytes its text defines
/// (`eval::literal_form`).
fn condition_after_read(condition: &StoredConditionTerm) -> Option<StoredConditionTerm> {
    let proposition = Proposition::condition_is(condition.clone(), true);
    let resolved = if reads_as_written() {
        crate::kernel::eval::literal_form(&proposition)?
    } else {
        crate::kernel::eval::comparison_form(&proposition)?
    };
    let Proposition::ConditionIs(resolved, true) = resolved else {
        return None;
    };
    Some(resolved)
}

#[test]
fn symbolic_match_premise_lookup_keeps_the_written_arms_cold() {
    use crate::kernel::{
        BindingNames, KernelMatch, KernelMatchArm, KernelTerm, KernelTermExport, KernelTermImport,
        KernelType, ProgramType, VerificationSession,
    };

    let _session = VerificationSession::enter();
    let ty = KernelType::Program(ProgramType::Int32);
    let scrutinee = KernelTermImport::default().algebraic(&KernelMatch::test_scrutinee(vec![]));
    let matched = KernelMatch::new(
        ty.clone(),
        scrutinee,
        vec![(
            KernelMatchArm {
                variant: "Arm".into(),
                bindings: vec![],
                binding_names: BindingNames::default(),
            },
            KernelTerm::variable(ty, Variable(996_035)),
        )],
    )
    .unwrap()
    .into_term();
    let signed = OldMachineTerm::constant(u32::MAX);
    let unsigned = OldMachineTerm::uint32_constant(u32::MAX);
    let word = MachineOperandView::Shared(&matched);
    let comparison = |format, operands| {
        StoredConditionTerm::machine_compare_views(format, CompareRelation::Equal, operands)
    };
    let premise = comparison(
        MachineIntegerType::Int32,
        [MachineOperandView::Old(&signed), word],
    );
    let query = comparison(
        MachineIntegerType::UInt32,
        [word, MachineOperandView::Old(&unsigned)],
    );
    let before = (
        KernelTermExport::machine_export_count(),
        KernelMatch::scalar_output_count(),
    );
    let unrelated = StoredConditionTerm::int32_equal(
        OldMachineTerm::var(Variable(996_036)),
        OldMachineTerm::constant(17),
    );
    let facts = PureFactContext::new().assume_condition_field(unrelated, true);
    assert_eq!(facts.exact_condition_value(&query), None);
    assert_eq!(facts.known_stored_condition_value(&query), None);
    let facts = facts.assume_condition_field(premise, false);
    assert_eq!(facts.exact_condition_value(&query), Some(false));
    assert_eq!(facts.known_stored_condition_value(&query), Some(false));
    assert_eq!(
        facts.decide_boolean_operand(query.producer_view()),
        Some(false)
    );
    assert_eq!(
        (
            KernelTermExport::machine_export_count(),
            KernelMatch::scalar_output_count()
        ),
        before
    );
}

#[test]
fn overflow_decision_reads_the_selected_store_without_exporting_the_guard() {
    use crate::kernel::{ExecutionState, KernelTerm, LoadKind, ProgramValue, VerificationSession};
    let _session = VerificationSession::enter();
    let format = MachineIntegerType::Int32;
    let operation = OverflowOperation::Add;
    let cell = Address::new("overflow-source".into(), AddressOffset::constant(0));
    let state = ExecutionState::new().begin_function_entry_memory();
    let store = |state: &ExecutionState, bits| {
        state.clone().with_memory(state.memory().clone().store(
            cell.clone(),
            ProgramValue::Int32(OldMachineTerm::constant(bits)),
        ))
    };
    let first = store(&state, i32::MAX as u32);
    let second = store(&first, 9);
    let context = PureFactContext::new();
    for (state, expected) in [(&first, true), (&second, false)] {
        let read = crate::kernel::eval::scalar_read_for_exact_cell_at(
            &state.program_point().for_exact_read(),
            &cell,
            LoadKind::Int32,
            4,
        );
        let one = OldMachineTerm::constant(1);
        let guard = StoredConditionTerm::written_overflow(
            format,
            operation,
            [&read, &one].map(MachineOperandView::Old),
        );
        let _root: &KernelTerm = guard.root().unwrap();
        assert_eq!(
            context.decide_boolean_operand(guard.operand_view()),
            Some(expected)
        );
    }
}

#[test]
fn retained_overflow_lookup_and_replay_preserve_ordered_call_slots() {
    use crate::kernel::proof::term_rewrite::TermRewrite;
    use crate::kernel::{KernelTerm, KernelTermExport, VerificationSession};

    let _session = VerificationSession::enter();
    let format = MachineIntegerType::Int32;
    let operation = OverflowOperation::Add;
    let call = |name: &str, arguments| OldMachineTerm::PureFunctionApplication {
        name: name.into(),
        arguments,
    };
    let point = crate::kernel::ExecutionState::new()
        .begin_function_entry_memory()
        .program_point();
    let address = Address::symbolic(Variable(991130));
    let outer = |point, sibling, reverse| {
        let read =
            OldMachineTerm::read_named(point, address.clone(), crate::kernel::LoadKind::Int32);
        let mut slots = vec![call("inner_overflow_word", vec![read]), sibling];
        if reverse {
            slots.reverse();
        }
        call("outer_overflow_word", slots)
    };
    let unsigned = OldMachineTerm::uint32_constant(7);
    let signed = OldMachineTerm::constant(7);
    let exact = outer(point.clone().for_exact_read(), unsigned.clone(), false);
    let indexed = outer(
        point.clone().for_indexed_cell_read(),
        unsigned.clone(),
        false,
    );
    let reversed = outer(point.clone().for_indexed_cell_read(), unsigned, true);
    let alternate = outer(point.for_indexed_cell_read(), signed, false);
    let endpoint = OldMachineTerm::constant(93);
    let admitted = StoredConditionTerm::written_overflow(
        format,
        operation,
        [&exact, &endpoint].map(MachineOperandView::Old),
    );
    let endpoint = KernelTerm::int32_literal(93);
    let fields = [indexed, reversed, alternate].map(|word| {
        StoredConditionTerm::from_root(KernelTerm::boolean_overflow_raw(
            format,
            operation,
            [
                KernelTerm::owned_written_machine_operand(format, word),
                endpoint.clone(),
            ],
        ))
        .unwrap()
    });
    let [field, reversed, alternate] = &fields;
    let parent = PureFactContext::new();
    let no_substitutions = std::collections::HashMap::new();
    let replay = |selected: &PureFactContext, field: &StoredConditionTerm| {
        TermRewrite::for_cited_conditions_with_graph(
            &no_substitutions,
            &selected.equality_graph,
            &parent.equality_graph,
        )
        .rewrite_written_field(field)
    };
    for truth in [true, false] {
        let mut stated = parent.clone();
        stated.condition_facts = stated
            .condition_facts
            .with_inserted(admitted.clone(), truth);
        let mut selected = parent.clone();
        assert!(selected.equality_graph.add_condition(&admitted, truth));
        let before = KernelTermExport::machine_export_count();
        assert_eq!(stated.exact_overflow_as_written(field), Some(truth));
        assert_eq!(selected.exact_overflow_as_written(field), None);
        assert_eq!(selected.known_selected_overflow(field), Some(truth));
        assert_eq!(
            replay(&selected, field).producer_view().constant(),
            Some(truth)
        );
        assert_eq!(KernelTermExport::machine_export_count(), before);
        assert!(field.root().unwrap().cached_predicate_operands().is_none());

        for other in [reversed, alternate] {
            assert_eq!(stated.exact_overflow_as_written(other), None);
            assert_eq!(selected.known_selected_overflow(other), None);
            assert_eq!(replay(&selected, other).producer_view().constant(), None);
        }
        assert_eq!(parent.known_selected_overflow(field), None);
        assert_eq!(replay(&parent, field).producer_view().constant(), None);
    }
}

#[test]
fn exact_stored_word_comparison_prefers_the_written_fact_to_its_mirror() {
    use crate::kernel::{KernelTerm, KernelTermImport, VerificationSession};
    let _session = VerificationSession::enter();
    let word = OldMachineTerm::var(Variable(991123));
    let literal = OldMachineTerm::uint32_constant(u32::MAX);
    let signed_literal = OldMachineTerm::constant(u32::MAX);
    let format = MachineIntegerType::UInt32;
    let mut import = KernelTermImport::for_exact_field_inputs();
    let root = KernelTerm::boolean_comparison_raw(
        format,
        CompareRelation::Equal,
        [&word, &literal].map(|value| import.machine(format, value)),
    );
    let query = StoredConditionTerm::from_root(root.clone()).unwrap();
    let mirror = StoredConditionTerm::int32_equal(signed_literal, word);
    let mut facts = PureFactContext::new();
    facts.condition_facts = facts.condition_facts.with_inserted(mirror, true);
    assert_eq!(facts.exact_written_condition_value(&query), Some(true));
    facts.condition_facts = facts.condition_facts.with_inserted(query.clone(), false);
    assert_eq!(facts.exact_written_condition_value(&query), Some(false));
}

#[test]
fn stored_comparison_reuses_written_operands_on_a_warm_decision() {
    use crate::kernel::{
        KernelTerm, KernelTermExport, KernelType, MachineBinaryOp, VerificationSession,
    };
    let _session = VerificationSession::enter();
    let format = MachineIntegerType::Int128;
    let operands = [991126, 991127]
        .map(|id| KernelTerm::variable(KernelType::Program(format.program_type()), Variable(id)));
    let value = KernelTerm::machine_binary_shared(format, MachineBinaryOp::Add, operands);
    let word = OldMachineTerm::written_binary(
        format,
        MachineBinaryOp::Add,
        OldMachineTerm::var(Variable(991126)),
        OldMachineTerm::var(Variable(991127)),
    );
    let context = PureFactContext::new();
    for (relation, expected, written_first) in [
        (CompareRelation::LessEqual, true, false),
        (CompareRelation::LessThan, false, true),
    ] {
        let root =
            KernelTerm::boolean_comparison_raw(format, relation, [value.clone(), value.clone()]);
        let view = BooleanOperandView::Shared(&root);
        let written =
            StoredConditionTerm::from_written_machine_comparison(format, relation, [&word, &word]);
        if written_first {
            assert_eq!(
                context.decide_boolean_operand(written.producer_view()),
                Some(expected)
            );
        }
        assert_eq!(context.decide_boolean_operand(view), Some(expected));
        let exports = KernelTermExport::machine_export_count();
        assert_eq!(
            crate::instrumentation::with_decision_fuel(0, || context.decide_boolean_operand(view)),
            None
        );
        assert_eq!(context.decide_boolean_operand(view), Some(expected));
        assert_eq!(KernelTermExport::machine_export_count(), exports);

        if !written_first {
            assert_eq!(
                context.decide_boolean_operand(written.producer_view()),
                Some(expected)
            );
        }
    }
}

#[test]
fn stored_comparison_memoizes_the_selected_read_over_write_answer() {
    use crate::kernel::{ExecutionState, KernelTerm, LoadKind, ProgramValue, VerificationSession};
    let _session = VerificationSession::enter();
    let format = MachineIntegerType::Int32;
    let relation = CompareRelation::LessThan;
    let cell = Address::new("comparison-source".into(), AddressOffset::constant(0));
    let state = ExecutionState::new().begin_function_entry_memory();
    let state = state.clone().with_memory(state.memory().clone().store(
        cell.clone(),
        ProgramValue::Int32(OldMachineTerm::constant(9)),
    ));
    let point = state.program_point().for_exact_read();
    let load =
        crate::kernel::eval::scalar_read_for_exact_cell_at(&point, &cell, LoadKind::Int32, 4);
    let limit = OldMachineTerm::constant(10);
    let root = KernelTerm::boolean_comparison_raw(
        format,
        relation,
        [&load, &limit].map(|term| KernelTerm::written_machine_operand(format, term)),
    );
    let view = BooleanOperandView::Shared(&root);
    let written =
        StoredConditionTerm::from_written_machine_comparison(format, relation, [&load, &limit]);
    let context = PureFactContext::new();
    assert_eq!(
        context
            .difference_graph
            .built()
            .unwrap()
            .decide_stored(&written),
        None
    );
    let scope = PureFactContextIdScope::enter(&context);
    let key = (
        scope.id,
        ConditionDecisionKey::from_written_comparison(format, relation, [&load, &limit]),
    );
    assert!(!DECIDE_MEMO.with(|memo| memo.borrow().contains_key(&key)));
    assert_eq!(context.decide_boolean_operand(view), Some(true));
    assert_eq!(
        DECIDE_MEMO.with(|memo| memo.borrow().get(&key).copied()),
        Some(Some(true))
    );
    assert_eq!(
        context.decide_boolean_operand(written.producer_view()),
        Some(true)
    );
}

#[test]
fn stored_comparison_decision_cites_the_written_fact_without_export() {
    let _session = crate::kernel::VerificationSession::enter();
    let left = OldMachineTerm::var(Variable(997_624));
    let right = OldMachineTerm::var(Variable(997_625));
    let relation = CompareRelation::Equal;
    let fact = crate::kernel::StoredConditionTerm::from_written_machine_comparison(
        MachineIntegerType::UInt32,
        relation,
        [&left, &right],
    );
    let context = PureFactContext::new().assume_condition_field(fact, true);
    let query = StoredConditionTerm::written_machine_comparison_with_raw_reads(
        MachineIntegerType::Int32,
        relation,
        [&left, &right].map(MachineOperandView::Old),
    );
    let (answer, premises) = collect_consulted_premises(|| {
        capture_implicit_consulted_premises(|| {
            context.decide_boolean_operand(query.producer_view())
        })
    });
    assert_eq!(answer, Some(true));
    assert!(premises.iter().any(|premise| {
        premise.machine_comparison_kind() == Some((MachineIntegerType::UInt32, relation, true))
    }));
}

#[test]
fn simplified_machine_order_checks_written_endpoints_without_export() {
    let _session = crate::kernel::VerificationSession::enter();
    let context = PureFactContext::new();
    let word = OldMachineTerm::var(Variable(997_628));
    for (format, bits) in [
        (MachineIntegerType::Int32, i32::MAX as u32),
        (MachineIntegerType::UInt32, u32::MAX),
    ] {
        let upper = OldMachineTerm::constant(bits);
        for (relation, left, right, expected) in [
            (CompareRelation::GreaterThan, &word, &upper, false),
            (CompareRelation::LessThan, &upper, &word, false),
            (CompareRelation::LessEqual, &word, &upper, true),
            (CompareRelation::GreaterEqual, &upper, &word, true),
        ] {
            let field = StoredConditionTerm::written_machine_comparison_with_raw_reads(
                format,
                relation,
                [left, right].map(MachineOperandView::Old),
            );
            assert_eq!(
                context.decide_simplified_machine_comparison(&field, || None),
                Some(expected),
                "{format:?} {relation:?}",
            );
        }
    }
}

#[test]
fn stored_narrow_comparison_reads_distinct_constant_classes() {
    use crate::kernel::{KernelTerm, KernelTermImport, VerificationSession};
    let _session = VerificationSession::enter();
    let format = MachineIntegerType::UInt8;
    let [a, b] = [Variable(991124), Variable(991125)].map(OldMachineTerm::var);
    let equality = |word, bits| {
        StoredConditionTerm::machine_compare(
            format,
            CompareRelation::Equal,
            word,
            OldMachineTerm::narrow_constant(format, bits),
        )
    };
    let facts = PureFactContext::new()
        .assume_condition_field(equality(a.clone(), 1), true)
        .assume_condition_field(equality(b.clone(), 2), true);
    let mut import = KernelTermImport::for_exact_field_inputs();
    let root = KernelTerm::boolean_comparison_raw(
        format,
        CompareRelation::Equal,
        [&a, &b].map(|word| import.machine(format, word)),
    );
    let query = StoredConditionTerm::from_root(root.clone()).unwrap();
    assert_eq!(facts.exact_written_condition_value(&query), None);
    assert_eq!(facts.known_stored_condition_value(&query), Some(false));
}

#[test]
fn exact_address_equality_preserves_answers_and_consulted_premises() {
    let left = Address::symbolic(Variable(991120));
    let right = Address::symbolic(Variable(991121));
    let missing = Address::symbolic(Variable(991122));
    for truth in [true, false] {
        let facts = PureFactContext::new().assume_condition_field(
            StoredConditionTerm::address_equal(&left.clone(), &right.clone()),
            truth,
        );
        for (a, b) in [
            (&left, &right),
            (&right, &left),
            (&left, &left),
            (&left, &missing),
        ] {
            let condition = StoredConditionTerm::address_equal(&a.clone(), &b.clone());
            let expected = collect_consulted_premises(|| {
                capture_implicit_consulted_premises(|| {
                    facts.exact_written_condition_value(&condition)
                })
            });
            let actual = collect_consulted_premises(|| {
                capture_implicit_consulted_premises(|| facts.exact_address_equality_value(a, b))
            });
            assert_eq!(actual, expected);
        }
    }
}

#[test]
fn exact_written_pointer_equalities_retain_reflexive_premises() {
    let address = Address::symbolic(Variable(991123));
    let offset = AddressOffset::variable(Variable(991124));
    let pointer = Pointer::new(address.clone(), ProgramType::Int32Pointer);
    for equation in [
        StoredConditionTerm::written_address_equal(&address.clone(), &address),
        StoredConditionTerm::written_offset_equal(&offset.clone(), &offset),
        StoredConditionTerm::written_pointer_equal(&pointer.clone(), &pointer),
    ] {
        let facts = PureFactContext::new().assume_condition(equation.clone(), true);
        let (answer, premises) = collect_consulted_premises(|| {
            capture_implicit_consulted_premises(|| facts.exact_condition_value(&equation))
        });
        assert_eq!(answer, Some(true));
        assert_eq!(premises, vec![Proposition::condition_is(equation, true)]);
    }
}

#[cfg(test)]
mod owned_anchor_tests {
    use super::*;

    fn pointer(id: u64) -> Address {
        Address::symbolic(Variable(991_000 + id))
    }

    fn owner_of(pointers: &[Address]) -> Proposition {
        Proposition::ResourceComposition(ResourceContext::new().unchecked_with_facts(
            pointers.iter().map(|pointer| {
                ResourceFact::own_memory(MemoryRange::new_with_element_width(
                    pointer.clone(),
                    0u32.into(),
                    1u32.into(),
                    8,
                ))
            }),
        ))
    }

    mod scaling_tests {
        use super::*;
        include!(
            "../../../scaling_tests/kernel/assumptions/condition_reasoning/decision/owned_anchor_tests.rs"
        );
    }
}

#[cfg(test)]
mod shared_wide_decision_tests {
    use super::*;
    use crate::kernel::{KernelTerm, KernelType, SharedMachineIntegerTerm};

    #[test]
    fn wide_constant_decision_reads_shared_values_and_intervals() {
        let _session = crate::kernel::VerificationSession::enter();
        for format in [MachineIntegerType::Int64, MachineIntegerType::UInt64] {
            let variable =
                KernelTerm::variable(KernelType::Program(format.program_type()), Variable(997561));
            let operand = SharedMachineIntegerTerm::from_shared(
                format,
                KernelTerm::machine_binary_shared(
                    format,
                    MachineBinaryOp::Add,
                    [variable.clone(), variable],
                ),
            )
            .unwrap();
            let observation = || IntegerTerm::Machine(operand.clone());
            let equal = crate::kernel::IntegerComparisonOperator::Equal
                .condition(observation(), IntegerTerm::constant(7.into()));
            let context = PureFactContext::new().assume_condition_field(equal, true);
            for (query, expected) in [
                (
                    crate::kernel::IntegerComparisonOperator::LessThan
                        .condition(observation(), IntegerTerm::constant(8.into())),
                    Some(true),
                ),
                (
                    crate::kernel::IntegerComparisonOperator::GreaterThan
                        .condition(observation(), IntegerTerm::constant(8.into())),
                    Some(false),
                ),
                (
                    crate::kernel::IntegerComparisonOperator::NotEqual
                        .condition(observation(), IntegerTerm::constant(7.into())),
                    Some(false),
                ),
            ] {
                assert_eq!(
                    context.decide_wide_constant_comparison(query.producer_view()),
                    expected
                );
            }
            let ranged = PureFactContext::new().assume_condition_field(
                crate::kernel::IntegerComparisonOperator::LessEqual
                    .condition(observation(), IntegerTerm::constant(10.into())),
                true,
            );
            if format == MachineIntegerType::Int64 {
                assert_eq!(
                    ranged.decide_wide_constant_comparison(
                        crate::kernel::IntegerComparisonOperator::Equal
                            .condition(observation(), IntegerTerm::constant(11.into()))
                            .producer_view()
                    ),
                    Some(false)
                );
                assert_eq!(
                    ranged.decide_wide_constant_comparison(
                        crate::kernel::IntegerComparisonOperator::Equal
                            .condition(observation(), IntegerTerm::constant(9.into()))
                            .producer_view()
                    ),
                    None
                );
            }
            assert!(!operand.has_boxed_operand());
        }
    }
}

#[cfg(test)]
mod exact_word_order_tests {
    use super::*;
    use crate::kernel::machine_integer::comparison::condition_for_operand_views;
    use crate::kernel::{KernelTermExport, KernelTermImport, MachineOperandView as V};

    fn query(
        format: MachineIntegerType,
        relation: CompareRelation,
        term: V<'_>,
        bound: u32,
    ) -> StoredConditionTerm {
        condition_for_operand_views(
            format,
            relation,
            [term, V::Old(&OldMachineTerm::constant(bound))],
        )
    }

    #[test]
    fn adjacent_bound_views_preserve_answers_mirrors_and_sources() {
        let _session = crate::kernel::VerificationSession::enter();
        let term = OldMachineTerm::add(
            OldMachineTerm::var(Variable(189301)),
            OldMachineTerm::var(Variable(189302)),
        );
        for format in [MachineIntegerType::Int32, MachineIntegerType::UInt32] {
            let root = KernelTermImport::default()
                .machine_arithmetic(format, &term)
                .unwrap();
            for (relation, source_relation, source_bound) in [
                (CompareRelation::LessThan, CompareRelation::LessEqual, 9),
                (CompareRelation::LessEqual, CompareRelation::LessThan, 11),
                (
                    CompareRelation::GreaterThan,
                    CompareRelation::GreaterEqual,
                    11,
                ),
                (
                    CompareRelation::GreaterEqual,
                    CompareRelation::GreaterThan,
                    9,
                ),
            ] {
                let native = query(format, relation, V::Old(&term), 10);
                let shared = query(format, relation, V::Shared(&root), 10);
                let source = query(format, source_relation, V::Old(&term), source_bound);
                for truth in [None, Some(false), Some(true)] {
                    let context = truth.map_or_else(PureFactContext::new, |truth| {
                        PureFactContext::new().assume_condition_field(source.clone(), truth)
                    });
                    assert_eq!(
                        context.decide_exact_word_constant_order(native.producer_view(), format),
                        truth
                    );
                    let exports = KernelTermExport::machine_export_count();
                    let (answer, used) = collect_consulted_premises(|| {
                        capture_implicit_consulted_premises(|| {
                            context.decide_exact_word_constant_order(shared.producer_view(), format)
                        })
                    });
                    assert_eq!(answer, truth, "{native:?}");
                    assert_eq!(KernelTermExport::machine_export_count(), exports);
                    if let Some(truth) = truth {
                        assert!(
                            used.contains(&Proposition::condition_is(source.clone(), truth)),
                            "{used:?}"
                        );
                    }
                    let mirrored = match relation {
                        CompareRelation::LessThan => CompareRelation::GreaterThan,
                        CompareRelation::LessEqual => CompareRelation::GreaterEqual,
                        CompareRelation::GreaterThan => CompareRelation::LessThan,
                        CompareRelation::GreaterEqual => CompareRelation::LessEqual,
                        _ => unreachable!(),
                    };
                    let mirrored = condition_for_operand_views(
                        format,
                        mirrored,
                        [V::Old(&OldMachineTerm::constant(10)), V::Shared(&root)],
                    );
                    assert_eq!(
                        context.decide_exact_word_constant_order(mirrored.producer_view(), format),
                        truth
                    );
                }
            }
        }
    }

    #[test]
    fn adjacent_bound_views_keep_signed_and_unsigned_endpoints() {
        use crate::kernel::{KernelTerm, KernelType, MachineBinaryOp};
        let _session = crate::kernel::VerificationSession::enter();
        for (format, minimum, maximum) in [
            (MachineIntegerType::Int32, i32::MIN as u32, i32::MAX as u32),
            (MachineIntegerType::UInt32, 0, u32::MAX),
        ] {
            let variable =
                KernelTerm::variable(KernelType::Program(format.program_type()), Variable(189311));
            let root = KernelTerm::machine_binary_shared(
                format,
                MachineBinaryOp::Add,
                [variable.clone(), variable],
            );
            let exports = KernelTermExport::machine_export_count();
            for (relation, bound, answer) in [
                (CompareRelation::LessThan, minimum, false),
                (CompareRelation::GreaterEqual, minimum, true),
                (CompareRelation::LessEqual, maximum, true),
                (CompareRelation::GreaterThan, maximum, false),
            ] {
                let guard = query(format, relation, V::Shared(&root), bound);
                let actual = guard.producer_view().constant().or_else(|| {
                    PureFactContext::new()
                        .decide_exact_word_constant_order(guard.producer_view(), format)
                });
                assert_eq!(actual, Some(answer));
            }
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }

    mod scaling_tests {
        include!(
            "../../../scaling_tests/kernel/assumptions/condition_reasoning/decision/exact_word_order_tests.rs"
        );
    }
}

#[cfg(test)]
mod shared_order_pipeline_tests {
    use super::*;
    use crate::kernel::machine_integer::comparison::condition_for_operand_views;
    use crate::kernel::{KernelTermImport, MachineBinaryOp as Op};

    #[test]
    fn retained_model_arithmetic_uses_native_facts() {
        let _session = crate::kernel::VerificationSession::enter();
        let ty = MachineIntegerType::Int32;
        let x = OldMachineTerm::var(Variable(997691));
        let y = OldMachineTerm::var(Variable(997692));
        let sum = OldMachineTerm::logical_machine_binary(ty, Op::Add, x.clone(), 1u32.into());
        let native = StoredConditionTerm::signed_less_equal(0u32.into(), sum.clone());
        let shared = crate::kernel::machine_integer::comparison::retained_arithmetic_comparison(
            native.producer_view(),
        )
        .unwrap();
        let facts = PureFactContext::new()
            .assume_condition_field(
                StoredConditionTerm::signed_less_equal(0u32.into(), x.clone()),
                true,
            )
            .assume_condition_field(
                StoredConditionTerm::signed_less_equal(x.clone(), 2u32.into()),
                true,
            );
        assert_eq!(
            facts.decide_boolean_operand(native.producer_view()),
            Some(true)
        );
        assert_eq!(
            facts.decide_boolean_operand(shared.producer_view()),
            Some(true),
            "{shared:?}"
        );
        let difference = OldMachineTerm::logical_machine_binary(ty, Op::Subtract, x, y.clone());
        let native = StoredConditionTerm::int32_equal(y, difference);
        let shared = crate::kernel::machine_integer::comparison::retained_arithmetic_comparison(
            native.producer_view(),
        )
        .unwrap();
        let empty = PureFactContext::new();
        let exports = crate::kernel::KernelTermExport::machine_export_count();
        assert!(empty.stored_condition_matches(&native, shared.producer_view()));
        assert!(empty.stored_condition_matches(&shared, native.producer_view()));
        assert!(!empty.stored_condition_matches(
            &shared,
            StoredConditionTerm::int32_equal(0u32.into(), 1u32.into()).producer_view()
        ));
        assert_eq!(
            crate::kernel::KernelTermExport::machine_export_count(),
            exports
        );
        assert_eq!(
            empty
                .assume_condition_field(native, true)
                .decide_boolean_operand(shared.producer_view()),
            Some(true)
        );
    }

    // Keep each ordinary regression small while covering the same operation,
    // literal, equality-context and comparison combinations.
    fn check_order_terms(format: MachineIntegerType, terms: Vec<OldMachineTerm>) {
        let mut differences = Vec::new();
        let x = OldMachineTerm::var(Variable(997601));
        let y = OldMachineTerm::var(Variable(997602));
        for value in [None, Some(0u32), Some(1), Some(7), Some(u32::MAX)] {
            let facts = match value {
                None => PureFactContext::new(),
                Some(value) => PureFactContext::new().assume_condition_field(
                    StoredConditionTerm::int32_equal(x.clone(), value.into()),
                    true,
                ),
            };
            for term in &terms {
                for right in [x.clone(), y.clone(), 0u32.into(), 1u32.into(), 7u32.into()] {
                    for relation in [CompareRelation::LessThan, CompareRelation::LessEqual] {
                        let native =
                            crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                                format,
                                relation,
                                [term, &right],
                            );
                        let roots = [term, &right].map(|t| {
                            KernelTermImport::default()
                                .machine_arithmetic(format, t)
                                .unwrap()
                        });
                        let shared = condition_for_operand_views(
                            format,
                            relation,
                            roots.each_ref().map(MachineOperandView::Shared),
                        );
                        let actual = facts.decide_boolean_operand(shared.producer_view());
                        let expected = facts.decide_boolean_operand(native.producer_view());
                        if actual != expected && differences.len() < 100 {
                            differences.push(format!(
                                "{format:?} {value:?}: {native:?}: {actual:?} != {expected:?}"
                            ));
                        }
                    }
                }
            }
        }
        assert!(differences.is_empty(), "{}", differences.join("\n"));
    }

    macro_rules! operation_parity {
        ($(#[$attr:meta])* $name:ident, $format:ident, $op:ident) => {
            #[test]
            $(#[$attr])*
            fn $name() {
                let _session = crate::kernel::VerificationSession::enter();
                let format = MachineIntegerType::$format;
                let x = OldMachineTerm::var(Variable(997601));
                let y = OldMachineTerm::var(Variable(997602));
                let terms = [x.clone(), y, 0u32.into(), 1u32.into(), 7u32.into()].map(|right| {
                    OldMachineTerm::logical_machine_binary(format, Op::$op, x.clone(), right)
                });
                check_order_terms(format, terms.to_vec());
            }
        };
    }
    operation_parity!(signed_add_checking_parity, Int32, Add);
    operation_parity!(signed_subtract_checking_parity, Int32, Subtract);
    operation_parity!(signed_multiply_checking_parity, Int32, Multiply);
    operation_parity!(signed_divide_checking_parity, Int32, Divide);
    operation_parity!(signed_remainder_checking_parity, Int32, Remainder);
    operation_parity!(signed_bitwiseand_checking_parity, Int32, BitwiseAnd);
    operation_parity!(signed_bitwiseor_checking_parity, Int32, BitwiseOr);
    operation_parity!(signed_bitwisexor_checking_parity, Int32, BitwiseXor);
    operation_parity!(unsigned_add_checking_parity, UInt32, Add);
    operation_parity!(unsigned_subtract_checking_parity, UInt32, Subtract);
    operation_parity!(unsigned_multiply_checking_parity, UInt32, Multiply);
    operation_parity!(
        #[cfg(not(feature = "fast-gate"))]
        #[ignore = "nightly: 0.6s in the parallel gate"]
        unsigned_divide_checking_parity,
        UInt32,
        Divide
    );
    operation_parity!(unsigned_remainder_checking_parity, UInt32, Remainder);
    operation_parity!(unsigned_bitwiseand_checking_parity, UInt32, BitwiseAnd);
    operation_parity!(unsigned_bitwiseor_checking_parity, UInt32, BitwiseOr);
    operation_parity!(unsigned_bitwisexor_checking_parity, UInt32, BitwiseXor);

    macro_rules! nested_parity {
        ($(#[$attr:meta])* $name:ident, $format:ident, $outer:ident) => {
            #[test]
            $(#[$attr])*
            fn $name() {
                let _session = crate::kernel::VerificationSession::enter();
                let format = MachineIntegerType::$format;
                let x = OldMachineTerm::var(Variable(997601));
                let y = OldMachineTerm::var(Variable(997602));
                let mut terms = vec![x.clone(), y.clone()];
                for inner in [Op::Add, Op::Subtract, Op::BitwiseXor] {
                    let inner =
                        OldMachineTerm::logical_machine_binary(format, inner, x.clone(), y.clone());
                    for last in [x.clone(), y.clone()] {
                        terms.push(OldMachineTerm::logical_machine_binary(
                            format,
                            Op::$outer,
                            inner.clone(),
                            last,
                        ));
                    }
                }
                check_order_terms(format, terms);
            }
        };
    }
    nested_parity!(signed_nested_add_checking_parity, Int32, Add);
    nested_parity!(signed_nested_subtract_checking_parity, Int32, Subtract);
    nested_parity!(signed_nested_bitwisexor_checking_parity, Int32, BitwiseXor);
    nested_parity!(
        #[cfg(not(feature = "fast-gate"))]
        #[ignore = "nightly: 0.8s in the parallel gate"]
        unsigned_nested_add_checking_parity,
        UInt32,
        Add
    );
    nested_parity!(
        #[cfg(not(feature = "fast-gate"))]
        #[ignore = "nightly: 0.7s in the parallel gate"]
        unsigned_nested_subtract_checking_parity,
        UInt32,
        Subtract
    );
    nested_parity!(
        #[cfg(not(feature = "fast-gate"))]
        #[ignore = "nightly: 0.7s in the parallel gate"]
        unsigned_nested_bitwisexor_checking_parity,
        UInt32,
        BitwiseXor
    );

    #[test]
    fn shared_order_preserves_transitive_constant_contexts() {
        let _session = crate::kernel::VerificationSession::enter();
        let x = OldMachineTerm::var(Variable(997601));
        let y = OldMachineTerm::var(Variable(997602));
        let z = OldMachineTerm::var(Variable(997603));
        let facts = PureFactContext::new()
            .assume_condition_field(StoredConditionTerm::int32_equal(x.clone(), z.clone()), true)
            .assume_condition_field(StoredConditionTerm::int32_equal(z, 1u32.into()), true);
        for format in [MachineIntegerType::Int32, MachineIntegerType::UInt32] {
            for op in [Op::Add, Op::Multiply, Op::BitwiseAnd] {
                let term = OldMachineTerm::logical_machine_binary(format, op, x.clone(), y.clone());
                let root = KernelTermImport::default()
                    .machine_arithmetic(format, &term)
                    .unwrap();
                for bound in [0, 1, 7] {
                    let bound = OldMachineTerm::constant(bound);
                    for relation in [CompareRelation::LessThan, CompareRelation::LessEqual] {
                        let native = StoredConditionTerm::machine_compare(
                            format,
                            relation,
                            term.clone(),
                            bound.clone(),
                        );
                        let shared = condition_for_operand_views(
                            format,
                            relation,
                            [
                                MachineOperandView::Shared(&root),
                                MachineOperandView::Old(&bound),
                            ],
                        );
                        assert_eq!(
                            facts.decide_boolean_operand(shared.producer_view()),
                            facts.decide_boolean_operand(native.producer_view()),
                            "{native:?}"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn shared_zero_addend_order_is_reflexive_without_export() {
        use crate::kernel::{KernelTerm, KernelTermExport, KernelType, SharedMachineIntegerTerm};
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let x = KernelTerm::variable(KernelType::Program(format.program_type()), Variable(997621));
        let zero = KernelTermImport::default()
            .machine_arithmetic(format, &0u32.into())
            .unwrap();
        let sum = KernelTerm::machine_binary_shared(format, Op::Add, [x.clone(), zero]);
        let observed = |root| {
            IntegerTerm::Machine(SharedMachineIntegerTerm::from_shared(format, root).unwrap())
        };
        let query = crate::kernel::IntegerComparisonOperator::LessThan
            .condition(observed(sum), observed(x));
        let exports = KernelTermExport::machine_export_count();
        assert_eq!(
            PureFactContext::new().decide_boolean_operand(query.producer_view()),
            Some(false)
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    mod scaling_tests {
        include!(
            "../../../scaling_tests/kernel/assumptions/condition_reasoning/decision/shared_order_pipeline_tests.rs"
        );
    }
}

#[cfg(test)]
mod shared_equality_dispatch_tests {
    use super::*;
    use crate::kernel::{
        KernelTerm, KernelTermExport, KernelType, MachineBinaryOp as Op, SharedMachineIntegerTerm,
    };

    #[test]
    fn wide_mask_zero_keeps_shared_bounds_and_selected_evidence() {
        use crate::kernel::MachineOperandView as V;
        use crate::kernel::machine_integer::comparison::condition_for_operand_views;
        for mask in [0, 8, 24, 1u64 << 63] {
            for reversed in [false, true] {
                let _session = crate::kernel::VerificationSession::enter();
                let ty = MachineIntegerType::UInt64;
                let x =
                    KernelTerm::variable(KernelType::Program(ty.program_type()), Variable(983001));
                let y =
                    KernelTerm::variable(KernelType::Program(ty.program_type()), Variable(983002));
                let sum = KernelTerm::machine_binary_shared(ty, Op::Add, [x, y]);
                let literal = |n| {
                    crate::kernel::KernelTermImport::default()
                        .machine_arithmetic(ty, &OldMachineTerm::uint64_constant(n))
                        .unwrap()
                };
                let mask_term = literal(mask);
                let operands = if reversed {
                    [mask_term, sum.clone()]
                } else {
                    [sum.clone(), mask_term]
                };
                let masked = KernelTerm::machine_binary_shared(ty, Op::BitwiseAnd, operands);
                let zero = literal(0);
                let condition = condition_for_operand_views(
                    ty,
                    CompareRelation::Equal,
                    [V::Shared(&masked), V::Shared(&zero)],
                );
                let limit = OldMachineTerm::uint64_constant(if mask == 0 {
                    1
                } else {
                    1 << mask.trailing_zeros()
                });
                let guard = condition_for_operand_views(
                    ty,
                    CompareRelation::LessThan,
                    [V::Shared(&sum), V::Old(&limit)],
                );
                let parent = PureFactContext::new();
                let context = parent.clone().assume_condition_field(guard.clone(), true);
                let exports = KernelTermExport::machine_export_count();
                assert_eq!(
                    context.decide_boolean_operand(condition.producer_view()),
                    Some(true)
                );
                let not_equal = crate::kernel::IntegerComparisonOperator::NotEqual.condition(
                    IntegerTerm::Machine(
                        SharedMachineIntegerTerm::from_shared(ty, masked.clone()).unwrap(),
                    ),
                    IntegerTerm::constant_i64(0),
                );
                assert_eq!(
                    context.decide_boolean_operand(not_equal.producer_view()),
                    Some(false)
                );
                let mut used = crate::kernel::eval::pointer_tags::UsedFacts::new();
                assert_eq!(context.decide_citing(&condition, &mut used), Some(true));
                assert!(used.complete);
                if mask != 0 {
                    assert_eq!(used.premises, vec![Proposition::condition_is(guard, true)]);
                    assert_eq!(
                        parent.decide_masked_zero(
                            V::Shared(&masked),
                            V::Shared(&zero),
                            &mut Default::default()
                        ),
                        None
                    );
                } else {
                    assert!(used.premises.is_empty());
                }
                if mask != 0 {
                    let false_guard = condition_for_operand_views(
                        ty,
                        CompareRelation::LessThan,
                        [V::Shared(&sum), V::Old(&limit)],
                    );
                    let refuted = parent.assume_condition_field(false_guard, false);
                    assert_eq!(
                        refuted.decide_masked_zero(
                            V::Shared(&masked),
                            V::Shared(&zero),
                            &mut Default::default()
                        ),
                        None
                    );
                }
                assert_eq!(KernelTermExport::machine_export_count(), exports);
                // The reference path is an explicit test export, after the
                // shared no-export assertion above.
                let native = KernelTermExport::machine(&masked).unwrap();
                assert_eq!(
                    context.decide_masked_zero(
                        V::Old(&native),
                        V::Old(&OldMachineTerm::uint64_constant(0)),
                        &mut Default::default()
                    ),
                    Some(true)
                );
            }
        }
    }

    #[test]
    fn fresh_word_equalities_match_native_proofs_refutations_and_unknowns() {
        let mut leaked = Vec::new();
        for ty in [MachineIntegerType::Int32, MachineIntegerType::UInt32] {
            for case in 0..16 {
                let _session = crate::kernel::VerificationSession::enter();
                let variable =
                    |id| KernelTerm::variable(KernelType::Program(ty.program_type()), Variable(id));
                let x = variable(981001);
                let y = variable(981002);
                let z = variable(981003);
                let add = |a, b| KernelTerm::machine_binary_shared(ty, Op::Add, [a, b]);
                let mul = |a, b| KernelTerm::machine_binary_shared(ty, Op::Multiply, [a, b]);
                let literal = |value| {
                    crate::kernel::KernelTermImport::default()
                        .machine(ty, &OldMachineTerm::constant_at32(ty, value))
                };
                let observe = |root: &KernelTerm| {
                    IntegerTerm::Machine(
                        SharedMachineIntegerTerm::from_shared(ty, root.clone()).unwrap(),
                    )
                };
                let mut sources = Vec::new();
                let product = mul(x.clone(), y.clone());
                let (left, right, expected) = match case {
                    0 => (product.clone(), mul(y.clone(), z.clone()), None),
                    1 => (product.clone(), product.clone(), Some(true)),
                    2 => (
                        add(x.clone(), y.clone()),
                        add(y.clone(), x.clone()),
                        Some(true),
                    ),
                    3 => (
                        add(add(x.clone(), y.clone()), z.clone()),
                        add(x.clone(), add(y.clone(), z.clone())),
                        Some(true),
                    ),
                    4 => (
                        add(product.clone(), literal(1)),
                        product.clone(),
                        Some(false),
                    ),
                    5 => (
                        add(product.clone(), literal(1)),
                        add(product.clone(), literal(2)),
                        Some(false),
                    ),
                    6 => {
                        sources.push(Proposition::condition_is(
                            crate::kernel::IntegerComparisonOperator::LessEqual
                                .condition(observe(&product), observe(&z)),
                            true,
                        ));
                        sources.push(Proposition::condition_is(
                            crate::kernel::IntegerComparisonOperator::GreaterEqual
                                .condition(observe(&product), observe(&z)),
                            true,
                        ));
                        (product.clone(), z.clone(), Some(true))
                    }
                    7 => {
                        sources.push(Proposition::condition_is(
                            crate::kernel::IntegerComparisonOperator::LessThan
                                .condition(observe(&product), observe(&z)),
                            true,
                        ));
                        (product.clone(), z.clone(), Some(false))
                    }
                    8 => {
                        sources.push(Proposition::condition_is(
                            crate::kernel::IntegerComparisonOperator::Equal
                                .condition(observe(&x), observe(&y)),
                            true,
                        ));
                        (
                            add(x.clone(), z.clone()),
                            add(y.clone(), z.clone()),
                            Some(true),
                        )
                    }
                    9 => {
                        sources.push(Proposition::condition_is(
                            crate::kernel::IntegerComparisonOperator::LessEqual
                                .condition(observe(&product), observe(&z)),
                            false,
                        ));
                        (product.clone(), z.clone(), Some(false))
                    }
                    10..=12 => {
                        let value = OldMachineTerm::logical_machine_binary(
                            ty,
                            Op::Multiply,
                            OldMachineTerm::var(Variable(981001)),
                            OldMachineTerm::var(Variable(981002)),
                        );
                        let width = if case == 12 { 8 } else { 4 };
                        sources.push(Proposition::condition_is(
                            StoredConditionTerm::address_offset_equal(
                                &AddressOffset::scale_int32(value, width),
                                &AddressOffset::scale_int32(
                                    OldMachineTerm::var(Variable(981003)),
                                    width,
                                ),
                            ),
                            case != 10,
                        ));
                        (product.clone(), z.clone(), Some(case != 10))
                    }
                    13 => {
                        sources.push(Proposition::condition_is(
                            StoredConditionTerm::signed_greater_equal(
                                OldMachineTerm::var(Variable(981001)),
                                OldMachineTerm::constant(3),
                            ),
                            true,
                        ));
                        sources.push(Proposition::condition_is(
                            StoredConditionTerm::signed_less_equal(
                                OldMachineTerm::var(Variable(981001)),
                                OldMachineTerm::constant(5),
                            ),
                            true,
                        ));
                        for value in [3, 4] {
                            sources.push(Proposition::condition_is(
                                StoredConditionTerm::int32_equal(
                                    OldMachineTerm::var(Variable(981001)),
                                    OldMachineTerm::constant(value),
                                ),
                                false,
                            ));
                        }
                        (x.clone(), literal(5), Some(true))
                    }
                    14 | 15 => {
                        let bound = if case == 14 {
                            crate::kernel::IntegerComparisonOperator::LessEqual
                                .condition(observe(&product), observe(&z))
                        } else {
                            crate::kernel::IntegerComparisonOperator::GreaterEqual
                                .condition(observe(&product), observe(&z))
                        };
                        sources.push(Proposition::condition_is(bound, true));
                        (product.clone(), z.clone(), None)
                    }
                    _ => unreachable!(),
                };
                // Both signedness readings retain observed order sources in
                // the cached graph. Opposite bounds imply equality; a strict
                // bound refutes it. One non-strict bound alone stays unknown.
                let goal = crate::kernel::IntegerComparisonOperator::Equal
                    .condition(observe(&left), observe(&right));
                let exports = KernelTermExport::machine_export_count();
                let context = sources
                    .iter()
                    .fold(PureFactContext::new(), |context, source| {
                        context.assume_proposition(source.clone())
                    });
                let actual = context.decide_boolean_operand(goal.producer_view());
                let exported = KernelTermExport::machine_export_count() - exports;
                if exported != 0 {
                    leaked.push((ty, case, exported));
                }
                // Export only after checking the fresh shared input. A native
                // first run would populate the compatibility cache and hide
                // a conversion in the shared decision route.
                let native = StoredConditionTerm::machine_compare(
                    ty,
                    CompareRelation::Equal,
                    KernelTermExport::machine(&left).unwrap(),
                    KernelTermExport::machine(&right).unwrap(),
                );
                assert_eq!(actual, expected, "shared {ty:?}, case {case}");
                assert_eq!(
                    context.decide_boolean_operand(native.producer_view()),
                    expected,
                    "native {ty:?}, case {case}"
                );
            }
        }
        assert!(leaked.is_empty(), "shared equality exports: {leaked:?}");
    }
    #[test]
    fn offset_equality_sources_do_not_leak_to_sibling_contexts() {
        for truth in [false, true] {
            for width in [0, 4, 8] {
                let _session = crate::kernel::VerificationSession::enter();
                let ty = MachineIntegerType::Int32;
                let x =
                    KernelTerm::variable(KernelType::Program(ty.program_type()), Variable(983001));
                let y =
                    KernelTerm::variable(KernelType::Program(ty.program_type()), Variable(983002));
                let z =
                    KernelTerm::variable(KernelType::Program(ty.program_type()), Variable(983003));
                let product = KernelTerm::machine_binary_shared(ty, Op::Multiply, [x, y]);
                let native_product = OldMachineTerm::logical_machine_binary(
                    ty,
                    Op::Multiply,
                    OldMachineTerm::var(Variable(983001)),
                    OldMachineTerm::var(Variable(983002)),
                );
                let offset = |value| AddressOffset::scaled_int32_node(value, width);
                let source = Proposition::condition_is(
                    StoredConditionTerm::address_offset_equal(
                        &offset(native_product),
                        &offset(OldMachineTerm::var(Variable(983003))),
                    ),
                    truth,
                );
                let observed = |root| {
                    IntegerTerm::Machine(SharedMachineIntegerTerm::from_shared(ty, root).unwrap())
                };
                let goal = crate::kernel::IntegerComparisonOperator::Equal
                    .condition(observed(product.clone()), observed(z.clone()));
                let empty = PureFactContext::new();
                let branch = empty.clone().assume_proposition(source.clone());
                let exports = KernelTermExport::machine_export_count();
                assert_eq!(empty.decide_boolean_operand(goal.producer_view()), None);
                // A zero stride contains no information about the indices.
                // Its false equation is contradictory, not an index disequality.
                if width != 0 || truth {
                    let expected = (width == 4 || (width == 8 && truth)).then_some(truth);
                    assert_eq!(
                        branch.decide_boolean_operand(goal.producer_view()),
                        expected,
                        "width={width}, truth={truth}"
                    );
                }
                assert_eq!(empty.decide_boolean_operand(goal.producer_view()), None);
                assert_eq!(KernelTermExport::machine_export_count(), exports);
                if width != 0 || truth {
                    let native = StoredConditionTerm::int32_equal(
                        KernelTermExport::machine(&product).unwrap(),
                        KernelTermExport::machine(&z).unwrap(),
                    );
                    assert_eq!(
                        branch.decide_boolean_operand(goal.producer_view()),
                        branch.decide_boolean_operand(native.producer_view())
                    );
                }
            }
        }
    }

    mod scaling_tests {
        include!(
            "../../../scaling_tests/kernel/assumptions/condition_reasoning/decision/shared_equality_dispatch_tests.rs"
        );
    }
}

#[cfg(test)]
mod intrinsic_context_tests {
    use super::*;

    #[test]
    fn intrinsic_queries_never_inherit_context_hypotheses() {
        let _session = crate::kernel::VerificationSession::enter();
        let goal = StoredConditionTerm::int32_equal(
            OldMachineTerm::var(Variable(986001)),
            OldMachineTerm::var(Variable(986002)),
        );
        for truth in [true, false] {
            let context = PureFactContext::new().assume_condition_field(goal.clone(), truth);
            assert_eq!(
                context.decide_boolean_operand(goal.producer_view()),
                Some(truth)
            );
            assert_eq!(
                PureFactContext::decide_intrinsic_operand(goal.producer_view()),
                None
            );
        }
    }

    #[test]
    fn intrinsic_read_definitions_follow_growth_restore_and_new_sessions() {
        use crate::kernel::{Address, SymbolicMemory, VerificationSession, intern_memory};
        let check = || {
            let memory = intern_memory(SymbolicMemory::new().with_block("intrinsic", 16));
            let address = Address::symbolic(Variable(986010));
            let value = Address::symbolic(Variable(986011));
            let application = Address::loaded_value(&memory, &address);
            let goal = StoredConditionTerm::written_address_equal(&value.clone(), &application);
            assert_eq!(PureFactContext::decide_intrinsically(&goal), None);
            let before = VerificationSession::capture_state();
            let producer = PureFactContext::new();
            producer
                .equality_graph
                .register_pointer_read_definition(&value, &memory, &address);
            assert_eq!(PureFactContext::decide_intrinsically(&goal), Some(true));
            assert!(VerificationSession::restore_state(&before));
            assert_eq!(PureFactContext::decide_intrinsically(&goal), None);
        };
        for _ in 0..2 {
            let _session = VerificationSession::enter();
            check();
        }
    }
}

#[cfg(test)]
mod shared_singleton_bound_evidence_tests {
    use super::*;

    #[test]
    fn singleton_evidence_keeps_shared_bound_sources_and_requires_their_pins() {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let root = KernelTerm::machine_binary_shared(
            format,
            MachineBinaryOp::Multiply,
            [
                KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(994001)),
                KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(994002)),
            ],
        );
        let observation = SharedMachineIntegerTerm::from_shared(format, root).unwrap();
        let product = IntegerTerm::Machine(observation.clone());
        let x = OldMachineTerm::var(Variable(994003));
        let named = IntegerTerm::from_machine(format, x.clone()).unwrap();
        let lower = Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::LessEqual
                .condition(product.clone(), named.clone()),
            true,
        );
        let upper = Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::LessEqual.condition(named, product.clone()),
            true,
        );
        let pin = Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::Equal
                .condition(product, IntegerTerm::constant_i64(7)),
            true,
        );
        let exports = KernelTermExport::machine_export_count();
        let facts = PureFactContext::new()
            .assume_proposition(lower.clone())
            .assume_proposition(upper.clone())
            .assume_proposition(pin.clone());
        let native_product = OldMachineTerm::written_binary(
            format,
            MachineBinaryOp::Multiply,
            OldMachineTerm::var(Variable(994001)),
            OldMachineTerm::var(Variable(994002)),
        );
        for (source, native_left, native_right) in
            [(&lower, &native_product, &x), (&upper, &x, &native_product)]
        {
            let Proposition::ConditionIs(condition, truth) = source else {
                unreachable!()
            };
            // Keep the graph-only route's admission boundary: a held fact
            // can be available to other indexes without being a graph edge.
            // This query migration must preserve the native answer either way.
            assert_eq!(
                facts.proves_condition_from_derived_order_facts(condition.producer_view(), *truth),
                facts.difference_graph_proves_order(native_left, native_right, false)
            );
            assert!(
                !PureFactContext::new()
                    .proves_condition_from_derived_order_facts(condition.producer_view(), *truth)
            );
        }
        let (value, evidence) = facts
            .signed_constant_evidence(&x)
            .expect("two pinned bounds");
        assert_eq!(value, 7);
        assert!(matches!(
            evidence,
            SignedConstantEvidence::SingletonBounds { .. }
        ));
        let certificate = DirectBitvectorEqualityEvidence::EqualSignedConstants {
            value,
            left: evidence,
            right: SignedConstantEvidence::Constant,
        };
        let seven = OldMachineTerm::constant(7);
        assert!(certificate.checks(&x, &seven, &facts));
        for premises in [
            vec![lower.clone(), upper.clone()],
            vec![lower, pin.clone()],
            vec![upper, pin],
        ] {
            let incomplete = premises
                .into_iter()
                .fold(PureFactContext::new(), |facts, premise| {
                    facts.assume_proposition(premise)
                });
            assert!(!certificate.checks(&x, &seven, &incomplete));
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(!observation.has_boxed_operand());
    }
}

#[cfg(test)]
mod wide_observation_tag_regression {
    use super::*;
    use crate::kernel::{IntegerTerm, KernelTermImport, SharedMachineIntegerTerm};

    #[test]
    fn wide_observation_keeps_tagged_address_equality_rules() {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::UInt64;
        let x = OldMachineTerm::var(Variable(993801));
        let one = OldMachineTerm::uint64_constant(1);
        let next = OldMachineTerm::uint64_add(x.clone(), one.clone());
        let tagged = OldMachineTerm::uint64_add(
            OldMachineTerm::integer_address(Address::symbolic(Variable(993803))),
            one,
        );
        let observed = |value: &OldMachineTerm| {
            IntegerTerm::Machine(
                SharedMachineIntegerTerm::from_shared(
                    format,
                    KernelTermImport::default()
                        .machine_arithmetic(format, value)
                        .unwrap(),
                )
                .unwrap(),
            )
        };
        let source =
            Proposition::condition_is(StoredConditionTerm::uint64_equal(x.clone(), tagged), true);
        let parent = PureFactContext::new();
        let branch = parent.clone().assume_proposition(source.clone());
        let goal = crate::kernel::IntegerComparisonOperator::Equal
            .condition(observed(&x), observed(&next));
        let exports = crate::kernel::KernelTermExport::machine_export_count();
        assert_eq!(
            branch.decide_boolean_operand(goal.producer_view()),
            Some(false)
        );
        assert_eq!(
            branch.decide_boolean_operand(
                crate::kernel::IntegerComparisonOperator::NotEqual
                    .condition(observed(&x), observed(&next))
                    .producer_view()
            ),
            Some(true)
        );
        assert_eq!(parent.decide_boolean_operand(goal.producer_view()), None);
        assert_eq!(
            crate::kernel::KernelTermExport::machine_export_count(),
            exports
        );
    }
}

#[cfg(test)]
mod shared_offset_evidence_tests {
    use super::*;
    use crate::kernel::{
        KernelTerm, KernelTermExport, KernelType, MachineBinaryOp, SharedMachineIntegerTerm,
    };

    fn offset(term: &OldMachineTerm, width: i64) -> AddressOffset {
        let root = KernelTerm::retained_machine_operand(
            MachineIntegerType::Int32,
            MachineOperandView::Old(term),
        );
        AddressOffset::int32_scaled(
            SharedMachineIntegerTerm::from_shared(MachineIntegerType::Int32, root).unwrap(),
            width,
        )
    }

    #[test]
    fn non_machine_equalities_do_not_register_offset_dependencies() {
        let _session = crate::kernel::VerificationSession::enter();
        let source = crate::kernel::IntegerComparisonOperator::Equal.written(
            crate::kernel::IntegerTerm::Variable(Variable(1008150)).into(),
            crate::kernel::IntegerTerm::Variable(Variable(1008151)).into(),
        );
        let facts = PureFactContext::new().assume_condition_field(source, true);
        assert!(
            facts
                .equality_graph
                .admitted
                .scalar_evidence_keys
                .is_empty()
        );
        assert!(facts.equality_graph.admitted.scalar_dependencies.is_empty());
    }

    #[test]
    fn mirrored_offset_premise_replays_without_exporting_the_query() {
        let _session = crate::kernel::VerificationSession::enter();
        let left = AddressOffset::variable(Variable(1008152));
        let right = AddressOffset::variable(Variable(1008153));
        let source = StoredConditionTerm::address_offset_equal(&right.clone(), &left.clone());
        let facts = PureFactContext::new().assume_condition_field(source.clone(), true);
        let _query = StoredConditionTerm::address_offset_equal(&left, &right);
        let evidence = facts
            .pointer_offset_congruence_evidence(&left, &right)
            .unwrap();
        let PointerOffsetCongruenceEvidence::ExactPremise(ref premise) = evidence else {
            panic!("expected the mirrored premise");
        };
        assert_eq!(premise.as_ref(), &Proposition::condition_is(source, true));
        assert!(evidence.checks(&left, &right, &facts));
    }

    #[test]
    fn shared_offset_evidence_preserves_native_sources() {
        let _session = crate::kernel::VerificationSession::enter();
        let x = OldMachineTerm::var(Variable(1008100));
        let y = OldMachineTerm::var(Variable(1008101));
        let z = OldMachineTerm::var(Variable(1008102));
        let a = OldMachineTerm::add(x.clone(), z.clone());
        let b = OldMachineTerm::add(y.clone(), z);
        let cases = [
            vec![(StoredConditionTerm::int32_equal(a.clone(), b.clone()), true)],
            vec![
                (
                    StoredConditionTerm::int32_equal(x.clone(), OldMachineTerm::constant(3)),
                    true,
                ),
                (
                    StoredConditionTerm::int32_equal(y.clone(), OldMachineTerm::constant(3)),
                    true,
                ),
            ],
            vec![
                (
                    StoredConditionTerm::signed_less_equal(x.clone(), y.clone()),
                    true,
                ),
                (
                    StoredConditionTerm::signed_less_than(x.clone(), y.clone()),
                    false,
                ),
            ],
            vec![
                (
                    StoredConditionTerm::signed_greater_equal(x.clone(), y.clone()),
                    true,
                ),
                (
                    StoredConditionTerm::signed_greater_than(x.clone(), y.clone()),
                    false,
                ),
            ],
        ];
        for sources in cases {
            let mut facts = PureFactContext::new();
            for (source, truth) in &sources {
                facts = facts.assume_condition_field(source.clone(), *truth);
            }
            let left = offset(&a, 4);
            let right = offset(&b, 4);
            let exports = KernelTermExport::machine_export_count();
            let evidence = facts
                .pointer_offset_congruence_evidence(&left, &right)
                .expect("original source rule");
            assert!(evidence.checks(&left, &right, &facts));
            let rest = sources[1..]
                .iter()
                .fold(PureFactContext::new(), |rest, (source, truth)| {
                    rest.assume_condition_field(source.clone(), *truth)
                });
            assert!(!evidence.checks(&left, &right, &rest));
            assert!(
                facts
                    .pointer_offset_congruence_evidence(&left, &offset(&b, 8))
                    .is_none()
            );
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }

    #[test]
    fn shared_offset_evidence_keeps_read_states_and_shared_premises() {
        let _session = crate::kernel::VerificationSession::enter();
        let pointer = crate::kernel::SymbolicMemory::global_pointer("offset-evidence");
        let memory = crate::kernel::SymbolicMemory::new().with_block("offset-evidence", 4);
        let read = |memory| {
            crate::kernel::OldMachineTerm::read_named(
                ProgramPoint::at(&(crate::kernel::intern_memory(memory))),
                pointer.clone(),
                crate::kernel::LoadKind::Int32,
            )
        };
        let old = read(memory.clone());
        let new = read(memory.store(
            pointer.clone(),
            crate::kernel::ProgramValue::Int32(OldMachineTerm::constant(7)),
        ));
        let value = OldMachineTerm::var(Variable(1008130));
        let (left, right, changed) = (offset(&old, 4), offset(&value, 4), offset(&new, 4));
        let fact = crate::kernel::IntegerComparisonOperator::Equal.written(
            crate::kernel::IntegerTerm::Machine(
                left.int32_scaled_linear_form().unwrap().0[0].0.clone(),
            )
            .into(),
            crate::kernel::IntegerTerm::Machine(
                right.int32_scaled_linear_form().unwrap().0[0].0.clone(),
            )
            .into(),
        );
        let facts = PureFactContext::new().assume_condition_field(fact, true);
        let exports = KernelTermExport::machine_export_count();
        let proof = facts
            .pointer_offset_congruence_evidence(&left, &right)
            .expect("selected read source");
        assert!(proof.checks(&left, &right, &facts));
        assert!(!proof.checks(&changed, &right, &facts));
        assert!(
            facts
                .pointer_offset_congruence_evidence(&changed, &right)
                .is_none()
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn shared_element_projection_matches_native_syntax_and_wide_refusal() {
        let _session = crate::kernel::VerificationSession::enter();
        let x = OldMachineTerm::var(Variable(1008110));
        let cases = [
            offset(&x, 4),
            offset(&x, -4),
            AddressOffset::raw_add(offset(&x, 4), AddressOffset::constant(8)),
            AddressOffset::constant(-12),
        ];
        for v in cases {
            for width in [0, 1, 4, 8] {
                let native = element_index_from_offset(&v, width);
                let shared = shared_element_index_from_offset(&v, width);
                assert_eq!(shared.map(|v| v.value().clone()), native);
            }
        }
        for unsigned in [false, true] {
            let wide = AddressOffset::scaled_int64_node(x.clone(), 4, unsigned);
            assert!(shared_element_index_from_offset(&wide, 4).is_none());
        }
    }

    mod scaling_tests {
        use super::*;
        include!(
            "../../../scaling_tests/kernel/assumptions/condition_reasoning/shared_offset_evidence.rs"
        );
    }
}

#[cfg(test)]
#[test]
fn float_conversion_checker_rebuild_matches_constant_evaluation() {
    let _session = crate::kernel::VerificationSession::enter();
    let variable = OldMachineTerm::var(Variable(999953));
    let term = OldMachineTerm::opaque_conversion("c_int32_to_float32", variable.clone());
    let empty = PureFactContext::new();
    assert_eq!(empty.simplify_bitvector_under_assumptions(&term), term);
    let facts = empty.assume_condition_field(
        StoredConditionTerm::int32_equal(variable, OldMachineTerm::constant(1)),
        true,
    );
    assert_eq!(
        facts.simplify_bitvector_under_assumptions(&term),
        OldMachineTerm::constant(0x3f800000)
    );
}

#[cfg(test)]
mod recovered_word_cast_tests {
    use super::*;
    use crate::kernel::{PointerIntegerKind, PointerIntegerValue};

    fn word(id: u64) -> OldMachineTerm {
        OldMachineTerm::var(Variable(994_000 + id))
    }

    fn words_equal(a: OldMachineTerm, b: OldMachineTerm) -> Proposition {
        Proposition::condition_is(StoredConditionTerm::uint64_equal(a, b), true)
    }

    /// A cast of a stored word whose complete pointer the memory still holds,
    /// beside a pointer to `other` with the given provenance: the stored
    /// pointer is `$integer-address(stored_word)` into `object`. Each pointer
    /// takes its object as both provenance and bounds owner.
    fn recovered_cast_and(
        stored_word: &OldMachineTerm,
        object: &Address,
        other: &OldMachineTerm,
        other_object: &Address,
    ) -> (Pointer, Pointer) {
        let cell = Address::symbolic(Variable(994_900));
        let pointee = ProgramType::UInt64Pointer;
        let stored = Pointer::new(Address::from_integer_address(stored_word.clone()), pointee)
            .with_provenance(object.clone())
            .with_bounds_owner(Some(object.clone()));
        let complete = ProgramValue::PointerInteger(PointerIntegerValue {
            numeric: Box::new(ProgramValue::UInt64(OldMachineTerm::integer_address(
                stored.address().clone(),
            ))),
            pointer: Box::new(stored),
            kind: PointerIntegerKind::Exact,
        });
        let memory = SymbolicMemory::new().store(cell.clone(), complete);
        let point = ProgramPoint::of_memory(&memory);
        let bits = OldMachineTerm::read_named(
            point.clone(),
            cell.clone(),
            LoadKind::of_type(ProgramType::UInt64).unwrap(),
        );
        let cast =
            Pointer::from_read_at(Address::from_integer_address(bits), pointee, &point, &cell);
        let other = Pointer::new(Address::from_integer_address(other.clone()), pointee)
            .with_provenance(other_object.clone())
            .with_bounds_owner(Some(other_object.clone()));
        (cast, other)
    }

    #[test]
    fn a_recovered_cast_equals_a_same_provenance_pointer_with_an_equal_word() {
        let _session = crate::kernel::VerificationSession::enter();
        let object = Address::symbolic(Variable(994_800));
        let (a, b) = (word(1), word(2));
        let (cast, other) = recovered_cast_and(&a, &object, &b, &object);
        let base = PureFactContext::new();
        assert!(
            crate::kernel::spec::pointer_word_cast::checked_value(&cast, &base).is_some(),
            "the stored complete pointer must be recovered"
        );
        let equal = StoredConditionTerm::written_pointer_equal(&cast, &other);
        assert_eq!(base.decide_boolean_operand(equal.producer_view()), None);
        // A fresh context: queries against `base` register terms that
        // another rule would then decide from, hiding this one.
        let known = PureFactContext::new().assume_proposition(words_equal(a, b));
        // The words are one class, but `$integer-address(a)` and
        // `$integer-address(b)` stay distinct address terms; with matching
        // provenance their equal words decide the pointers equal.
        assert!(
            !known
                .equality_graph
                .are_equal(cast.address(), other.address())
        );
        assert_eq!(
            known.decide_boolean_operand(equal.producer_view()),
            Some(true)
        );
    }

    #[test]
    fn an_equal_word_does_not_decide_pointers_of_different_provenance() {
        let _session = crate::kernel::VerificationSession::enter();
        let (object, elsewhere) = (
            Address::symbolic(Variable(994_801)),
            Address::symbolic(Variable(994_802)),
        );
        let (a, b) = (word(3), word(4));
        let (cast, other) = recovered_cast_and(&a, &object, &b, &elsewhere);
        let known = PureFactContext::new().assume_proposition(words_equal(a, b));
        let equal = StoredConditionTerm::written_pointer_equal(&cast, &other);
        assert_ne!(
            known.decide_boolean_operand(equal.producer_view()),
            Some(true)
        );
    }

    mod scaling_tests {
        use super::*;
        include!(
            "../../../scaling_tests/kernel/assumptions/condition_reasoning/decision/recovered_word_cast_tests.rs"
        );
    }
}
