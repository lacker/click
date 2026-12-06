use super::*;
use crate::kernel::MachineOperandView as V;
use crate::kernel::binary_node;
use crate::kernel::cast_term;
use crate::kernel::constant_u32;
use crate::kernel::{CompareRelation, MachineIntegerType};

/// Only these operand families are compared up to memory resolution.
/// Every other condition is matched by its exact fact identity. The index
/// and the matcher share this classification so an exact-only refusal cannot
/// silently omit a family that the matcher knows how to relate.
#[derive(Clone, Copy)]
enum MemoryMatchOperands<'a> {
    Words(
        MachineIntegerType,
        CompareRelation,
        &'a OldMachineTerm,
        &'a OldMachineTerm,
    ),
    Offsets(&'a AddressOffset, &'a AddressOffset),
    Exact,
}

fn memory_match_operands(condition: &StoredConditionTerm) -> MemoryMatchOperands<'_> {
    condition
        .operand_view()
        .written_offset_operands()
        .map_or(MemoryMatchOperands::Exact, |[left, right]| {
            MemoryMatchOperands::Offsets(left, right)
        })
}

fn stored_word_match_operands(
    condition: &StoredConditionTerm,
) -> Option<(MachineIntegerType, CompareRelation, [&OldMachineTerm; 2])> {
    let view = condition.producer_view();
    let (format @ (MachineIntegerType::Int32 | MachineIntegerType::UInt32), relation, _) =
        view.comparison()?
    else {
        return None;
    };
    let (_, operands) = condition.written_machine_predicate_operands()?;
    Some((format, relation, operands))
}

impl PureFactContext {
    pub(in crate::kernel) fn has_matching_stored_condition_fact_for_memory_resolution(
        &self,
        condition: &StoredConditionTerm,
        value: bool,
    ) -> bool {
        let view = condition.producer_view();
        if view.constant().is_some()
            || view.is_bool_value_form()
            || view.is_value_predicate()
            || view.is_integer_comparison()
            || view.overflow().is_some()
        {
            crate::instrumentation::record_deterministic_work(1);
            return self.condition_facts.stored_value(condition) == Some(value);
        }
        if let Some((format, relation, [left, right])) = stored_word_match_operands(condition) {
            return self.indexed_word_match(format, relation, left, right, value);
        }
        if view.comparison().is_some() {
            crate::instrumentation::record_deterministic_work(1);
            return self.condition_facts.stored_value(condition) == Some(value);
        }
        self.has_matching_condition_fact_for_memory_resolution(condition, value)
    }

    pub(in crate::kernel) fn has_matching_condition_fact_for_memory_resolution(
        &self,
        condition: &StoredConditionTerm,
        value: bool,
    ) -> bool {
        self.indexed_matching_condition_fact_for_memory_resolution(condition, value)
            .unwrap_or(false)
    }

    /// Look for a memory-equivalent fact using the supported indexed routes.
    /// `None` means the query falls outside those routes, not that its
    /// negation holds. The caller deliberately declines instead of searching
    /// the whole ambient context. Explicit proof steps can establish the
    /// required spelling before a call.
    ///
    /// Exact identities and syntactic symmetries use direct lookups. Compound
    /// queries check a singleton under their canonical key. Atomic truth uses
    /// the maintained equality graph. A missing key declines; it never scans
    /// the family's open facts. Every candidate still passes the memory matcher's checks.
    fn indexed_matching_condition_fact_for_memory_resolution(
        &self,
        condition: &StoredConditionTerm,
        value: bool,
    ) -> Option<bool> {
        let operands = memory_match_operands(condition);
        if let MemoryMatchOperands::Words(format, relation, left, right) = operands {
            return Some(self.indexed_word_match(format, relation, left, right, value));
        }
        crate::instrumentation::record_deterministic_work(1);
        let exact = self.condition_facts.get(condition) == Some(&value);
        if exact || matches!(operands, MemoryMatchOperands::Exact) {
            return Some(exact);
        }
        let MemoryMatchOperands::Offsets(left, right) = operands else {
            unreachable!()
        };
        let symmetric = crate::kernel::WrittenPointerEquality::Offset([right, left]);
        crate::instrumentation::record_deterministic_work(1);
        if symmetric.exact_value(&self.condition_facts) == Some(value) {
            return Some(true);
        }
        let key = crate::kernel::assumptions::condition_match_key(condition)?;
        Some(self.singleton_memory_match(&key, operands, value))
    }

    fn indexed_word_match(
        &self,
        format: MachineIntegerType,
        relation: CompareRelation,
        left: &OldMachineTerm,
        right: &OldMachineTerm,
        value: bool,
    ) -> bool {
        let scalar_atom = |term: &OldMachineTerm| match term {
            literal_word if let Some(_) = literal_word.written_word32_bits() => true,
            OldMachineTerm::RetainedVariable(variable) => {
                let variable = variable.variable();
                crate::kernel::eval::registered_load_for_variable(variable).is_none()
            }
            _ => false,
        };
        let atomic = scalar_atom(left) && scalar_atom(right);
        let _checking = atomic.then(|| {
            crate::instrumentation::CheckingWorkScope::new("match atomic memory condition", 1)
        });
        if !atomic {
            let key = crate::kernel::assumptions::word_comparison_match_key(
                format, relation, left, right,
            );
            let target = MemoryMatchOperands::Words(format, relation, left, right);
            if self.singleton_memory_match(&key, target, value) {
                return true;
            }
            // Every admitted word comparison has a side key. With no bucket,
            // there cannot be an exact spelling to find in the ordered fact map.
            // Probe that map only when multiple spellings share the key: an
            // explicit fact can still win when implicit matching is ambiguous.
            if self.condition_facts_by_sides.get(&key).is_none() {
                return false;
            }
        }
        let lookup = |relation, left, right| {
            crate::instrumentation::record_deterministic_work(1);
            self.condition_facts
                .written_comparison_fact(format, relation, left, right)
                .is_some_and(|(_, truth)| truth == value)
        };
        if lookup(relation, left, right) {
            return true;
        }
        let reversed = relation.mirrored();
        if lookup(reversed, right, left) {
            return true;
        }
        if atomic
            && relation != CompareRelation::Equal
            && (self.equality_graph.knows_machine_order(
                format,
                relation,
                [left, right].map(V::Old),
                value,
            ) || self.equality_graph.knows_machine_order(
                format,
                reversed,
                [right, left].map(V::Old),
                value,
            ))
        {
            return true;
        }
        if !atomic {
            return false;
        }
        let key =
            crate::kernel::assumptions::word_comparison_match_key(format, relation, left, right);
        self.singleton_memory_match(
            &key,
            MemoryMatchOperands::Words(format, relation, left, right),
            value,
        )
    }

    fn singleton_memory_match(
        &self,
        key: &crate::kernel::primitives::ConditionMatchKey,
        target: MemoryMatchOperands<'_>,
        value: bool,
    ) -> bool {
        crate::instrumentation::record_deterministic_work(1);
        // Only a unique spelling in the shape bucket supplies an implicit
        // candidate. Check the candidate against the selected memory states.
        self.condition_facts_by_sides.get(key).is_some_and(|facts| {
            facts.len() == 1
                && facts.iter().any(|(fact, truth)| {
                    crate::instrumentation::record_deterministic_work(1);
                    *truth == value
                        && self.memory_operands_match(
                            stored_word_match_operands(&fact.0).map_or_else(
                                || memory_match_operands(&fact.0),
                                |(format, relation, [left, right])| {
                                    MemoryMatchOperands::Words(format, relation, left, right)
                                },
                            ),
                            target,
                        )
                })
        })
    }

    pub(in crate::kernel) fn has_anchored_bitvector_equality_fact_for_memory_resolution(
        &self,
        left: &OldMachineTerm,
        right: &OldMachineTerm,
    ) -> bool {
        let target = StoredConditionTerm::int32_equal(left.clone(), right.clone());
        if self.exact_written_condition_value(&target) == Some(true) {
            return true;
        }
        [left, right].into_iter().any(|endpoint| {
            self.checked_scalar_facts
                .singleton_equality(endpoint)
                .is_some_and(|fact| {
                    let Some((format, relation, [left, right])) =
                        stored_word_match_operands(&target)
                    else {
                        return false;
                    };
                    let target_operands = MemoryMatchOperands::Words(format, relation, left, right);
                    let Some((format, relation, [left, right])) = stored_word_match_operands(fact)
                    else {
                        return false;
                    };
                    fact == &target
                        || self.memory_operands_match(
                            MemoryMatchOperands::Words(format, relation, left, right),
                            target_operands,
                        )
                })
        })
    }

    fn stored_condition_matches_after_memory_resolution(
        &self,
        fact: &StoredConditionTerm,
        target: BooleanOperandView<'_>,
    ) -> bool {
        let view = fact.producer_view();
        if view.overflow().is_some() || target.overflow().is_some() {
            return view.syntax_equal(target);
        }
        if view.is_integer_comparison() || target.is_integer_comparison() {
            return crate::kernel::machine_integer::comparison::written_integer_comparison(
                fact.producer_view(),
            ) == crate::kernel::machine_integer::comparison::written_integer_comparison(
                target,
            );
        }
        if view.comparison().is_some() || target.comparison().is_some() {
            let target = target.stored_field();
            if fact.matches_written_field(&target) {
                return true;
            }
            let (Some((ff, fr, [fl, ft])), Some((tf, tr, [tl, tt]))) = (
                stored_word_match_operands(fact),
                stored_word_match_operands(&target),
            ) else {
                return false;
            };
            return self.memory_operands_match(
                MemoryMatchOperands::Words(ff, fr, fl, ft),
                MemoryMatchOperands::Words(tf, tr, tl, tt),
            );
        }
        fact.exact_syntax_match(target).unwrap_or_else(|| {
            self.condition_matches_after_memory_resolution(fact, &target.stored_field())
        })
    }

    fn condition_matches_after_memory_resolution(
        &self,
        fact: &StoredConditionTerm,
        target: &StoredConditionTerm,
    ) -> bool {
        if fact == target {
            return true;
        }
        self.memory_operands_match(memory_match_operands(fact), memory_match_operands(target))
    }

    fn memory_operands_match(
        &self,
        fact: MemoryMatchOperands<'_>,
        target: MemoryMatchOperands<'_>,
    ) -> bool {
        use MemoryMatchOperands::{Exact, Offsets, Words};
        match (fact, target) {
            (
                Words(_, CompareRelation::Equal, fl, fr),
                Words(_, CompareRelation::Equal, tl, tr),
            ) => {
                bitvector_terms_proven_equal_for_memory_resolution(fl, tl, self)
                    && bitvector_terms_proven_equal_for_memory_resolution(fr, tr, self)
                    || bitvector_terms_proven_equal_for_memory_resolution(fl, tr, self)
                        && bitvector_terms_proven_equal_for_memory_resolution(fr, tl, self)
            }
            (Offsets(fl, fr), Offsets(tl, tr)) => {
                pointer_offsets_proven_equal_for_memory_resolution(fl, tl, self)
                    && pointer_offsets_proven_equal_for_memory_resolution(fr, tr, self)
                    || pointer_offsets_proven_equal_for_memory_resolution(fl, tr, self)
                        && pointer_offsets_proven_equal_for_memory_resolution(fr, tl, self)
            }
            (Words(ff, frel, fl, fr), Words(tf, trel, tl, tr)) if ff == tf => {
                if frel == trel {
                    bitvector_terms_proven_equal_for_memory_resolution(fl, tl, self)
                        && bitvector_terms_proven_equal_for_memory_resolution(fr, tr, self)
                } else if matches!(
                    (frel, trel),
                    (CompareRelation::LessThan, CompareRelation::GreaterThan)
                        | (CompareRelation::GreaterThan, CompareRelation::LessThan)
                        | (CompareRelation::LessEqual, CompareRelation::GreaterEqual)
                        | (CompareRelation::GreaterEqual, CompareRelation::LessEqual)
                ) {
                    bitvector_terms_proven_equal_for_memory_resolution(fl, tr, self)
                        && bitvector_terms_proven_equal_for_memory_resolution(fr, tl, self)
                } else {
                    false
                }
            }
            (Exact, _) | (_, Exact) => false,
            _ => false,
        }
    }

    /// The unique constant this term resolves to through established equality
    /// facts, if any. Does not search other states for a constant.
    pub(in crate::kernel) fn known_signed_constant_after_normalization(
        &self,
        term: &OldMachineTerm,
    ) -> Option<i64> {
        self.signed_constant_after_equality_normalization(term)
    }
}

#[cfg(test)]
mod scaling_tests {
    use super::*;
    include!(
        "../../../scaling_tests/kernel/assumptions/condition_reasoning/selected_conditions.rs"
    );
}

#[cfg(test)]
mod memory_condition_match_tests {
    use super::*;

    fn comparison(
        format: MachineIntegerType,
        relation: CompareRelation,
        left: u64,
        right: u64,
    ) -> StoredConditionTerm {
        crate::kernel::StoredConditionTerm::from_written_machine_comparison(
            format,
            relation,
            [
                &OldMachineTerm::var(Variable(left)),
                &OldMachineTerm::var(Variable(right)),
            ],
        )
    }

    #[test]
    fn memory_condition_matching_keeps_reversed_orders_and_carriers() {
        use CompareRelation::*;
        use MachineIntegerType::*;
        let _session = crate::kernel::VerificationSession::enter();
        for format in [Int32, UInt32] {
            for (relation, reversed) in [
                (LessThan, GreaterThan),
                (LessEqual, GreaterEqual),
                (GreaterThan, LessThan),
                (GreaterEqual, LessEqual),
            ] {
                let context = PureFactContext::new()
                    .assume_condition_field(comparison(Int32, Equal, 960_000, 960_002), true)
                    .assume_condition_field(comparison(Int32, Equal, 960_001, 960_003), true)
                    .assume_condition_field(comparison(format, relation, 960_000, 960_001), true);
                assert!(
                    context.has_matching_stored_condition_fact_for_memory_resolution(
                        &comparison(format, reversed, 960_003, 960_002),
                        true
                    )
                );
                let other_format = if format == Int32 { UInt32 } else { Int32 };
                assert!(
                    !context.has_matching_stored_condition_fact_for_memory_resolution(
                        &comparison(other_format, reversed, 960_003, 960_002),
                        true
                    )
                );
            }
        }
        let words = PureFactContext::new()
            .assume_condition_field(comparison(Int32, Equal, 960_004, 960_005), true);
        assert!(
            words.has_matching_stored_condition_fact_for_memory_resolution(
                &comparison(UInt32, Equal, 960_005, 960_004),
                true
            )
        );
        let offsets = StoredConditionTerm::address_offset_equal(
            &AddressOffset::variable(Variable(960_006)),
            &AddressOffset::variable(Variable(960_007)),
        );
        let reversed = StoredConditionTerm::address_offset_equal(
            &AddressOffset::variable(Variable(960_007)),
            &AddressOffset::variable(Variable(960_006)),
        );
        assert!(
            PureFactContext::new()
                .assume_condition_field(offsets, true)
                .has_matching_stored_condition_fact_for_memory_resolution(&reversed, true)
        );
    }

    #[test]
    fn unsigned_atom_memory_conditions_use_indexed_word_identities() {
        let _session = crate::kernel::VerificationSession::enter();
        let var = |id| OldMachineTerm::var(Variable(id));
        let sum = OldMachineTerm::add(var(996_000), var(996_001));
        let base = PureFactContext::new().assume_condition_field(
            StoredConditionTerm::int32_equal(var(996_001), 0u32.into()),
            true,
        );
        let goal = StoredConditionTerm::unsigned_less_than(var(996_000), var(996_002));
        for value in [false, true] {
            let source = StoredConditionTerm::unsigned_less_than(sum.clone(), var(996_002));
            let held = base.clone().assume_condition_field(source.clone(), value);
            let (format, relation, [left, right]) = goal.written_comparison_operands().unwrap();
            assert!(held.indexed_word_match(format, relation, left, right, value));
            assert!(held.has_matching_stored_condition_fact_for_memory_resolution(&goal, value));
            // Without the zero-addend equality, the predicate cannot transfer.
            let no_zero = PureFactContext::new().assume_condition_field(source.clone(), value);
            assert!(
                !no_zero.has_matching_stored_condition_fact_for_memory_resolution(&goal, value)
            );
            assert!(!held.has_matching_stored_condition_fact_for_memory_resolution(&goal, !value));
            let named = held.clone().assume_condition_field(goal.clone(), value);
            assert!(named.has_matching_stored_condition_fact_for_memory_resolution(&goal, value));
            assert!(!base.has_matching_stored_condition_fact_for_memory_resolution(&goal, value));
            let signed = base.clone().assume_condition_field(
                StoredConditionTerm::signed_less_than(sum.clone(), var(996_002)),
                value,
            );
            assert!(!signed.has_matching_stored_condition_fact_for_memory_resolution(&goal, value));
        }
    }

    #[test]
    fn compound_memory_condition_candidates_preserve_states() {
        let _session = crate::kernel::VerificationSession::enter();
        let memory = SymbolicMemory::new();
        let pointer = Address::symbolic(Variable(999_000));
        let load = |memory: &SymbolicMemory| {
            OldMachineTerm::read_named(
                ProgramPoint::at(&(crate::kernel::intern_memory_ref(memory))),
                Box::new(pointer.clone()),
                crate::kernel::LoadKind::Int32,
            )
        };
        let raw = load(&memory);
        let named =
            OldMachineTerm::var(crate::kernel::eval::load_variable_for_term(&raw).unwrap().0);
        let changed = memory
            .clone()
            .store(pointer.clone(), ProgramValue::Int32(9u32.into()));
        let condition = |kind, term| {
            let left = OldMachineTerm::add(term, 1u32.into());
            let right = OldMachineTerm::var(Variable(999_001));
            match kind {
                0 | 1 => StoredConditionTerm::written_machine_comparison_with_raw_reads(
                    [MachineIntegerType::Int32, MachineIntegerType::UInt32][kind],
                    CompareRelation::LessThan,
                    [V::Old(&left), V::Old(&right)],
                ),
                _ => StoredConditionTerm::address_offset_equal(
                    &AddressOffset::scale_int32(left, 4),
                    &AddressOffset::scale_int32(right, 4),
                ),
            }
        };
        for kind in 0..3 {
            let source = condition(kind, named.clone());
            let goal = condition(kind, raw.clone());
            for value in [false, true] {
                let held = PureFactContext::new().assume_condition_field(source.clone(), value);
                assert!(
                    held.has_matching_stored_condition_fact_for_memory_resolution(&goal, value)
                );
                assert!(
                    !held.has_matching_stored_condition_fact_for_memory_resolution(&goal, !value)
                );
                assert!(
                    !held.has_matching_stored_condition_fact_for_memory_resolution(
                        &condition(kind, load(&changed)),
                        value
                    )
                );
                if kind < 2 {}
            }
            let held = PureFactContext::new().assume_condition_field(source, true);
            if let Some((format, relation, [left, right])) = goal.written_comparison_operands() {
                assert!(held.indexed_word_match(format, relation, left, right, true));
            } else {
                assert_eq!(
                    held.indexed_matching_condition_fact_for_memory_resolution(&goal, true),
                    Some(true)
                );
            }
        }
    }

    #[test]
    fn compound_memory_condition_miss_requires_the_explicit_spelling() {
        let _session = crate::kernel::VerificationSession::enter();
        let var = |id| OldMachineTerm::var(Variable(id));
        let condition = |kind, id| {
            let left = OldMachineTerm::add(var(id), 1u32.into());
            let right = var(999_012);
            match kind {
                0 => StoredConditionTerm::signed_less_than(left, right),
                1 => StoredConditionTerm::unsigned_less_than(left, right),
                _ => StoredConditionTerm::address_offset_equal(
                    &AddressOffset::scale_int32(left, 4),
                    &AddressOffset::scale_int32(right, 4),
                ),
            }
        };
        for kind in 0..3 {
            let source = condition(kind, 999_010);
            let goal = condition(kind, 999_011);
            for value in [false, true] {
                let facts = PureFactContext::new()
                    .assume_condition_field(
                        StoredConditionTerm::int32_equal(var(999_010), var(999_011)),
                        true,
                    )
                    .assume_condition_field(source.clone(), value);
                // The old ambient scan found this equivalent spelling. The
                // fast path deliberately declines; selected-premise reasoning
                // can still establish it before the call needs the exact fact.
                assert!(facts.stored_condition_matches_after_memory_resolution(
                    &source,
                    goal.producer_view()
                ));
                assert!(
                    facts
                        .selected_for_test()
                        .proves_condition_from_selected_facts(goal.producer_view(), value)
                );
                assert!(
                    !facts.has_matching_stored_condition_fact_for_memory_resolution(&goal, value)
                );
                let explicit = facts.assume_condition_field(goal.clone(), value);
                assert!(
                    explicit.has_matching_stored_condition_fact_for_memory_resolution(&goal, value)
                );
                assert!(
                    !explicit
                        .has_matching_stored_condition_fact_for_memory_resolution(&goal, !value)
                );
            }
        }
    }

    #[test]
    fn exact_memory_condition_matching_respects_truth() {
        let _session = crate::kernel::VerificationSession::enter();
        let goal = comparison(
            MachineIntegerType::UInt64,
            CompareRelation::LessThan,
            960_010,
            960_011,
        );
        let parent = PureFactContext::new().assume_condition_field(goal.clone(), true);
        assert!(parent.has_matching_stored_condition_fact_for_memory_resolution(&goal, true));
        assert!(!parent.has_matching_stored_condition_fact_for_memory_resolution(&goal, false));
        let child = PureFactContext::new().assume_condition_field(goal.clone(), false);
        assert!(child.has_matching_stored_condition_fact_for_memory_resolution(&goal, false));
        assert!(!child.has_matching_stored_condition_fact_for_memory_resolution(&goal, true));
        let reversed = comparison(
            MachineIntegerType::UInt64,
            CompareRelation::GreaterThan,
            960_011,
            960_010,
        );
        assert!(
            !parent.has_matching_stored_condition_fact_for_memory_resolution(&reversed, true),
            "this matcher only transports 32-bit comparisons and offsets; wider conditions need exact identity"
        );
    }
}

impl SelectedFacts<'_> {
    pub(crate) fn decide_selected_field(&self, field: &StoredConditionTerm) -> Option<bool> {
        let view = field.producer_view();
        if let Some(result) =
            field.with_written_pointer_equality(|pair| self.decide_selected_pointer(field, pair))
        {
            return result;
        }
        if view.is_integer_comparison() {
            return self.decide_boolean_operand(view);
        }
        if let Some(literal) = view.constant() {
            return self
                .exact_written_condition_value(field)
                .or_else(|| self.known_boolean_field(field))
                .or(Some(literal));
        }
        if let Some((format, relation, operands)) = view.comparison()
            && relation != CompareRelation::Equal
        {
            return self.decide_selected_machine_order(field, format, relation, operands, true);
        }
        if let Some((format, CompareRelation::Equal, [left, right])) =
            field.written_comparison_operands()
        {
            return self.decide_selected_machine_equality(field, format, left, right);
        }
        if let Some([left, right]) = view.written_algebraic_equality() {
            return self
                .known_stored_condition_value(field)
                .or_else(|| self.decide_algebraic_equality(left, right));
        }
        if view.float_predicate().is_some() {
            return self
                .known_stored_condition_value(field)
                .or_else(|| self.decide_selected_fact_or_order(view, true));
        }
        let known = if view.overflow().is_some() {
            self.known_selected_overflow(field)
        } else if view.is_bool_value_form() {
            self.known_boolean_field(field)
        } else {
            return self.decide_selected_condition(field);
        };
        known
            .or_else(|| {
                [true, false]
                    .into_iter()
                    .find(|v| self.proves_condition_from_selected_facts(view, *v))
            })
            .or_else(|| self.decide_boolean_operand(view))
    }

    fn decide_selected_machine_equality(
        &self,
        field: &StoredConditionTerm,
        format: MachineIntegerType,
        left: &OldMachineTerm,
        right: &OldMachineTerm,
    ) -> Option<bool> {
        let view = field.producer_view();
        if let Some(value) = self
            .known_stored_condition_value(field)
            .or_else(|| self.decide_selected_order_prefix(view))
        {
            return Some(value);
        }
        match format {
            MachineIntegerType::Int64 => {
                if let Some(pointer_equality) =
                    StoredConditionTerm::address_equality_as_pointer_equality(left, right)
                {
                    return self.decide_selected_field(&pointer_equality);
                }
                if let Some((pointer, alignment)) = field.as_pointer_alignment() {
                    return self.decide_pointer_alignment(pointer, alignment);
                }
                if self.uint64_values_known_equal(left, right) {
                    return Some(true);
                }
                match (
                    self.wide_constant_from_equalities(left),
                    self.wide_constant_from_equalities(right),
                ) {
                    (Some(left), Some(right)) => Some(left == right),
                    _ => self.decide_uint64_equality_extras(left, right),
                }
            }
            MachineIntegerType::Int32 | MachineIntegerType::UInt32 => {
                let narrowed_constant = |term: &OldMachineTerm| match term {
                    cast_term!(UInt32From64, wide) => self
                        .wide_constant_from_equalities(wide)
                        .map(|bits| bits as u32),
                    _ => term.written_word32_bits().map(constant_u32),
                };
                if let (Some(left), Some(right)) =
                    (narrowed_constant(left), narrowed_constant(right))
                {
                    return Some(left == right);
                }
                if bitvector_terms_proven_equal_for_memory_resolution(left, right, self)
                    || self.proves_condition_from_selected_facts(view, true)
                {
                    Some(true)
                } else if bitvector_same_base_nonzero_const_offset(left, right) {
                    Some(false)
                } else {
                    None
                }
            }
            _ => self.decide_selected_fact_or_order(view, true),
        }
    }

    fn known_boolean_field(&self, field: &StoredConditionTerm) -> Option<bool> {
        let value = self.condition_facts.stored_value(field).or_else(|| {
            [true, false].into_iter().find(|v| {
                self.equality_graph
                    .knows_bool_value(field.producer_view(), *v)
            })
        })?;
        record_implicit_consulted_premises(self, &Proposition::condition_is(field.clone(), value));
        Some(value)
    }

    fn decide_selected_pointer(
        &self,
        field: &StoredConditionTerm,
        pair: WrittenPointerEquality<'_>,
    ) -> Option<bool> {
        let view = field.operand_view();
        if let Some(value) = self
            .known_stored_condition_value(field)
            .or_else(|| self.decide_selected_order_prefix(view))
        {
            return Some(value);
        }
        match pair {
            WrittenPointerEquality::Pointer(_) => self.decide_boolean_operand(view),
            WrittenPointerEquality::Address([left, right]) => {
                if left == right || self.pointers_known_equal(left, right) {
                    Some(true)
                } else if left.addresses_proven_distinct(right) {
                    Some(false)
                } else if left.base == right.base {
                    self.decide_selected_field(&StoredConditionTerm::address_offset_equal(
                        &left.offset,
                        &right.offset,
                    ))
                } else {
                    self.decide_selected_fact_or_order(view, true)
                }
            }
            WrittenPointerEquality::Offset([left, right]) => {
                if self.equality_graph.are_offsets_equal(left, right)
                    || pointer_offsets_proven_equal_for_memory_resolution(left, right, self)
                {
                    Some(true)
                } else {
                    Some(left.as_const()? == right.as_const()?)
                }
            }
        }
    }

    pub(crate) fn decide_selected_condition(
        &self,
        condition: &StoredConditionTerm,
    ) -> Option<bool> {
        self.decide_selected_field(condition)
    }

    fn decide_selected_order_prefix(&self, view: BooleanOperandView<'_>) -> Option<bool> {
        self.decide_small_uint64_index_order(view)
            .or_else(|| self.decide_indexed_greater_equal(view))
            .or_else(|| self.decide_masked_order(view))
            .or_else(|| self.decide_widened_sum_bound(view))
            .or_else(|| self.decide_exact_signed_constant_order(view))
    }

    fn decide_selected_machine_order(
        &self,
        field: &StoredConditionTerm,
        format: MachineIntegerType,
        relation: CompareRelation,
        operands: [V<'_>; 2],
        scan_propositions: bool,
    ) -> Option<bool> {
        let view = field.producer_view();
        if let Some(value) = self
            .known_stored_condition_value(field)
            .or_else(|| self.decide_selected_order_prefix(view))
        {
            return Some(value);
        }
        if format == MachineIntegerType::Int32
            && (relation == CompareRelation::LessThan
                || (scan_propositions
                    && matches!(
                        relation,
                        CompareRelation::LessEqual | CompareRelation::GreaterEqual
                    )))
        {
            let [left, right] = operands.map(V::written_predicate_operand);
            match relation {
                CompareRelation::LessEqual => {
                    if self.selected_increment_preserves_order(&left, &right)
                        || left.add_const_base(1).is_some_and(|base| {
                            self.exact_written_condition_value(
                                &StoredConditionTerm::signed_less_than(
                                    base,
                                    right.as_ref().clone(),
                                ),
                            ) == Some(true)
                        })
                    {
                        return Some(true);
                    }
                }
                CompareRelation::LessThan => {
                    if self.exact_written_condition_value(&StoredConditionTerm::signed_less_than(
                        left.as_ref().clone(),
                        binary_node!(
                            Int32,
                            Add,
                            right.as_ref().clone(),
                            OldMachineTerm::constant(1),
                        ),
                    )) == Some(true)
                        && self.has_exact_bitvector_inequality_after_cancellation(&left, &right)
                    {
                        return Some(true);
                    }
                    if scan_propositions
                        && self
                            .selected_positive_offset_is_proven_above(V::Old(&left), V::Old(&right))
                    {
                        return Some(true);
                    }
                }
                _ => {}
            }
            use crate::kernel::machine_integer::comparison::{
                condition_for_operand_views, positive_decrement_base_of_operands,
            };
            if scan_propositions
                && let Some(base) =
                    positive_decrement_base_of_operands(relation, [V::Old(&left), V::Old(&right)])
            {
                let zero = OldMachineTerm::constant(0);
                let premise = condition_for_operand_views(
                    MachineIntegerType::Int32,
                    CompareRelation::GreaterThan,
                    [base, V::Old(&zero)],
                );
                if self.exact_written_condition_value(&premise) == Some(true) {
                    return Some(true);
                }
            }
        }
        self.decide_selected_fact_or_order(view, scan_propositions)
    }

    fn decide_selected_fact_or_order(
        &self,
        view: BooleanOperandView<'_>,
        scan_propositions: bool,
    ) -> Option<bool> {
        if scan_propositions
            && let Some(value) = [true, false]
                .into_iter()
                .find(|&value| self.proves_condition_from_selected_facts(view, value))
        {
            return Some(value);
        }
        for value in [true, false] {
            if let Some((left, right, strict)) = retained_order_fact(view, value)
                && self.has_selected_order_path(left.operand_view(), right.operand_view(), strict)
            {
                return Some(value);
            }
        }
        // Keep the structural signed-order check out of general memory alias
        // solving, which can re-enter selected proof search.
        if !scan_propositions
            || order_view_at_format(view, true, MachineIntegerType::Int32).is_some()
        {
            PureFactContext::decide_intrinsic_operand(view)
        } else {
            self.decide_boolean_operand(view)
        }
    }

    fn selected_increment_preserves_order(
        &self,
        incremented_lower: &OldMachineTerm,
        incremented_value: &OldMachineTerm,
    ) -> bool {
        let order_facts = self.condition_order_facts();
        order_facts.iter().any(|(lower, value, strict)| {
            if *strict
                || !self.selected_successor_matches(lower.operand_view(), incremented_lower)
                || !self.selected_successor_matches(value.operand_view(), incremented_value)
            {
                return false;
            }
            order_facts
                .iter()
                .any(|(strict_value, _, strict)| *strict && strict_value == value)
        })
    }

    fn selected_successor_matches(&self, lower: V<'_>, incremented: &OldMachineTerm) -> bool {
        if let V::Old(lower) = lower {
            return OldMachineTerm::add(lower.clone(), OldMachineTerm::constant(1)) == *incremented;
        }
        let V::Shared(lower) = lower else {
            unreachable!()
        };
        let one = crate::kernel::KernelTermImport::default()
            .machine(MachineIntegerType::Int32, &OldMachineTerm::constant(1));
        let sum = crate::kernel::KernelTerm::machine_binary_shared(
            MachineIntegerType::Int32,
            crate::kernel::MachineBinaryOp::Add,
            [lower.clone(), one],
        );
        let sum = self.equality_graph.checking_word32_root(&sum, |_| None);
        use super::super::checked_scalar_facts::ScalarOperandKey as Key;
        Key::for_format(MachineIntegerType::Int32, V::Shared(&sum))
            == Key::for_format(MachineIntegerType::Int32, V::Old(incremented))
    }

    fn has_exact_bitvector_inequality_after_cancellation(
        &self,
        left: &OldMachineTerm,
        right: &OldMachineTerm,
    ) -> bool {
        self.exact_written_condition_value(&StoredConditionTerm::int32_equal(
            left.clone(),
            right.clone(),
        )) == Some(false)
            || self
                .condition_facts
                .stored_explicit_input()
                .any(|(condition, value)| {
                    if *value {
                        return false;
                    }
                    let Some((
                        MachineIntegerType::Int32 | MachineIntegerType::UInt32,
                        CompareRelation::Equal,
                        operands,
                    )) = condition.producer_view().comparison()
                    else {
                        return false;
                    };
                    let [fact_left, fact_right] = operands.map(V::written_predicate_operand);
                    let Some((fact_left, fact_right)) =
                        bitvector_equality_after_additive_cancellation(&fact_left, &fact_right)
                    else {
                        return false;
                    };
                    (&fact_left == left && &fact_right == right)
                        || (&fact_left == right && &fact_right == left)
                })
    }

    fn decide_selected_field_without_propositions(
        &self,
        field: &StoredConditionTerm,
    ) -> Option<bool> {
        let view = field.producer_view();
        if view.is_integer_comparison() {
            return self.decide_boolean_operand(view);
        }
        if let Some(literal) = view.constant() {
            return self
                .exact_written_condition_value(field)
                .or_else(|| self.known_boolean_field(field))
                .or(Some(literal));
        }
        if view.overflow().is_some() {
            return self
                .known_selected_overflow(field)
                .or_else(|| PureFactContext::decide_intrinsic_operand(view));
        }
        if view.is_bool_value_form() {
            return self
                .known_boolean_field(field)
                .or_else(|| PureFactContext::intrinsic_context().decide_boolean_operand(view));
        }
        if let Some((format, relation, operands)) = view.comparison()
            && relation != CompareRelation::Equal
        {
            return self.decide_selected_machine_order(field, format, relation, operands, false);
        }
        if view.comparison().is_some() || field.pointer_equality().is_some() {
            return self
                .known_stored_condition_value(field)
                .or_else(|| self.decide_selected_order_prefix(view))
                .or_else(|| self.decide_selected_fact_or_order(view, false));
        }
        self.decide_selected_condition_without_propositions(field)
    }

    fn decide_selected_condition_without_propositions(
        &self,
        condition: &StoredConditionTerm,
    ) -> Option<bool> {
        if let Some(value) = self.known_condition_value(condition) {
            return Some(value);
        }
        let view = condition.operand_view();
        self.decide_selected_order_prefix(view)
            .or_else(|| self.decide_selected_fact_or_order(view, false))
    }

    fn proves_condition_from_selected_facts(
        &self,
        condition: BooleanOperandView<'_>,
        value: bool,
    ) -> bool {
        let Some(_proof) = SelectedFactReasoningGuard::enter(condition, value) else {
            return false;
        };
        // A slow-part scan: only `close()` reaches this, and a certificate
        // runs it again over the step's retained premises alone.
        self.condition_facts
            .stored_explicit_input()
            .any(|(fact, fact_value)| {
                *fact_value == value
                    && self.stored_condition_matches_after_memory_resolution(fact, condition)
            })
            || self.prop_facts.scan_explicit_input().any(|proposition| {
                self.selected_proposition_proves_condition(proposition, condition, value)
            })
    }

    fn selected_proposition_proves_condition(
        &self,
        proposition: &Proposition,
        condition: BooleanOperandView<'_>,
        value: bool,
    ) -> bool {
        match proposition {
            Proposition::ConditionIs(fact, fact_value) => {
                *fact_value == value
                    && self.stored_condition_matches_after_memory_resolution(fact, condition)
            }
            Proposition::And(left, right) => {
                self.selected_proposition_proves_condition(left, condition, value)
                    || self.selected_proposition_proves_condition(right, condition, value)
            }
            Proposition::Implies(left, right) => {
                // Reject implications whose conclusion cannot establish the
                // target before proving their (potentially expensive)
                // antecedent against the whole context.
                self.selected_proposition_proves_condition(right, condition, value)
                    && self.proves_selected_proposition(left)
            }
            Proposition::ForAll { body, .. } => {
                self.selected_proposition_proves_condition(body, condition, value)
                    || self
                        .forall_instantiations_for_condition_view(proposition, condition)
                        .iter()
                        .any(|instance| {
                            self.selected_proposition_proves_condition(instance, condition, value)
                        })
            }
            _ => false,
        }
    }

    fn proves_selected_proposition(&self, proposition: &Proposition) -> bool {
        if solve_builtin_prop(proposition) {
            return true;
        }
        match proposition {
            Proposition::ConditionIs(condition, value) => {
                self.decide_selected_field_without_propositions(condition) == Some(*value)
            }
            Proposition::And(left, right) => {
                self.proves_selected_proposition(left) && self.proves_selected_proposition(right)
            }
            Proposition::Not(body) => match body.as_ref() {
                Proposition::ConditionIs(condition, value) => {
                    self.decide_selected_field_without_propositions(condition) == Some(!*value)
                }
                _ => self.prop_facts.contains(proposition),
            },
            _ => self.proves_exact(proposition),
        }
    }

    fn has_selected_order_path(&self, left: V<'_>, right: V<'_>, require_strict: bool) -> bool {
        let mut order_facts = self.condition_order_facts().as_ref().clone();
        let guard = crate::kernel::machine_integer::comparison::condition_for_operand_views(
            MachineIntegerType::Int32,
            CompareRelation::LessThan,
            [left, right],
        );
        self.collect_quantified_order_facts_for_condition(guard.producer_view(), &mut order_facts);
        let mut stack = vec![(retain_order_operand(left), false)];
        let mut seen = BTreeSet::new();
        while let Some((current, strict_so_far)) = stack.pop() {
            if !seen.insert((current.clone(), strict_so_far)) {
                continue;
            }
            if let Some(connection_strict) =
                self.selected_order_path_connection(current.operand_view(), right)
                && (!require_strict || strict_so_far || connection_strict)
            {
                return true;
            }
            for (edge_left, edge_right, edge_strict) in order_facts.iter() {
                if let Some(connection_strict) = self.selected_order_path_connection(
                    current.operand_view(),
                    edge_left.operand_view(),
                ) {
                    stack.push((
                        edge_right.clone(),
                        strict_so_far || connection_strict || *edge_strict,
                    ));
                }
            }
        }
        false
    }

    fn selected_positive_offset_is_proven_above(&self, base: V<'_>, term: V<'_>) -> bool {
        let Some((term_base, addend)) = term.int32_add_const_parts() else {
            return false;
        };
        if !self.selected_bitvector_terms_equal(term_base, base)
            || nonnegative_int32_value(addend).is_none_or(|value| value <= 0)
        {
            return false;
        }
        // A selected strict upper bound makes the existing +1 rule safe.
        addend == 1
            && self
                .condition_facts
                .stored_explicit_input()
                .any(|(condition, value)| {
                    *value
                        && order_view_at_format(
                            condition.producer_view(),
                            true,
                            MachineIntegerType::Int32,
                        )
                        .is_some_and(|view| {
                            view.relation == crate::kernel::machine_integer::Relation::Less
                                && self.selected_bitvector_terms_equal(
                                    view.operands[0].operand_view(),
                                    base,
                                )
                        })
                })
    }

    fn selected_order_path_connection(&self, left: V<'_>, right: V<'_>) -> Option<bool> {
        if self.selected_bitvector_terms_equal(left, right) {
            return Some(false);
        }
        if self.selected_positive_offset_is_proven_above(left, right) {
            return Some(true);
        }
        let left = self.known_signed_constant_after_normalization_view(left)?;
        let right = self.known_signed_constant_after_normalization_view(right)?;
        (left <= right).then_some(left < right)
    }

    fn selected_bitvector_terms_equal(&self, left: V<'_>, right: V<'_>) -> bool {
        use crate::kernel::machine_integer::comparison::{
            structural_comparison_from_integer_operands, written_integer_comparison,
        };
        if self.bitvector_terms_equal_for_transport_views(left, right) {
            return true;
        }
        self.condition_facts
            .stored_explicit_input()
            .any(|(condition, value)| {
                if !*value {
                    return false;
                }
                let Some(view) = written_integer_comparison(condition.operand_view())
                    .and_then(|(operator, operands)| {
                        structural_comparison_from_integer_operands(
                            operator,
                            operands.each_ref(),
                            true,
                        )
                    })
                    .filter(|view| {
                        matches!(
                            view.format,
                            MachineIntegerType::Int32 | MachineIntegerType::UInt32
                        ) && view.relation == crate::kernel::machine_integer::Relation::Equal
                    })
                else {
                    return false;
                };
                let [a, b] = view.operands.each_ref().map(|p| p.operand_view());
                self.bitvector_terms_equal_for_transport_views(left, a)
                    && self.bitvector_terms_equal_for_transport_views(right, b)
                    || self.bitvector_terms_equal_for_transport_views(left, b)
                        && self.bitvector_terms_equal_for_transport_views(right, a)
            })
    }
}

#[cfg(test)]
#[test]
fn selected_overflow_guards_keep_cited_antecedents_and_restricted_lookup() {
    let _session = crate::kernel::VerificationSession::enter();
    let left = OldMachineTerm::var(Variable(997214));
    let right = OldMachineTerm::var(Variable(997215));
    let guard = StoredConditionTerm::signed_add_overflows(left.clone(), right.clone());
    let goal = StoredConditionTerm::signed_subtract_overflows(left, right);
    let source = Proposition::condition_is(guard.clone(), false);
    let implication = Proposition::Implies(
        Box::new(source.clone()),
        Box::new(Proposition::condition_is(goal.clone(), false)),
    );
    let with_implication = |mut context: PureFactContext| {
        // Leave the consequent under its implication so the two selected
        // readers differ only in whether they can read proposition facts.
        context.prop_facts.insert(implication.clone());
        context
    };
    let missing = with_implication(PureFactContext::new());
    assert_eq!(
        missing.selected_for_test().decide_selected_field(&goal),
        None
    );
    let context = with_implication(PureFactContext::new().assume_proposition(source.clone()));
    let selected = context.selected_for_test();
    assert_eq!(
        selected.decide_selected_field_without_propositions(&goal),
        None
    );
    let (result, premises) = crate::kernel::collect_consulted_premises(|| {
        crate::kernel::capture_implicit_consulted_premises(|| selected.decide_selected_field(&goal))
    });
    assert_eq!(result, Some(false));
    assert_eq!(premises, [source]);
}

#[cfg(test)]
mod checking_attribution_tests {
    use super::*;
    use crate::instrumentation::{self, TacticEvent, TacticWorkLimits, VerificationEvent};

    #[test]
    fn atomic_condition_check_and_search_exhaustion_have_distinct_reports() {
        for expensive_check in [true, false] {
            let _session = crate::kernel::VerificationSession::enter();
            instrumentation::with_tactic_work_limits(
                TacticWorkLimits {
                    simple: if expensive_check { 1 } else { 10 },
                    smart: 20,
                    control: 20,
                },
                || {
                    instrumentation::collect(|| {
                        let tactic = TacticEvent {
                            source_tactic_path: None,
                            claim: "condition_budget".into(),
                            tactic_index: 0,
                            tactic_name: "solve".into(),
                            class: "smart".into(),
                            statement_index: 3,
                            source_index: 4,
                        };
                        instrumentation::emit(VerificationEvent::TacticStarted(tactic.clone()));
                        let context = PureFactContext::new();
                        let query = StoredConditionTerm::signed_less_than(
                            OldMachineTerm::var(Variable(945_000)),
                            OldMachineTerm::var(Variable(945_001)),
                        );
                        let (_, work) = instrumentation::measure_deterministic_work(|| {
                            for _ in 0..if expensive_check { 1 } else { 8 } {
                                assert!(
                                    !context
                                        .has_matching_stored_condition_fact_for_memory_resolution(
                                            &query, true
                                        )
                                );
                            }
                        });
                        let message = instrumentation::deadline_context();
                        if expensive_check {
                            assert_eq!(work, 3);
                            assert!(
                                message.contains("match atomic memory condition")
                                    && message.contains("engine performance defect"),
                                "{message}"
                            );
                            assert!(
                                message.contains("solve") && message.contains("source tactic 4"),
                                "{message}"
                            );
                        } else {
                            assert_eq!(work, 24);
                            assert!(message.contains("smart search is heuristic"), "{message}");
                            assert!(!message.contains("engine performance defect"), "{message}");
                        }
                        instrumentation::emit(VerificationEvent::TacticFailed(tactic));
                    });
                },
            );
        }
    }
}

#[cfg(test)]
mod retained_order_tests {
    use super::*;
    use crate::kernel::machine_integer::comparison::condition_for_operand_views;
    use crate::kernel::{KernelTerm, KernelTermExport, KernelType, MachineBinaryOp};

    fn root(id: u64) -> KernelTerm {
        let x = KernelTerm::variable(
            KernelType::Program(MachineIntegerType::Int32.program_type()),
            Variable(id),
        );
        KernelTerm::machine_binary_shared(
            MachineIntegerType::Int32,
            MachineBinaryOp::Multiply,
            [x.clone(), x],
        )
    }
    fn bound(a: &KernelTerm, b: &KernelTerm, strict: bool) -> StoredConditionTerm {
        condition_for_operand_views(
            MachineIntegerType::Int32,
            if strict {
                CompareRelation::LessThan
            } else {
                CompareRelation::LessEqual
            },
            [V::Shared(a), V::Shared(b)],
        )
    }
    #[test]
    fn selected_order_replay_reads_raw_comparison_mirrors_in_both_modes() {
        let _session = crate::kernel::VerificationSession::enter();
        let [a, b] = [root(993504), root(993505)];
        let query = KernelTerm::boolean_comparison_raw(
            MachineIntegerType::Int32,
            CompareRelation::LessThan,
            [a.clone(), b.clone()],
        );
        let mirror = KernelTerm::boolean_comparison_raw(
            MachineIntegerType::Int32,
            CompareRelation::GreaterThan,
            [b, a],
        );
        let queried = StoredConditionTerm::from_root(query.clone()).unwrap();
        let mirror = StoredConditionTerm::from_root(mirror).unwrap();
        let parent = PureFactContext::new();
        for value in [true, false] {
            let branch = parent.clone().assume_condition_field(mirror.clone(), value);
            let selected = branch.selected_for_test();
            assert_eq!(selected.decide_selected_field(&queried), Some(value));
            assert_eq!(
                selected.decide_selected_field_without_propositions(&queried),
                Some(value)
            );
        }
        let unselected = parent.selected_for_test();
        assert_eq!(unselected.decide_selected_field(&queried), None);
        assert_eq!(
            unselected.decide_selected_field_without_propositions(&queried),
            None
        );
    }

    #[test]
    fn selected_shared_paths_preserve_strictness_and_branch_scope_without_export() {
        let _session = crate::kernel::VerificationSession::enter();
        let [a, b, c] = [root(993501), root(993502), root(993503)];
        let exports = KernelTermExport::machine_export_count();
        let parent = PureFactContext::new().assume_condition_field(bound(&a, &b, true), true);
        let child = parent
            .clone()
            .assume_condition_field(bound(&b, &c, false), true);
        assert!(child.selected_for_test().has_selected_order_path(
            V::Shared(&a),
            V::Shared(&c),
            true
        ));
        assert!(!child.selected_for_test().has_selected_order_path(
            V::Shared(&c),
            V::Shared(&a),
            false
        ));
        assert!(!parent.selected_for_test().has_selected_order_path(
            V::Shared(&a),
            V::Shared(&c),
            false
        ));
        let weak = PureFactContext::new()
            .assume_condition_field(bound(&a, &b, false), true)
            .assume_condition_field(bound(&b, &c, false), true);
        assert!(weak.selected_for_test().has_selected_order_path(
            V::Shared(&a),
            V::Shared(&c),
            false
        ));
        assert!(!weak.selected_for_test().has_selected_order_path(
            V::Shared(&a),
            V::Shared(&c),
            true
        ));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn derived_shared_bounds_require_the_selected_guard() {
        let _session = crate::kernel::VerificationSession::enter();
        let [a, b] = [root(993511), root(993512)];
        let guard = StoredConditionTerm::int32_equal(
            OldMachineTerm::var(Variable(993513)),
            OldMachineTerm::constant(7),
        );
        let source = Proposition::Implies(
            Box::new(Proposition::condition_is(guard.clone(), true)),
            Box::new(Proposition::condition_is(bound(&a, &b, true), true)),
        );
        let empty = PureFactContext::new();
        let exports = KernelTermExport::machine_export_count();
        let mut facts = Vec::new();
        empty.collect_derived_order_facts_from_proposition(&source, &mut facts);
        assert!(facts.is_empty());
        let allowed = empty.clone().assume_condition_field(guard, true);
        allowed.collect_derived_order_facts_from_proposition(&source, &mut facts);
        assert_eq!(facts.len(), 1);
        assert_eq!(
            facts[0],
            retained_order_fact(bound(&a, &b, true).producer_view(), true).unwrap()
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
    #[test]
    fn finite_quantified_shared_bounds_keep_the_instantiated_operands() {
        let _session = crate::kernel::VerificationSession::enter();
        let ty = MachineIntegerType::Int32;
        let [a, b] = [root(993541), root(993542)];
        let k = Variable(993543);
        let binder = KernelTerm::variable(KernelType::Program(ty.program_type()), k);
        let body = KernelTerm::machine_binary_shared(ty, MachineBinaryOp::Add, [a.clone(), binder]);
        let guard = Proposition::And(
            Box::new(Proposition::condition_is(
                StoredConditionTerm::signed_less_equal(
                    OldMachineTerm::constant(0),
                    OldMachineTerm::var(k),
                ),
                true,
            )),
            Box::new(Proposition::condition_is(
                StoredConditionTerm::signed_less_than(
                    OldMachineTerm::var(k),
                    OldMachineTerm::constant(2),
                ),
                true,
            )),
        );
        let source = crate::kernel::quantifiers::test_forall(
            Default::default(),
            k,
            Sort::ProgramInt32,
            Proposition::Implies(
                Box::new(guard),
                Box::new(Proposition::condition_is(bound(&body, &b, false), true)),
            ),
        );
        let context = PureFactContext::new();
        let exports = KernelTermExport::machine_export_count();
        let mut facts = Vec::new();
        context.collect_finite_forall_order_facts(&source, &mut facts);
        assert_eq!(facts.len(), 2);
        for (index, (left, right, strict)) in facts.iter().enumerate() {
            let value = crate::kernel::KernelTermImport::default()
                .machine(ty, &OldMachineTerm::constant(index as u32));
            let expected =
                KernelTerm::machine_binary_shared(ty, MachineBinaryOp::Add, [a.clone(), value]);
            assert!(!strict);
            assert!(context.bitvector_terms_equal_for_transport_views(
                left.operand_view(),
                V::Shared(&expected)
            ));
            assert!(
                context
                    .bitvector_terms_equal_for_transport_views(right.operand_view(), V::Shared(&b))
            );
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}
