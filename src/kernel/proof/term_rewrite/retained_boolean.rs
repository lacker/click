//! Bounded retained Boolean value rewriting on the active substitution scope.
//! Scalar predicate leaves and native whole-condition lookup modes are admitted
//! separately; an unsupported common guard is never exported as a fallback.
use super::*;
use std::cell::RefCell;

impl TermRewrite<'_> {
    pub(super) fn rewrite_boolean_variable(&mut self, variable: Variable) -> StoredConditionTerm {
        let field = StoredConditionTerm::variable(variable);
        if !self.begin_stored_condition_visit(&field) {
            return StoredConditionTerm::constant(false);
        }
        let replacement = self
            .typed_variables
            .as_ref()
            .and_then(|replacements| replacements.program_values.get(&variable));
        if !self.scope.program_values.contains_key(&variable)
            && let Some(TypedProgramValueReplacement::Bitvector(word)) = replacement
            && let Some(condition) = word.bool_cast_operand()
        {
            self.changed = true;
            return condition.clone();
        }
        if let Some(value) = self.cited_logical_value(&field) {
            return StoredConditionTerm::constant(value);
        }
        if let Some((from, to)) = self.condition_exact
            && field.producer_view().syntax_equal(from)
        {
            self.changed = true;
            return to.stored_field();
        }
        if let Some(collected) = &mut self.collected_conditions {
            collected.push(field.clone());
        }
        if let Some(mapped) = self.scope.program_values.get(&variable) {
            return StoredConditionTerm::variable(*mapped);
        }
        if let Some(TypedProgramValueReplacement::Bitvector(word)) = replacement {
            self.changed = true;
            return StoredConditionTerm::truth_of_bool_word(word);
        }
        field
    }

    pub(super) fn rewrite_boolean_literal(
        &mut self,
        field: &StoredConditionTerm,
    ) -> StoredConditionTerm {
        if !self.begin_stored_condition_visit(field) {
            return StoredConditionTerm::constant(false);
        }
        if let Some(value) = self.cited_logical_value(field) {
            return StoredConditionTerm::constant(value);
        }
        if let Some((from, to)) = self.condition_exact
            && field.producer_view().syntax_equal(from)
        {
            self.changed = true;
            return to.stored_field();
        }
        field.clone()
    }

    pub(in crate::kernel::proof) fn rewrite_boolean_field(
        &mut self,
        field: &StoredConditionTerm,
    ) -> Option<StoredConditionTerm> {
        let exact = self.condition_exact;
        let view = field.producer_view();
        if view.constant().is_some() {
            return Some(self.rewrite_boolean_literal(field));
        }
        if let Some(variable) = view.variable() {
            return Some(self.rewrite_boolean_variable(*variable));
        }
        let traverse = field.available_written().is_none() && view.is_bool_value_form();
        if !traverse && exact.is_none() && self.algebraic.is_none() {
            return None;
        }
        if view.call_name().is_some() {
            return self.rewrite_stored_boolean_call(field);
        }
        // Pointer substitution has its own ordered, written operand comparison.
        // An exact replacement at any other leaf can retain the producer of
        // the replacement even when the subject itself has native spelling.
        if !traverse
            && (field.pointer_equality().is_some()
                || exact.is_none_or(|(_, to)| !to.is_bool_value_form()))
        {
            return None;
        }
        if !self.source_variables_reserved {
            let mut variables = self.new_carrier_variables();
            collect_stored_condition_carriers(field, &mut variables);
            self.reserve_source_variables(variables);
        }
        if let Some((from, to)) = exact
            && view.syntax_equal(from)
        {
            if !self.begin_stored_condition_visit(field) {
                return Some(StoredConditionTerm::constant(false));
            }
            self.changed = true;
            return Some(to.stored_field());
        }
        if !traverse {
            return None;
        }
        let root = field.root()?;
        let rewrite = RefCell::new(self);
        let result = root.map_boolean_with_connectives_cached(
            |term| {
                let mut rewrite = rewrite.borrow_mut();
                let view = BooleanOperandView::Shared(term);
                if matches!(
                    term.node(),
                    KernelTermNode::BoolIf { .. } | KernelTermNode::BoolEqual { .. }
                ) && (rewrite.logical_conditions.is_some() || rewrite.cited_conditions.is_some())
                    && let Some(value) = rewrite.cited_logical_value(&view.stored_field())
                {
                    if !rewrite.begin_condition_visit() {
                        return Some(KernelTerm::boolean_literal(false));
                    }
                    return Some(KernelTerm::boolean_literal(value));
                }
                let (from, to) = exact?;
                if term == root || !view.syntax_equal(from) {
                    return None;
                }
                if !rewrite.begin_condition_visit() {
                    return Some(KernelTerm::boolean_literal(false));
                }
                rewrite.changed = true;
                Some(to.stored_field().kernel_operand())
            },
            |leaf| {
                let mut rewrite = rewrite.borrow_mut();
                if matches!(leaf.node(), KernelTermNode::BoolLiteral(_)) {
                    let field = BooleanOperandView::Shared(leaf).stored_field();
                    return Ok(rewrite.rewrite_boolean_literal(&field).kernel_operand());
                }
                if let KernelTermNode::Variable(variable) = leaf.node() {
                    return Ok(rewrite.rewrite_boolean_variable(*variable).kernel_operand());
                }
                if let KernelTermNode::Call { .. } = leaf.node() {
                    let field = BooleanOperandView::Shared(leaf).stored_field();
                    return rewrite
                        .rewrite_stored_boolean_call(&field)
                        .map(|result| result.kernel_operand())
                        .ok_or(());
                }
                if matches!(leaf.node(), KernelTermNode::IntegerCompare { .. }) {
                    let field = BooleanOperandView::Shared(leaf).stored_field();
                    return rewrite
                        .rewrite_stored_integer_comparison(&field)
                        .map(|result| result.kernel_operand())
                        .ok_or(());
                }
                if matches!(leaf.node(), KernelTermNode::BoolCompare { .. }) {
                    let field = BooleanOperandView::Shared(leaf).stored_field();
                    return rewrite
                        .rewrite_stored_machine_comparison(&field)
                        .map(|result| result.kernel_operand())
                        .ok_or(());
                }
                if let Some(rewritten) =
                    rewrite.rewrite_float_predicate(BooleanOperandView::Shared(leaf))
                {
                    return Ok(rewritten.kernel_operand());
                }
                if let Some(rewritten) =
                    rewrite.rewrite_stored_overflow(BooleanOperandView::Shared(leaf))
                {
                    return Ok(rewritten.kernel_operand());
                }
                let written = KernelTermExport::condition(leaf).map_err(|_| ())?;
                let rewritten = rewrite.condition(&written);
                Ok(KernelTermImport::for_exact_field_inputs().stored_condition(&rewritten))
            },
            |term, children| {
                let mut rewrite = rewrite.borrow_mut();
                if !rewrite.begin_condition_visit() {
                    return Err(());
                }
                if let Some(collected) = &mut rewrite.collected_conditions {
                    collected.extend(
                        term.children()
                            .iter()
                            .map(BooleanOperandView::Shared)
                            .filter(|view| view.constant().is_none() && !view.is_bool_value_form())
                            .map(BooleanOperandView::stored_field),
                    );
                }
                let raw = rewrite.integer_exact.is_some();
                let result = match (term.node(), children) {
                    (KernelTermNode::BoolIf { .. }, [guard, yes, no]) if raw => {
                        KernelTerm::boolean_if_raw([guard.clone(), yes.clone(), no.clone()])
                    }
                    (KernelTermNode::BoolEqual { .. }, [left, right]) if raw => {
                        KernelTerm::boolean_equal_raw([left.clone(), right.clone()])
                    }
                    (KernelTermNode::BoolIf { .. }, [guard, yes, no]) => KernelTerm::boolean_if([
                        common_boolean::folded_shared_machine_condition(guard.clone()),
                        yes.clone(),
                        no.clone(),
                    ]),
                    (KernelTermNode::BoolEqual { .. }, [left, right]) => {
                        KernelTerm::boolean_equal([left.clone(), right.clone()])
                    }
                    _ => return Err(()),
                };
                if (rewrite.logical_conditions.is_some()
                    || rewrite.cited_conditions.is_some()
                    || rewrite.conditions.is_some_and(|facts| !facts.is_empty()))
                    && result != *term
                    && let Some(value) = rewrite
                        .cited_logical_value(&BooleanOperandView::Shared(&result).stored_field())
                {
                    return Ok(KernelTerm::boolean_literal(value));
                }
                Ok(result)
            },
        );
        match result {
            Ok(result) => StoredConditionTerm::from_root(result),
            Err(()) if rewrite.borrow().checked_work_exhausted() => {
                Some(StoredConditionTerm::constant(false))
            }
            Err(()) => None,
        }
    }

    #[allow(dead_code)] // Activated after the remaining Term node families.
    pub(in crate::kernel) fn shared_boolean_operand(
        &mut self,
        root: &KernelTerm,
    ) -> Option<KernelTerm> {
        if root.ty() != &KernelType::Bool {
            return None;
        }
        if matches!(
            root.node(),
            KernelTermNode::BoolIf { .. } | KernelTermNode::BoolEqual { .. }
        ) && (self.condition_exact.is_some()
            || self.conditions.is_some()
            || self.cited_conditions.is_some()
            || self.collected_conditions.is_some())
        {
            // Native lookup precedes descent, including at internal guards.
            // Its retained dispatch must be implemented before admitting it.
            return None;
        }
        self.reserve_shared_rewrite_variables_once(root)?;
        if self.checked_work_exhausted() {
            return None;
        }
        // Both callbacks share this exact active scope. The traversal's local
        // node memo retains common connectives and avoids unfolding DAGs.
        let memo = self
            .shared_machine_cache
            .get_or_insert_with(Default::default)
            .clone();
        let scope = (
            self.scope_id,
            self.source_disabled,
            self.integer_shadowed,
            self.resolve_registered_loads,
        );
        let key = |term: &KernelTerm| (term.id(), scope.0, scope.1, scope.2, scope.3, false);
        let reuse = self.integer_exact.is_none()
            && self.condition_exact.is_none()
            && self.conditions.is_none()
            && self.cited_conditions.is_none()
            && self.collected_conditions.is_none();
        let rewrite = RefCell::new(self);
        root.map_boolean_with_connectives_cached(
            |term| {
                reuse
                    .then(|| memo.borrow().get(&key(term)).cloned())
                    .flatten()
            },
            |term| {
                let result = rewrite
                    .borrow_mut()
                    .shared_boolean_scalar_leaf(term)
                    .ok_or(())?;
                memo.borrow_mut().insert(key(term), result.clone());
                Ok(result)
            },
            |term, children| {
                let mut rewrite = rewrite.borrow_mut();
                rewrite.visit();
                if rewrite.checked_work_exhausted() {
                    return Err(());
                }
                let raw = rewrite.integer_exact.is_some();
                let result = match (term.node(), children) {
                    (KernelTermNode::BoolIf { .. }, [guard, yes, no]) => {
                        let guard = if raw {
                            guard.clone()
                        } else {
                            common_boolean::folded_shared_machine_condition(guard.clone())
                        };
                        let arguments = [guard, yes.clone(), no.clone()];
                        Ok(if raw {
                            KernelTerm::boolean_if_raw(arguments)
                        } else {
                            KernelTerm::boolean_if(arguments)
                        })
                    }
                    (KernelTermNode::BoolEqual { .. }, [left, right]) => {
                        let arguments = [left.clone(), right.clone()];
                        Ok(if raw {
                            KernelTerm::boolean_equal_raw(arguments)
                        } else {
                            KernelTerm::boolean_equal(arguments)
                        })
                    }
                    _ => Err(()),
                }?;
                memo.borrow_mut().insert(key(term), result.clone());
                Ok(result)
            },
        )
        .ok()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cited_machine_conditional_retains_its_overflow_guard_root() {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let [left, right] = [Variable(992183), Variable(992184)].map(OldMachineTerm::Variable);
        let field = StoredConditionTerm::written_overflow(
            format,
            OverflowOperation::Add,
            [&left, &right].map(MachineOperandView::Old),
        );
        let root = field.root().expect("stored overflow");
        assert_eq!(root.written_boolean_atom().unwrap().root(), Some(root));
        let word = OldMachineTerm::If {
            condition: field.clone(),
            then_term: Box::new(OldMachineTerm::constant(1)),
            else_term: Box::new(OldMachineTerm::constant(2)),
        };
        for (truth, result) in [(true, 1), (false, 2)] {
            let conditions = HashMap::from([(field.clone(), truth)]);
            assert_eq!(
                TermRewrite::for_decided_guards(&HashMap::new(), &conditions).bits(&word),
                OldMachineTerm::constant(result)
            );
        }
        assert!(root.cached_condition_output().is_none());
    }

    #[test]
    fn stored_float_rewrites_use_exact_operands_and_citations() {
        let _session = VerificationSession::enter();
        for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
            let [nan, other_nan, zero] = match format {
                KernelFloatType::Float32 => {
                    [0x7fc01234, 0x7fc01235, 0x80000000].map(OldMachineTerm::uint32_constant)
                }
                KernelFloatType::Float64 => {
                    [0x7ff8000000001234, 0x7ff8000000001235, 0x8000000000000000]
                        .map(OldMachineTerm::uint64_constant)
                }
            };
            let subject = OldMachineTerm::Variable(Variable(992188));
            let operand = |term| KernelTermImport::for_exact_field_inputs().float(format, term);
            let compare = |left, right| {
                KernelTerm::float_compare(
                    format,
                    ComparisonOperator::LessThan,
                    [operand(left), operand(right)],
                )
                .unwrap()
            };
            let classify = |value| {
                KernelTerm::float_classify(format, FloatClassification::Nan, operand(value))
                    .unwrap()
            };
            for (root, expected, other) in [
                (
                    compare(&nan, &subject),
                    compare(&nan, &zero),
                    compare(&other_nan, &subject),
                ),
                (classify(&subject), classify(&zero), classify(&other_nan)),
            ] {
                let field = StoredConditionTerm::from_root(root.clone()).unwrap();
                let wrong = StoredConditionTerm::from_root(other).unwrap();
                for exported in [false, true] {
                    if exported {
                        field.old_form();
                    }
                    let mut rewrite = TermRewrite::for_bits_checked(&subject, &zero);
                    let claim = Proposition::condition_is(field.clone(), false);
                    let Proposition::ConditionIs(result, false) = rewrite.proposition(&claim)
                    else {
                        panic!("expected a false predicate");
                    };
                    assert!(rewrite.changed);
                    assert_eq!(rewrite.refusal(), None);
                    assert_eq!(result.root(), Some(&expected));
                    let word = OldMachineTerm::BoolCast {
                        to: MachineIntegerType::Int32,
                        value: field.clone(),
                    };
                    let inputs = HashMap::new();
                    for cited in [&field, &wrong] {
                        let facts = HashMap::from([(cited.clone(), false)]);
                        let mut replay = TermRewrite::for_decided_guards(&inputs, &facts);
                        let actual = replay.bits(&word);
                        if cited == &field {
                            assert_eq!(actual, OldMachineTerm::constant(0));
                        } else {
                            assert_eq!(actual, word);
                        }
                    }
                    assert_eq!(root.cached_condition_output().is_some(), exported);

                    // The legacy-only premise index accepts exactly the same occurrence.
                    let written = KernelTermExport::condition(&root).unwrap();
                    let native = HashMap::from([(written, false)]);
                    assert_eq!(
                        TermRewrite::for_conditions(&native).bits(&word),
                        OldMachineTerm::constant(0)
                    );
                }
            }
        }
    }

    #[test]
    fn float_predicate_rewrites_preserve_the_written_read_site() {
        let _session = VerificationSession::enter();
        let site = ProgramPoint::starting_at(&SymbolicMemory::new());
        let address = Address::symbolic(Variable(992193));
        let memory = intern_memory(SymbolicMemory::new().store(
            address.clone(),
            ProgramValue::Int32(OldMachineTerm::constant(1)),
        ));
        let bare = ProgramPoint::at(&memory);
        let walked = ProgramPoint::walked(&memory, &site);
        let read_site = |point: &ProgramPoint| point.read_site().and_then(|path| path.id());
        assert_eq!(read_site(&bare), None);
        assert_eq!(read_site(&walked), site.id());
        for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
            for (first, second) in [(&bare, &walked), (&walked, &bare)] {
                let cell = if read_site(first).is_some() {
                    Address::symbolic(Variable(992195))
                } else {
                    Address::symbolic(Variable(992194))
                };
                let read = |point: &ProgramPoint| {
                    OldMachineTerm::read_named(point.clone(), cell.clone(), format.load_kind())
                };
                let [from, to] = [first, second].map(read);
                assert_eq!(from, to);
                let classify = |value: &OldMachineTerm| {
                    let predicate = FloatCondition::Classification {
                        classification: FloatClassification::Nan,
                        value: Box::new(value.clone()),
                    };
                    match format {
                        KernelFloatType::Float32 => OldConditionTerm::Float32(predicate),
                        KernelFloatType::Float64 => OldConditionTerm::Float64(predicate),
                    }
                };
                let inputs = HashMap::new();
                let seeded = TermRewrite::for_conditions(&inputs).condition(&classify(&from));
                let original = TermRewrite::for_conditions(&inputs).condition(&classify(&to));
                let replaced =
                    TermRewrite::for_bits_checked(&from, &to).rewrite_written_field(&seeded);
                for (field, expected) in
                    [(&seeded, first), (&original, second), (&replaced, second)]
                {
                    let (_, _, operand) = field.producer_view().float_classification().unwrap();
                    let Some(OldMachineTerm::MemoryLoad(point, _, _)) = operand.written_operand()
                    else {
                        panic!("expected float read");
                    };
                    assert_eq!(read_site(point), read_site(expected));
                    assert!(field.root().unwrap().cached_condition_output().is_none());
                }
                assert_eq!(seeded, original);
            }
        }
    }

    #[test]
    fn float_guard_replay_requires_the_cited_predicate() {
        use crate::kernel::proof::{PureFactStore, fact_reasoning::normalize_using_conditions};
        let _session = VerificationSession::enter();
        for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
            let variable =
                |id| KernelTerm::variable(KernelType::Program(format.program_type()), Variable(id));
            let comparison = |op| {
                KernelTerm::float_compare(format, op, [variable(992184), variable(992185)]).unwrap()
            };
            let classification =
                |kind| KernelTerm::float_classify(format, kind, variable(992184)).unwrap();
            for (source, different) in [
                (
                    comparison(ComparisonOperator::LessThan),
                    comparison(ComparisonOperator::GreaterEqual),
                ),
                (
                    classification(FloatClassification::Nan),
                    classification(FloatClassification::Zero),
                ),
            ] {
                let guard = StoredConditionTerm::from_root(source).unwrap();
                let premise = Proposition::condition_is(guard.clone(), false);
                let other = Proposition::condition_is(
                    StoredConditionTerm::from_root(different).unwrap(),
                    true,
                );
                let goal = Proposition::condition_is(
                    StoredConditionTerm::int32_equal(
                        OldMachineTerm::BoolCast {
                            to: MachineIntegerType::Int32,
                            value: guard,
                        },
                        OldMachineTerm::constant(0),
                    ),
                    true,
                );
                let facts = PureFactStore::from_ordered(&[premise.clone(), other.clone()]);
                assert!(
                    normalize_using_conditions(&goal, std::slice::from_ref(&premise), &facts)
                        .is_ok()
                );
                assert!(normalize_using_conditions(&goal, &[other], &facts).is_err());
                assert!(
                    normalize_using_conditions(&goal, &[premise], &PureFactStore::default())
                        .is_err()
                );
            }
        }
    }

    #[test]
    fn retained_overflow_rewrites_use_only_cited_guard_truth() {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let operands = [
            OldMachineTerm::Variable(Variable(992180)),
            OldMachineTerm::Variable(Variable(992181)),
        ];
        let field = StoredConditionTerm::written_overflow(
            format,
            OverflowOperation::Add,
            operands.each_ref().map(MachineOperandView::Old),
        );
        let root = field.root().expect("stored overflow");
        let nested = StoredConditionTerm::boolean_if_raw(
            field.clone(),
            StoredConditionTerm::constant(true),
            StoredConditionTerm::constant(false),
        );
        let cast_format = MachineIntegerType::UInt16;
        let cast = OldMachineTerm::BoolCast {
            to: cast_format,
            value: field.clone(),
        };
        for truth in [true, false] {
            let conditions = HashMap::from([(field.clone(), truth)]);
            let replacement = StoredConditionTerm::constant(!truth);
            let native = HashMap::new();
            let mut direct = TermRewrite::for_decided_guards(&native, &conditions);
            direct.condition_exact = Some((field.producer_view(), replacement.producer_view()));
            assert_eq!(
                direct
                    .rewrite_written_field(&field)
                    .producer_view()
                    .constant(),
                Some(truth)
            );
            let nested = TermRewrite::for_decided_guards(&HashMap::new(), &conditions)
                .rewrite_boolean_field(&nested)
                .expect("retained conditional result");
            assert_eq!(nested.producer_view().constant(), Some(truth));
            let expected = OldMachineTerm::bool_literal_word(cast_format, truth);
            assert_eq!(
                TermRewrite::for_decided_guards(&HashMap::new(), &conditions).bits(&cast),
                expected
            );
        }
        let ambient = PureFactContext::new().assume_condition_field(field.clone(), false);
        let conditions = HashMap::new();
        let result = TermRewrite::for_conditions_with_graph(&conditions, &ambient.equality_graph)
            .rewrite_written_field(&field);
        assert!(result.producer_view().syntax_equal(field.producer_view()));
        assert!(root.cached_condition_output().is_none());
    }

    #[test]
    fn retained_overflow_read_replacement_keeps_the_raw_predicate() {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let read = OldMachineTerm::read_named(
            ProgramPoint::at(&intern_memory(SymbolicMemory::new())),
            Address::symbolic(Variable(992182)),
            LoadKind::Int32,
        );
        let one = OldMachineTerm::constant(1);
        let field = StoredConditionTerm::written_overflow(
            format,
            OverflowOperation::Subtract,
            [&read, &one].map(MachineOperandView::Old),
        );
        let premise = Proposition::condition_is(field, false);
        let two = OldMachineTerm::constant(2);
        let rewritten = TermRewrite::comparison_read_batch(&premise, [(read, two.clone())]);
        let expected = StoredConditionTerm::written_overflow(
            format,
            OverflowOperation::Subtract,
            [&two, &one].map(MachineOperandView::Old),
        );
        assert_eq!(rewritten, Some(Proposition::condition_is(expected, false)));
    }

    fn cases() -> Vec<StoredConditionTerm> {
        let a = crate::kernel::StoredConditionTerm::variable(Variable(992100));
        let b = crate::kernel::StoredConditionTerm::variable(Variable(992101));
        let leaves = [
            StoredConditionTerm::constant(false),
            StoredConditionTerm::constant(true),
            a,
            b,
        ];
        let mut cases = leaves.to_vec();
        for left in &leaves {
            for right in &leaves {
                for guard in &leaves {
                    cases.push(crate::kernel::StoredConditionTerm::boolean_if_raw(
                        guard.clone(),
                        left.clone(),
                        right.clone(),
                    ));
                }
            }
        }
        cases.push(crate::kernel::StoredConditionTerm::boolean_if_raw(
            cases[12].clone(),
            cases[29].clone(),
            cases[41].clone(),
        ));
        cases
    }

    // The fixture grammar is limited to literals, variables and conditionals.
    // Apply substitution to each atom independently to check the DAG visitor.
    fn expected_substitution(
        rewrite: &mut TermRewrite<'_>,
        operand: BooleanOperandView<'_>,
    ) -> KernelTerm {
        if let Some(children) = operand.conditional() {
            return KernelTerm::boolean_if(
                children.map(|child| expected_substitution(rewrite, child)),
            );
        }
        if let Some(value) = operand.constant() {
            rewrite
                .rewrite_boolean_literal(&StoredConditionTerm::constant(value))
                .kernel_operand()
        } else {
            rewrite
                .rewrite_boolean_variable(*operand.variable().expect("fixture variable"))
                .kernel_operand()
        }
    }

    #[test]
    fn retained_boolean_values_preserve_native_substitution_and_active_scope() {
        let _session = VerificationSession::enter();
        let from = Variable(992100);
        for replacement in [
            OldMachineTerm::bool_literal_word(MachineIntegerType::UInt8, false),
            OldMachineTerm::bool_literal_word(MachineIntegerType::UInt8, true),
            OldMachineTerm::bool_cast_stored(
                MachineIntegerType::UInt8,
                crate::kernel::StoredConditionTerm::variable(Variable(992102)),
            ),
        ] {
            let program =
                BTreeMap::from([(from, TypedProgramValueReplacement::Bitvector(replacement))]);
            let integer = BTreeMap::new();
            let algebraic = BTreeMap::new();
            for a in [
                crate::kernel::StoredConditionTerm::variable(from),
                StoredConditionTerm::constant(false),
            ] {
                for b in [
                    crate::kernel::StoredConditionTerm::variable(Variable(992101)),
                    StoredConditionTerm::constant(true),
                ] {
                    let root = StoredConditionTerm::boolean_equal_raw(a.clone(), b.clone())
                        .kernel_operand();
                    for scoped in [false, true] {
                        let mut baseline =
                            TermRewrite::for_typed_variables(&program, &integer, &algebraic);
                        let mut rewrite =
                            TermRewrite::for_typed_variables(&program, &integer, &algebraic);
                        if scoped {
                            baseline.push_program_substitution_scope(from, Variable(992103));
                            rewrite.push_program_substitution_scope(from, Variable(992103));
                        }
                        let expected =
                            KernelTerm::boolean_equal([&a, &b].map(|atom| {
                                expected_substitution(&mut baseline, atom.operand_view())
                            }));
                        assert_eq!(rewrite.shared_boolean_operand(&root), Some(expected));
                    }
                    let from = IntegerTerm::Variable(Variable(992110)).into();
                    let to = IntegerTerm::constant_i64(9).into();
                    assert_eq!(
                        TermRewrite::for_integer_exact(&from, &to).shared_boolean_operand(&root),
                        Some(root.clone())
                    );
                }
            }
            for input in cases() {
                for scoped in [false, true] {
                    let root = input.kernel_operand();
                    let mut baseline =
                        TermRewrite::for_typed_variables(&program, &integer, &algebraic);
                    let mut rewrite =
                        TermRewrite::for_typed_variables(&program, &integer, &algebraic);
                    let native_scope = scoped
                        .then(|| baseline.push_program_substitution_scope(from, Variable(992103)));
                    let root_scope = scoped
                        .then(|| rewrite.push_program_substitution_scope(from, Variable(992103)));
                    let expected = expected_substitution(&mut baseline, input.operand_view());
                    // Literal roots are process-wide. An earlier compatibility read
                    // may already have supplied their Boolean argument.
                    let was_cached_literal = |term: &KernelTerm| {
                        matches!(term.node(), KernelTermNode::BoolLiteral(_))
                            && term.has_cached_native_argument()
                    };
                    let input_cached = was_cached_literal(&root);
                    let output_cached = was_cached_literal(&expected);
                    let exports = KernelTermExport::machine_export_count();
                    let actual = rewrite
                        .shared_boolean_operand(&root)
                        .expect("supported Boolean value");
                    assert_eq!(KernelTermExport::machine_export_count(), exports);
                    assert_eq!(root.has_cached_native_argument(), input_cached);
                    assert_eq!(actual.has_cached_native_argument(), output_cached);
                    assert_eq!(rewrite.refusal_status(), baseline.refusal_status());
                    assert_eq!(rewrite.changed, baseline.changed);
                    assert_eq!(actual, expected, "input={input:?}, scoped={scoped}");
                    if let Some(scope) = root_scope {
                        rewrite.pop_program_substitution_scope(scope);
                    }
                    if let Some(scope) = native_scope {
                        baseline.pop_program_substitution_scope(scope);
                    }
                }
            }
        }
    }

    #[test]
    fn retained_boolean_exact_integer_mode_keeps_raw_connectives() {
        let _session = VerificationSession::enter();
        let from = IntegerTerm::Variable(Variable(992110)).into();
        let to = IntegerTerm::constant_i64(9).into();
        for input in cases() {
            let root = input.kernel_operand();
            let mut rewrite = TermRewrite::for_integer_exact(&from, &to);
            let exports = KernelTermExport::machine_export_count();
            let actual = rewrite.shared_boolean_operand(&root).unwrap();
            assert_eq!(actual.id(), root.id());
            assert!(!actual.has_cached_native_argument());
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert!(rewrite.refusal_status().is_none());
        }
    }

    #[test]
    fn retained_boolean_checked_collection_preserves_work_refusal() {
        let _session = VerificationSession::enter();
        let mut input = StoredConditionTerm::variable(Variable(992130));
        for index in 0..32 {
            input = crate::kernel::StoredConditionTerm::boolean_equal_raw(
                input,
                crate::kernel::StoredConditionTerm::variable(Variable(992131 + index)),
            );
        }
        let root = input.kernel_operand();
        let from = IntegerTerm::Variable(Variable(992170)).into();
        let to = IntegerTerm::constant_i64(9).into();
        let (result, refusal, visits) = crate::instrumentation::with_run_work_limit(4, || {
            let mut rewrite = TermRewrite::for_integer_exact(&from, &to);
            let result = rewrite.shared_boolean_operand(&root);
            (result, rewrite.refusal(), rewrite.visits)
        });
        assert!(result.is_none());
        assert_eq!(refusal, Some(RewriteRefusal::WorkExhausted));
        assert_eq!(
            visits, 0,
            "exhausted source collection must stop before rewriting"
        );
        let goal = Proposition::condition_is(input, true);
        crate::instrumentation::with_run_work_limit(4, || {
            let mut rewrite = TermRewrite::for_integer_exact(&from, &to);
            let _ = rewrite.proposition(&goal);
            assert_eq!(rewrite.refusal(), Some(RewriteRefusal::WorkExhausted));
        });
        assert!(!root.has_cached_native_argument());
    }

    #[test]
    fn retained_boolean_atom_collection_is_replayed_on_cached_reads() {
        let _session = VerificationSession::enter();
        let input = crate::kernel::StoredConditionTerm::variable(Variable(992180));
        let root = input.kernel_operand();
        let mut baseline = TermRewrite::empty();
        baseline.collected_conditions = Some(Vec::new());
        let mut rewrite = TermRewrite::empty();
        rewrite.collected_conditions = Some(Vec::new());
        for _ in 0..2 {
            baseline.rewrite_boolean_field(&input).unwrap();
            rewrite.shared_boolean_operand(&root).unwrap();
        }
        assert_eq!(rewrite.collected_conditions, baseline.collected_conditions);
        assert_eq!(rewrite.collected_conditions.as_ref().unwrap().len(), 2);
        assert!(!root.has_cached_native_argument());
    }

    #[test]
    fn retained_boolean_nonadmission_preserves_lookup_and_leaf_boundaries() {
        let _session = VerificationSession::enter();
        let from = crate::kernel::StoredConditionTerm::variable(Variable(992120));
        let to = crate::kernel::StoredConditionTerm::constant(true);
        let input =
            crate::kernel::StoredConditionTerm::boolean_equal_raw(from.clone(), from.clone());
        let root = input.kernel_operand();
        let mut exact =
            TermRewrite::for_condition_operands(from.producer_view(), to.producer_view());
        assert!(exact.shared_boolean_operand(&root).is_none());
        assert!(exact.refusal_status().is_none());
        let cited = HashMap::from([(from.clone(), true)]);
        let native = HashMap::new();
        let mut facts = TermRewrite::for_decided_guards(&native, &cited);
        assert!(facts.shared_boolean_operand(&root).is_none());
        assert!(facts.refusal_status().is_none());
        // Atomic exact lookup still goes through the native selected leaf.
        let atom = from.kernel_operand();
        let mut exact =
            TermRewrite::for_condition_operands(from.producer_view(), to.producer_view());
        let output = exact.shared_boolean_operand(&atom).unwrap();
        assert!(matches!(output.node(), KernelTermNode::BoolLiteral(true)));
        assert!(exact.refusal_status().is_none());
        // Truth-word replacement preserves the native produced scalar value;
        // it is not recursively substituted or folded as an ordinary input.
        let integer = BTreeMap::new();
        let algebraic = BTreeMap::new();
        for replacement in [
            OldMachineTerm::constant(0),
            OldMachineTerm::constant(1),
            OldMachineTerm::Variable(Variable(992121)),
        ] {
            let program = BTreeMap::from([(
                Variable(992120),
                TypedProgramValueReplacement::Bitvector(replacement),
            )]);
            let mut baseline = TermRewrite::for_typed_variables(&program, &integer, &algebraic);
            let expected = baseline.rewrite_boolean_field(&from).unwrap();
            assert!(
                expected.operand_view().constant().is_none()
                    && expected.operand_view().variable().is_none(),
                "the non-UInt8 truth-word path requires scalar/compound leaf support"
            );
            let mut rewrite = TermRewrite::for_typed_variables(&program, &integer, &algebraic);
            let exports = KernelTermExport::machine_export_count();
            let actual = rewrite.shared_boolean_operand(&atom).unwrap();
            assert_eq!(rewrite.refusal_status(), baseline.refusal_status());
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert!(!atom.has_cached_native_argument());
            let expected_root = expected.kernel_operand();
            assert_eq!(actual, expected_root);
            assert_eq!(
                actual.condition_storage_key(),
                expected_root.condition_storage_key()
            );
        }
        let read = crate::kernel::StoredConditionTerm::boolean_cell_read(
            ProgramPoint::at(&intern_memory(SymbolicMemory::new())),
            Address::symbolic(Variable(992122)),
        )
        .kernel_operand();
        let mut rewrite = TermRewrite::empty();
        assert_eq!(rewrite.shared_boolean_operand(&read), Some(read.clone()));
        assert!(rewrite.refusal_status().is_none());
        assert!(!root.has_cached_native_argument());
        assert!(!read.has_cached_native_argument());
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../../scaling_tests/kernel/proof/term_rewrite/retained_boolean.rs");
}
