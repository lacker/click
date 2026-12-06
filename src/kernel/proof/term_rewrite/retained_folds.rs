//! Scoped rewriting of retained fold payloads.
use super::*;

impl TermRewrite<'_> {
    pub(crate) fn retained_fold(
        &mut self,
        fold: &KernelFold,
    ) -> Result<KernelFold, RewriteRefusal> {
        let result = self.retained_fold_in(fold);
        self.refusal_observed.set(true);
        result
    }

    pub(super) fn retained_fold_in(
        &mut self,
        fold: &KernelFold,
    ) -> Result<KernelFold, RewriteRefusal> {
        let result = if fold.result_type() == &KernelType::Integer {
            self.retained_integer_fold(fold)
        } else {
            self.retained_machine_fold(fold)
        };
        if let Some(refusal) = self.refusal_status() {
            return Err(refusal);
        }
        result.ok_or(RewriteRefusal::UnsupportedScope)
    }

    fn retained_machine_fold(&mut self, fold: &KernelFold) -> Option<KernelFold> {
        self.ensure_replacement_carriers();
        if !self.source_variables_reserved {
            let mut variables = self.new_carrier_variables();
            variables.program_values.insert(fold.accumulator);
            variables.program_values.insert(fold.item);
            for child in &fold.arguments {
                collect_machine_operand_carriers(MachineOperandView::Shared(child), &mut variables);
                if variables.exhausted() {
                    break;
                }
            }
            self.reserve_source_variables(variables);
        }
        if self.checked_work_exhausted() {
            return None;
        }
        // The first three children are outside the body binders.
        let start = self.shared_machine_operand(&fold.arguments[0])?;
        let end = self.shared_machine_operand(&fold.arguments[1])?;
        let initial = self.shared_machine_operand(&fold.arguments[2])?;
        let saved_scope_id = self.scope_id;
        let saved_shadowed = self.integer_shadowed;
        let mut changes = Vec::new();
        let result = (|| {
            let accumulator = self.rewrite_program_binder(fold.accumulator, &mut changes)?;
            let item = self.rewrite_program_binder(fold.item, &mut changes)?;
            let body = if self.conditions.is_some() {
                fold.arguments[3].clone()
            } else {
                self.shared_machine_operand(&fold.arguments[3])?
            };
            Some(KernelFold {
                index: fold.index,
                accumulator,
                item,
                arguments: [start, end, initial, body],
            })
        })();
        self.restore_scope(&changes, saved_scope_id, saved_shadowed);
        result
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn mixed_integer_call_replay_preserves_slots_inside_fold_scope() {
        let _session = crate::kernel::VerificationSession::enter();
        let source = OldMachineTerm::var(Variable(225));
        let item = Variable(226);
        let replacement = OldMachineTerm::var(item);
        let format = MachineIntegerType::Int32;
        let point = ProgramPoint::starting_at(&SymbolicMemory::new()).for_indexed_cell_read();
        let read = OldMachineTerm::read_named(
            point.clone(),
            Address::symbolic(Variable(227)),
            LoadKind::Int32,
        );
        let application = SharedPureApplication::intern(
            "mixed_integer_body".into(),
            vec![
                PureFunctionArgument::Value(ProgramValue::Int32(source.clone())),
                PureFunctionArgument::SharedMachine(SharedMachineIntegerTerm::index(
                    format,
                    replacement.clone(),
                )),
                PureFunctionArgument::Value(ProgramValue::Int32(read)),
            ],
        );
        let body =
            SharedIntegerTerm::from(IntegerTerm::PureFunctionApplication(application.clone()));
        let fold = KernelFold::new(
            KernelFoldIndex::Int32,
            Variable(228),
            item,
            [
                KernelTerm::int32_literal(0),
                KernelTerm::int32_literal(4),
                KernelTerm::integer_literal(0.into()),
                body.root().clone(),
            ],
        )
        .unwrap();
        let exports = KernelTermExport::machine_export_count();
        let mut replay = TermRewrite::for_bits_checked(&source, &replacement);
        let result = replay.retained_fold(&fold).unwrap();
        assert_ne!(result.item, item);
        let rewritten = result.arguments[3].integer_application().unwrap();
        assert_ne!(rewritten.payload_id(), application.payload_id());
        assert!(!rewritten.has_written_scalar_argument_output(0));
        assert!(!rewritten.has_written_scalar_argument_output(2));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        let boxed = rewritten
            .written_machine_argument(0)
            .unwrap()
            .producer_root()
            .unwrap();
        assert_eq!(MachineOperandView::Shared(&boxed).variable(), Some(&item));
        let Some(PureFunctionArgument::SharedMachine(bound)) = rewritten.descriptor_argument(1)
        else {
            panic!("shared machine argument at original index");
        };
        assert_eq!(bound.operand_view().variable(), Some(&result.item));
        let actual_read = rewritten
            .written_machine_argument(2)
            .unwrap()
            .producer_root()
            .unwrap();
        let source_read = application
            .written_machine_argument(2)
            .unwrap()
            .producer_root()
            .unwrap();
        assert_eq!(actual_read.id(), source_read.id());
        let (actual_point, _, _) = MachineOperandView::Shared(&actual_read)
            .written_read_point()
            .unwrap();
        assert!(actual_point.written_read_key() == point.written_read_key());

        let mut checked = TermRewrite::for_bits_checked(&source, &replacement);
        let refused =
            crate::instrumentation::with_run_work_limit(1, || checked.retained_fold(&fold));
        assert_eq!(refused, Err(RewriteRefusal::WorkExhausted));
    }

    #[test]
    fn common_machine_fold_rewrite_matches_native_capture_and_scope() {
        let source = OldMachineTerm::var(Variable(31));
        for replacement in [
            OldMachineTerm::constant(7),
            OldMachineTerm::var(Variable(32)),
        ] {
            let native = OldMachineTerm::RangeFold {
                start: Box::new(source.clone()),
                end: Box::new(OldMachineTerm::constant(9)),
                initial: Box::new(OldMachineTerm::var(Variable(32))),
                accumulator: Variable(32),
                item: Variable(33),
                body: Box::new(binary_node!(
                    Int32,
                    Add,
                    source.clone(),
                    OldMachineTerm::var(Variable(32)),
                )),
            };
            let fold = KernelFold::import_machine(&native).unwrap();
            let mut old = TermRewrite::for_bits(&source, &replacement);
            let expected = old.bits(&native);
            assert_eq!(old.refusal(), None);
            let mut new = TermRewrite::for_bits(&source, &replacement);
            let actual = new.retained_fold(&fold).unwrap();
            assert_eq!(actual.export_machine().unwrap(), expected);
            assert!(new.scope.program_values.is_empty());
        }
    }

    #[test]
    fn common_fold_pointer_transport_preserves_state_and_condition_scope() {
        let _session = crate::kernel::VerificationSession::enter();
        let memory = SymbolicMemory::new();
        let source = Variable(55);
        let replacement = Address::symbolic(Variable(56));
        let read = OldMachineTerm::read_named(
            ProgramPoint::at(&(crate::kernel::intern_memory_ref(&memory))),
            Box::new(Address::symbolic(source)),
            LoadKind::Int32,
        );
        let native = OldMachineTerm::RangeFold {
            start: Box::new(OldMachineTerm::constant(0)),
            end: Box::new(OldMachineTerm::constant(9)),
            initial: Box::new(read.clone()),
            accumulator: Variable(57),
            item: Variable(58),
            body: Box::new(read),
        };
        let fold = KernelFold::import_machine(&native).unwrap();
        let mut old = TermRewrite::for_pointer_variable(source, &replacement);
        let expected = old.bits(&native);
        assert_eq!(old.refusal(), None);
        let mut new = TermRewrite::for_pointer_variable(source, &replacement);
        let result = new.retained_fold(&fold).unwrap();
        assert_eq!(result.export_machine().unwrap(), expected);
        let OldMachineTerm::RangeFold { body, .. } = expected else {
            unreachable!()
        };
        let OldMachineTerm::MemoryLoad(retained_state, pointer, _) = *body else {
            unreachable!()
        };
        assert_eq!(
            ProgramPoint::from(retained_state),
            ProgramPoint::at(&(crate::kernel::intern_memory_ref(&memory)))
        );
        assert_eq!(*pointer, replacement);

        let condition = crate::kernel::StoredConditionTerm::variable(Variable(59));
        let conditional = OldMachineTerm::If {
            condition: condition.clone(),
            then_term: Box::new(OldMachineTerm::constant(1)),
            else_term: Box::new(OldMachineTerm::constant(2)),
        };
        let native = OldMachineTerm::RangeFold {
            start: Box::new(OldMachineTerm::constant(0)),
            end: Box::new(OldMachineTerm::constant(9)),
            initial: Box::new(conditional.clone()),
            accumulator: Variable(57),
            item: Variable(58),
            body: Box::new(conditional),
        };
        let fold = KernelFold::import_machine(&native).unwrap();
        let conditions = HashMap::from([(condition, true)]);
        let native_conditions = HashMap::new();
        let mut old = TermRewrite::for_decided_guards(&native_conditions, &conditions);
        let expected = old.bits(&native);
        assert_eq!(old.refusal(), None);
        let mut new = TermRewrite::for_decided_guards(&native_conditions, &conditions);
        let result = new.retained_fold(&fold).unwrap();
        assert_eq!(result.arguments[3], fold.arguments[3]);
        assert_eq!(result.export_machine().unwrap(), expected);
    }

    #[test]
    fn retained_integer_fold_rewrites_endpoints_outside_the_body_scope() {
        let _session = crate::kernel::VerificationSession::enter();
        let from = Variable(40);
        let accumulator = Variable(41);
        let item = Variable(42);
        let var = |id| KernelTerm::variable(KernelType::Integer, id);
        let body = KernelTerm::integer_operation(
            KernelIntegerOperator::Add,
            vec![var(from), var(accumulator)],
        )
        .unwrap();
        let fold = KernelFold::new(
            KernelFoldIndex::Integer,
            accumulator,
            item,
            [var(from), var(accumulator), var(from), body],
        )
        .unwrap();
        let replacement = IntegerTerm::Variable(accumulator);
        let renamings = BTreeMap::new();
        let mut rewrite = TermRewrite::for_integer_variables(from, &replacement, false, &renamings);
        let rewritten = rewrite.retained_fold(&fold).unwrap();
        let [start, end, initial, body] = rewritten.arguments;
        assert_eq!(
            [start, end, initial],
            [var(accumulator), var(accumulator), var(accumulator)]
        );
        assert_ne!(rewritten.accumulator, accumulator);
        assert_eq!(rewritten.item, item);
        let expected = KernelTerm::integer_operation(
            KernelIntegerOperator::Add,
            vec![var(accumulator), var(rewritten.accumulator)],
        )
        .unwrap();
        assert_eq!(body, expected);
    }

    #[test]
    fn common_integer_fold_rewrite_matches_native_ranges_capture_and_refusal() {
        for index in [
            KernelFoldIndex::Int32,
            KernelFoldIndex::UInt64,
            KernelFoldIndex::Integer,
        ] {
            let bounds = if index == KernelFoldIndex::Integer {
                [
                    KernelTerm::integer_literal(0.into()),
                    KernelTerm::integer_literal(9.into()),
                ]
            } else {
                let format = if index == KernelFoldIndex::Int32 {
                    MachineIntegerType::Int32
                } else {
                    MachineIntegerType::UInt64
                };
                [0, 9].map(|v| {
                    KernelTerm::retained_machine_operand(
                        format,
                        MachineOperandView::Old(&OldMachineTerm::constant(v)),
                    )
                })
            };
            let variable = KernelTerm::variable(KernelType::Integer, Variable(40));
            let fold = KernelFold::new(
                index,
                Variable(41),
                Variable(42),
                [
                    bounds[0].clone(),
                    bounds[1].clone(),
                    variable.clone(),
                    variable,
                ],
            )
            .unwrap();
            let native = fold
                .export_integer(&mut KernelTermExport::default())
                .unwrap();
            let replacement = IntegerTerm::Variable(Variable(41));
            let renamings = BTreeMap::new();
            let mut old =
                TermRewrite::for_integer_variables(Variable(40), &replacement, false, &renamings);
            let expected = old.integer_shared(&native.clone().into());
            assert_eq!(old.refusal(), None);
            let mut new =
                TermRewrite::for_integer_variables(Variable(40), &replacement, false, &renamings);
            let actual = new.retained_fold(&fold).unwrap();
            assert_eq!(
                actual
                    .export_integer(&mut KernelTermExport::default())
                    .unwrap(),
                expected
            );
            let from: SharedIntegerTerm = IntegerTerm::Variable(Variable(40)).into();
            let to: SharedIntegerTerm = replacement.clone().into();
            let mut refusing = TermRewrite::for_integer_exact(&from, &to);
            assert_eq!(
                refusing.retained_fold(&fold),
                Err(RewriteRefusal::UnsupportedScope)
            );
        }
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../../scaling_tests/kernel/proof/term_rewrite/retained_folds.rs");
}
