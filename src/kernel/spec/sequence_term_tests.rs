use super::*;
use crate::kernel::VerificationSession;

fn singleton(value: u32) -> SequenceTerm {
    SequenceTerm {
        element_type: Some(ProgramType::Int32),
        node: std::sync::Arc::new(SequenceTermNode::Literal(vec![int32(value)].into())),
    }
}

#[test]
fn integer_sequence_equality_has_linear_size_and_logarithmic_depth() {
    for size in [8usize, 32, 128, 512] {
        let mut left = singleton(0);
        for value in 1..size {
            left = concatenate_sequence_terms(left, singleton(value as u32));
        }
        let right = SequenceTerm {
            element_type: Some(ProgramType::Int32),
            node: std::sync::Arc::new(SequenceTermNode::Literal(
                (0..size)
                    .map(|n| int32(n as u32))
                    .collect::<Vec<_>>()
                    .into(),
            )),
        };
        let equality = finite_sequence_equality(&left, &right);
        let mut pending = vec![(&equality, 0)];
        let mut nodes = 0;
        let mut depth = 0;
        while let Some((proposition, current_depth)) = pending.pop() {
            nodes += 1;
            depth = depth.max(current_depth);
            if let Proposition::And(left, right) = proposition {
                pending.push((left, current_depth + 1));
                pending.push((right, current_depth + 1));
            }
        }
        assert_eq!(nodes, 2 * size - 1);
        assert_eq!(depth, size.ilog2());
    }
}

#[test]
fn repeated_concatenation_shares_the_existing_root() {
    for size in [8usize, 64, 512] {
        let mut sequence = singleton(0);
        for value in 1..size {
            let previous_root = sequence.node.clone();
            sequence = concatenate_sequence_terms(sequence, singleton(value as u32));
            let SequenceTermNode::Concat(left, _) = sequence.node.as_ref() else {
                panic!("nonempty concatenation should retain a rope node");
            };
            assert!(
                std::sync::Arc::ptr_eq(&left.node, &previous_root),
                "concatenating size {value} copied the existing sequence"
            );
        }
    }
}

#[test]
fn empty_concatenation_reuses_the_nonempty_root() {
    let empty = SequenceTerm {
        element_type: None,
        node: std::sync::Arc::new(SequenceTermNode::Literal(Vec::new().into())),
    };
    let value = singleton(7);
    let root = value.node.clone();

    assert!(std::sync::Arc::ptr_eq(
        &concatenate_sequence_terms(empty.clone(), value.clone()).node,
        &root,
    ));
    assert!(std::sync::Arc::ptr_eq(
        &concatenate_sequence_terms(value, empty).node,
        &root,
    ));
}

#[test]
fn evaluated_sequence_keeps_the_existing_program_producer() {
    let _session = crate::kernel::VerificationSession::enter();
    let atom = KernelTerm::variable(KernelType::Program(ProgramType::UInt32), Variable(10993401));
    let root = KernelTerm::machine_binary_shared(
        MachineIntegerType::UInt32,
        MachineBinaryOp::Add,
        [atom.clone(), atom],
    );
    let state =
        ExecutionState::new().with_retained_local("word", ExecutionValue::Shared(root.clone()));
    let expression = SpecSequenceExpression::Literal(vec![SpecExpression::ProgramExpression(
        ProgramExpression::Variable("word".into()),
    )]);
    let mut execution = ExecutionBudget::default();
    let exports = KernelTermExport::machine_export_count();
    let paths = evaluate_spec_sequence_at_state_in(
        SpecScope::new(&state, None, &NO_ALGEBRAIC_BINDINGS),
        &expression,
        &PureFactContext::new(),
        &mut SpecEvaluation::logical(&mut execution),
        false,
    )
    .unwrap();
    assert_eq!(paths.len(), 1);
    let SequenceTermNode::Literal(values) = paths[0].value.node.as_ref() else {
        panic!("literal sequence")
    };
    assert_eq!(values.retained_value(0).unwrap().shared(), Some(&root));
    assert_eq!(KernelTermExport::machine_export_count(), exports);
    assert!(!root.has_cached_native_argument());
}

#[test]
fn sequence_native_identity_order_hash_and_debug_are_unchanged() {
    use std::hash::{Hash, Hasher};
    let _session = VerificationSession::enter();
    let word = OldMachineTerm::var(Variable(10993402));
    let call = |argument| {
        ProgramValue::UInt32(OldMachineTerm::ClickFunctionApplication {
            name: "sequence_input".into(),
            arguments: vec![argument],
        })
    };
    let inputs = vec![
        call(PureFunctionArgument::Value(ProgramValue::UInt32(
            word.clone(),
        ))),
        call(PureFunctionArgument::SharedMachine(
            SharedMachineIntegerTerm::intern(MachineIntegerType::UInt32, word),
        )),
        ProgramValue::Bool(OldMachineTerm::constant(2)),
        ProgramValue::Float32(OldMachineTerm::uint32_constant(0x7fc00123)),
        ProgramValue::Float64(OldMachineTerm::uint64_constant(0x8000000000000000)),
        ProgramValue::typed_pointer(
            Address::symbolic(Variable(10993403)),
            ProgramType::Int32Pointer,
        ),
    ];
    fn hash(value: &impl Hash) -> u64 {
        let mut hasher = std::collections::hash_map::DefaultHasher::new();
        value.hash(&mut hasher);
        hasher.finish()
    }
    for value in &inputs {
        let native: std::sync::Arc<[ProgramValue]> = vec![value.clone()].into();
        let stored = SequenceValues::from(native.clone());
        assert_eq!(hash(&native), hash(&stored));
        assert_eq!(format!("{stored:?}"), format!("{native:?}"));
        assert_eq!(stored.get(0), Some(value));
        for other in &inputs {
            let other_native: std::sync::Arc<[ProgramValue]> = vec![other.clone()].into();
            let other_stored = SequenceValues::from(other_native.clone());
            assert_eq!(stored == other_stored, native == other_native);
            assert_eq!(stored.cmp(&other_stored), native.cmp(&other_native));
        }
    }
    let native: std::sync::Arc<[ProgramValue]> = inputs.into();
    let retained = SequenceValues::from_values(native.iter().cloned().map(ExecutionValue::Native));
    assert_eq!(retained, SequenceValues::from(native.clone()));
    assert_eq!(hash(&retained), hash(&native));
}

#[test]
fn sequence_substitution_and_collection_keep_shared_producers() {
    let _session = VerificationSession::enter();
    let variable = Variable(10993404);
    let root = KernelTerm::variable(KernelType::Program(ProgramType::UInt32), variable);
    let value = Term::Sequence(SequenceTerm {
        element_type: Some(ProgramType::UInt32),
        node: std::sync::Arc::new(SequenceTermNode::Literal(SequenceValues::from_values([
            ExecutionValue::Shared(root.clone()),
        ]))),
    });
    let exports = KernelTermExport::machine_export_count();
    let mut variables = BTreeSet::new();
    crate::kernel::reasoning::collect_term_bitvector_variables(&value, &mut variables);
    assert_eq!(variables, BTreeSet::from([variable]));
    let unchanged = crate::kernel::reasoning::substitute_bitvector_variable_in_term(
        &value,
        Variable(10993405),
        &OldMachineTerm::constant(7),
    );
    let Term::Sequence(sequence) = unchanged else {
        panic!("sequence")
    };
    let SequenceTermNode::Literal(values) = sequence.node.as_ref() else {
        panic!("literal")
    };
    assert_eq!(values.retained_value(0).unwrap().shared(), Some(&root));
    let changed = crate::kernel::reasoning::substitute_bitvector_variable_in_term(
        &value,
        variable,
        &OldMachineTerm::constant(7),
    );
    let Term::Sequence(sequence) = &changed else {
        panic!("sequence")
    };
    let SequenceTermNode::Literal(values) = sequence.node.as_ref() else {
        panic!("literal")
    };
    assert!(values.retained_value(0).unwrap().shared().is_some());
    assert_eq!(KernelTermExport::machine_export_count(), exports);
    let native = Term::Sequence(SequenceTerm {
        element_type: Some(ProgramType::UInt32),
        node: std::sync::Arc::new(SequenceTermNode::Literal(
            vec![ProgramValue::UInt32(OldMachineTerm::var(variable))].into(),
        )),
    });
    assert_eq!(
        changed,
        crate::kernel::reasoning::substitute_bitvector_variable_in_term(
            &native,
            variable,
            &OldMachineTerm::constant(7)
        )
    );
}

#[test]
fn checked_wide_sequence_equality_keeps_the_selected_read_without_native_output() {
    let _session = VerificationSession::enter();
    let format = MachineIntegerType::UInt64;
    let address = Address::new(
        "local:wide-sequence-read".into(),
        AddressOffset::constant(0),
    );
    let state = ExecutionState::new()
        .with_memory(SymbolicMemory::new().with_block(address.base.clone(), 8));
    let state = state.clone().with_memory(state.memory().clone().store(
        address.clone(),
        ProgramValue::UInt64(OldMachineTerm::uint64_constant(7)),
    ));
    let point = state.program_point();
    let exact = point.clone().for_exact_read();
    let indexed = point
        .indexed_typed_version(&address, ProgramType::UInt64)
        .expect("the selected store version");
    assert_eq!(exact.read_key(), indexed.read_key());

    let sequence = |root| SequenceTerm {
        element_type: Some(ProgramType::UInt64),
        node: std::sync::Arc::new(SequenceTermNode::Literal(SequenceValues::from_values([
            ExecutionValue::Shared(root),
        ]))),
    };
    let zero = KernelTerm::machine_word(format, 0);
    for point in [exact, indexed] {
        let read = OldMachineTerm::read_named(point.clone(), address.clone(), LoadKind::Bits64);
        let root = KernelTerm::retained_machine_operand(format, MachineOperandView::Old(&read));
        let exports = KernelTermExport::machine_export_count();
        let [component]: [Proposition; 1] =
            finite_sequence_equalities(&sequence(root.clone()), &sequence(zero.clone()))
                .unwrap()
                .try_into()
                .unwrap();
        let Proposition::ConditionIs(condition, true) = component else {
            panic!("a positive sequence component");
        };
        let KernelTermNode::BoolCompare {
            format: MachineIntegerType::Int64,
            relation: CompareRelation::Equal,
            arguments: [left, _],
        } = condition.root().unwrap().node()
        else {
            panic!("canonical word64 equality");
        };
        let (selected, cell, kind) = MachineOperandView::Shared(left)
            .written_read_point()
            .expect("the written load");
        assert!(selected.written_read_key() == point.written_read_key());
        assert_eq!(cell, address);
        assert_eq!(kind, LoadKind::Bits64);
        let membership = Proposition::SequenceMembership {
            element: ExecutionValue::Shared(root.clone()).into(),
            sequence: sequence(zero.clone()),
        };
        for expected in [true, false] {
            assert_eq!(
                checks_retained_sequence_comparison(&membership, expected, |comparison, truth| {
                    assert_eq!(comparison.root(), condition.root());
                    assert_eq!(truth, expected);
                    true
                }),
                Some(true)
            );
        }
        assert!(!root.has_cached_native_argument());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert_eq!(
            condition,
            StoredConditionTerm::uint64_equal(read, OldMachineTerm::uint64_constant(0))
        );
    }
}

#[test]
fn checked_wide_sequence_equality_preserves_word64_constructor_reductions() {
    let _session = VerificationSession::enter();
    let format = MachineIntegerType::UInt64;
    let address = Address::symbolic(Variable(10993413));
    let old_address =
        OldMachineTerm::IntegerAddress(Box::new(address.clone()), AddressObjectClass::NONE);
    let shared_address =
        KernelTerm::numeric_address_term(format, &address, AddressObjectClass::NONE);
    let mask = 7;
    let shared_masked = KernelTerm::machine_binary_shared(
        format,
        MachineBinaryOp::BitwiseAnd,
        [
            shared_address.clone(),
            KernelTerm::machine_word(format, mask),
        ],
    );
    let old_masked = OldMachineTerm::uint64_bitwise_and(
        old_address.clone(),
        OldMachineTerm::uint64_constant(mask as u64),
    );
    let sequence = |root| SequenceTerm {
        element_type: Some(ProgramType::UInt64),
        node: std::sync::Arc::new(SequenceTermNode::Literal(SequenceValues::from_values([
            ExecutionValue::Shared(root),
        ]))),
    };
    let zero = KernelTerm::machine_word(format, 0);
    for (shared, old) in [
        (shared_address, old_address),
        (shared_masked, old_masked),
        (zero.clone(), OldMachineTerm::uint64_constant(0)),
        (
            KernelTerm::machine_word(format, 1),
            OldMachineTerm::uint64_constant(1),
        ),
    ] {
        for reverse in [false, true] {
            let [left, right] = if reverse {
                [zero.clone(), shared.clone()]
            } else {
                [shared.clone(), zero.clone()]
            };
            let [expected_left, expected_right] = if reverse {
                [OldMachineTerm::uint64_constant(0), old.clone()]
            } else {
                [old.clone(), OldMachineTerm::uint64_constant(0)]
            };
            let expected = Proposition::condition_is(
                StoredConditionTerm::uint64_equal(expected_left, expected_right),
                true,
            );
            let exact = finite_sequence_equalities(&sequence(left), &sequence(right)).unwrap();
            assert_eq!(exact, [expected]);
            assert!(!shared.has_cached_native_argument());
        }
    }
}

mod scaling_tests {
    use super::*;
    include!("../../scaling_tests/kernel/spec/sequence_term_tests.rs");
}

#[test]
fn mixed_sequence_slots_keep_the_written_read_and_equality_reductions() {
    use MachineIntegerType as T;
    let _session = VerificationSession::enter();
    let base = SymbolicMemory::global_pointer("mixed-sequence-slot");
    let point = ExecutionState::new().program_point().for_exact_read();
    for format in [
        T::Int8,
        T::UInt8,
        T::Int16,
        T::UInt16,
        T::Int32,
        T::UInt32,
        T::Int64,
        T::UInt64,
    ] {
        let ty = format.program_type();
        let kind = LoadKind::of_type(ty).unwrap();
        let root =
            crate::kernel::KernelMemoryRead::at(point.clone(), &base).scalar_operand(format, kind);
        let native_read = crate::kernel::wrap_exact_machine_value(
            format,
            OldMachineTerm::read_named(point.clone(), base.clone(), kind),
        );
        let zero = crate::kernel::wrap_exact_machine_value(
            format,
            OldMachineTerm::narrow_constant(format, 0),
        );
        let sequence = |values| SequenceTerm {
            element_type: Some(ty),
            node: std::sync::Arc::new(SequenceTermNode::Literal(values)),
        };
        let selected = sequence(SequenceValues::from_values([ExecutionValue::Shared(
            root.clone(),
        )]));
        let literal = sequence(SequenceValues::from(vec![zero.clone()]));
        let exports = KernelTermExport::machine_export_count();
        for (lhs, rhs, a, b) in [
            (&selected, &literal, &native_read, &zero),
            (&literal, &selected, &zero, &native_read),
        ] {
            let components = finite_sequence_equalities(lhs, rhs).unwrap();
            assert_eq!(components.len(), 1);
            let expected =
                program_value_comparison_proposition(a, ComparisonOperator::Equal, b).unwrap();
            assert_eq!(components[0], expected);
        }
        let member: StoredProgramValue = ExecutionValue::Shared(root.clone()).into();
        let membership = sequence_membership_disjunction(&member, &literal);
        assert_eq!(
            membership,
            finite_sequence_equalities(&selected, &literal).unwrap()[0]
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(!root.has_cached_native_argument());
    }
}

#[test]
fn compact_sequence_reads_keep_their_selected_points_and_written_outputs_cold() {
    let _session = VerificationSession::enter();
    let cell = SymbolicMemory::global_pointer("compact-sequence-read");
    let before = ExecutionState::new();
    let after = before.clone().with_memory(before.memory().clone().store(
        cell.clone(),
        ProgramValue::UInt16(OldMachineTerm::narrow_constant(
            MachineIntegerType::UInt16,
            1,
        )),
    ));
    let reads = [&before, &after].map(|state| {
        ProgramValue::UInt16(OldMachineTerm::read_named(
            state.program_point().for_exact_read(),
            cell.clone(),
            LoadKind::UInt16,
        ))
    });
    assert_ne!(reads[0], reads[1]);
    let sequences = reads.each_ref().map(|read| SequenceTerm {
        element_type: Some(ProgramType::UInt16),
        node: std::sync::Arc::new(SequenceTermNode::Literal(SequenceValues::from_values([
            ExecutionValue::Native(read.clone()),
        ]))),
    });
    for i in 0..sequences.len() {
        let j = 1 - i;
        let member = StoredProgramValue::from(reads[i].clone());
        assert!(member.retained().root().is_none());
        let expected =
            program_value_comparison_proposition(&reads[i], ComparisonOperator::Equal, &reads[j])
                .unwrap();
        assert_eq!(
            sequence_membership_disjunction(&member, &sequences[j]),
            expected
        );
        assert_eq!(
            finite_sequence_equalities(&sequences[i], &sequences[j]),
            Some(vec![expected])
        );
        assert!(!member.retained().has_written_machine_output());
    }
    for sequence in &sequences {
        let SequenceTermNode::Literal(values) = sequence.node.as_ref() else {
            unreachable!();
        };
        let value = values.retained_element(0).unwrap();
        assert!(value.root().is_none());
        assert!(!value.has_written_machine_output());
    }
}

#[test]
fn wide_sequence_membership_uses_integer_equality_and_refuses_unadmitted_calls() {
    use crate::kernel::{KernelMemoryRead, KernelTermExport, MachineIntegerType as T};
    let _session = VerificationSession::enter();
    let state = ExecutionState::new();
    let point = state.program_point().for_exact_read();
    let address = Address::symbolic(Variable(1_031_860));
    for format in [T::Int128, T::UInt128] {
        let ty = format.program_type();
        let read = KernelMemoryRead::at(point.clone(), &address)
            .scalar_operand(format, LoadKind::of_type(ty).unwrap());
        let member: StoredProgramValue = ExecutionValue::Shared(read.clone()).into();
        let literal = crate::kernel::wrap_exact_machine_value(
            format,
            OldMachineTerm::narrow_constant(format, 27),
        );
        let sequence = |values| SequenceTerm {
            element_type: Some(ty),
            node: std::sync::Arc::new(SequenceTermNode::Literal(values)),
        };
        let native_read = crate::kernel::wrap_exact_machine_value(
            format,
            OldMachineTerm::read_named(
                point.clone(),
                address.clone(),
                LoadKind::of_type(ty).unwrap(),
            ),
        );
        let expected =
            program_value_comparison_proposition(&native_read, ComparisonOperator::Equal, &literal)
                .unwrap();
        let call =
            KernelTerm::checked_call(KernelType::Program(ty), "wide_member".into(), Vec::new());
        let exports = KernelTermExport::machine_export_count();
        assert_eq!(
            sequence_membership_disjunction(
                &member,
                &sequence(SequenceValues::from(vec![literal]))
            ),
            expected
        );
        let calls = sequence(SequenceValues::from_values([ExecutionValue::Shared(
            call.clone(),
        )]));
        assert!(
            sequence_member_comparisons(&member, &calls)
                .next()
                .is_none()
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(!read.has_cached_native_argument());
        assert!(!call.has_cached_native_argument());
    }
}

#[test]
fn refinement_sequence_slots_preserve_numeric_projection_and_left_carrier_refusal() {
    use crate::kernel::{Pointer, PointerIntegerKind, PointerIntegerValue};
    let _session = VerificationSession::enter();
    let ty = ProgramType::UInt64;
    let numeric = ProgramValue::UInt64(OldMachineTerm::uint64_constant(9));
    let tagged = ProgramValue::PointerInteger(PointerIntegerValue {
        numeric: Box::new(numeric.clone()),
        pointer: Box::new(Pointer::new(
            Address::symbolic(Variable(1_031_849)),
            ProgramType::Int32Pointer,
        )),
        kind: PointerIntegerKind::Tagged,
    });
    let sequence = |values| SequenceTerm {
        element_type: Some(ty),
        node: std::sync::Arc::new(SequenceTermNode::Literal(values)),
    };
    let lhs = sequence(SequenceValues::from(vec![numeric.clone()]));
    let expected =
        program_value_comparison_proposition(&numeric, ComparisonOperator::Equal, &tagged).unwrap();
    for values in [
        SequenceValues::from(vec![tagged.clone()]),
        SequenceValues::from_values([ExecutionValue::Native(tagged)]),
    ] {
        let rhs = sequence(values);
        assert_eq!(
            finite_sequence_equalities(&lhs, &rhs),
            Some(vec![expected.clone()])
        );
        assert_eq!(
            paired_sequence_integer_equalities(&lhs, &rhs).collect::<Vec<_>>(),
            vec![expected.clone()]
        );
        assert!(finite_sequence_equalities(&rhs, &lhs).is_none());
        assert!(
            paired_sequence_integer_equalities(&rhs, &lhs)
                .next()
                .is_none()
        );
    }
    let longer = sequence(SequenceValues::from(vec![numeric.clone(), numeric]));
    assert_eq!(paired_sequence_integer_equalities(&lhs, &longer).count(), 1);
}

#[test]
fn float_sequence_membership_preserves_read_points_and_ieee_reductions() {
    let _session = VerificationSession::enter();
    let address = Address::symbolic(Variable(1_031_861));
    for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
        let ty = format.program_type();
        let word = |n| match format {
            KernelFloatType::Float32 => OldMachineTerm::uint32_constant(n as u32),
            KernelFloatType::Float64 => OldMachineTerm::uint64_constant(n),
        };
        let (sign, nan) = match format {
            KernelFloatType::Float32 => (1 << 31, u64::from(f32::NAN.to_bits())),
            KernelFloatType::Float64 => (1 << 63, f64::NAN.to_bits()),
        };
        let value = |n| format.value(word(n));
        let zero = value(0);
        let memory = SymbolicMemory::new();
        let selected = std::array::from_fn::<_, 2, _>(|_| {
            let point = ProgramPoint::starting_at(&memory).for_exact_read();
            KernelTerm::float_read(format, point, address.shared().clone())
        });
        assert_ne!(selected[0], selected[1]);
        let compare = |element: ExecutionValue, values| {
            let sequence = SequenceTerm {
                element_type: Some(ty),
                node: std::sync::Arc::new(SequenceTermNode::Literal(values)),
            };
            sequence_membership_disjunction(&element.into(), &sequence)
        };
        let exports = KernelTermExport::float_export_count();
        for (left, right) in [(&selected[0], &selected[1]), (&selected[1], &selected[0])] {
            let claim = compare(
                ExecutionValue::Shared(left.clone()),
                SequenceValues::from_values([ExecutionValue::Shared(right.clone())]),
            );
            let Proposition::ConditionIs(condition, true) = claim else {
                panic!("expected a float equality")
            };
            let (actual_format, op, [a, b]) = condition.producer_view().float_comparison().unwrap();
            assert_eq!(actual_format, format);
            assert_eq!(op, ComparisonOperator::Equal);
            assert_eq!(a.retained_operand(), *left);
            assert_eq!(b.retained_operand(), *right);
        }
        // Build an explicitly supplied conditional without applying a constructor reduction.
        let conditional = format.value(OldMachineTerm::If {
            condition: StoredConditionTerm::constant(true),
            then_term: Box::new(word(sign)),
            else_term: Box::new(word(nan)),
        });
        for (left, right, equal) in [
            (conditional, zero.clone(), true),
            (value(nan), value(nan), false),
        ] {
            let root = FloatOperandView::from_value(&left)
                .unwrap()
                .retained_operand();
            let expected = Proposition::condition_is(StoredConditionTerm::constant(equal), true);
            assert_eq!(
                compare(
                    ExecutionValue::Shared(root.clone()),
                    SequenceValues::from(vec![right.clone()])
                ),
                expected
            );
            assert_eq!(
                compare(
                    ExecutionValue::Native(right),
                    SequenceValues::from_values([ExecutionValue::Shared(root)])
                ),
                expected
            );
        }
        assert_eq!(KernelTermExport::float_export_count(), exports);
        assert!(
            selected
                .iter()
                .all(|root| !root.has_cached_native_argument())
        );
    }
}

#[test]
fn algebraic_membership_borrows_the_selected_calls_and_refuses_an_integer_slot() {
    let _session = VerificationSession::enter();
    let ty = crate::kernel::KernelMatch::test_scrutinee(vec![]).algebraic_type;
    let cell = Address::symbolic(Variable(10_993_437));
    let state = ExecutionState::new();
    let read = StoredMachineTerm::read_at(&state, &cell, MachineIntegerType::Int32);
    let word = read.root().unwrap().clone();
    let left =
        KernelTerm::algebraic_call(ty.clone(), "left_member".into(), vec![(word.clone(), None)]);
    let right = KernelTerm::algebraic_call(ty, "right_member".into(), vec![(word.clone(), None)]);
    let element = StoredProgramValue::from(ExecutionValue::Shared(left.clone()));
    let sequence = SequenceTerm {
        element_type: Some(element.program_type()),
        node: std::sync::Arc::new(SequenceTermNode::Literal(SequenceValues::from_values([
            ExecutionValue::Native(int32(0)),
            ExecutionValue::Shared(right.clone()),
        ]))),
    };
    let exports = crate::kernel::KernelTermExport::machine_export_count();
    let mut comparisons = sequence_member_comparisons(&element, &sequence);
    let Some(Proposition::ConditionIs(condition, true)) = comparisons.next() else {
        panic!("an algebraic equality");
    };
    assert_eq!(
        condition.operand_view().algebraic_equality(),
        Some([left.clone(), right.clone()])
    );
    assert!(comparisons.next().is_none());
    assert_eq!(
        crate::kernel::KernelTermExport::machine_export_count(),
        exports
    );
    assert!(!left.has_cached_native_argument());
    assert!(!right.has_cached_native_argument());
    assert!(!word.has_cached_machine_leaf());

    // Request written output after checking the retained path's cold caches.
    let written = StoredProgramValue::from(ExecutionValue::Shared(right));
    let expected = program_value_comparison_proposition(
        element.old_form(),
        ComparisonOperator::Equal,
        written.old_form(),
    )
    .expect("written algebraic equality");
    let Proposition::ConditionIs(expected, true) = expected else {
        panic!("written algebraic equality");
    };
    assert!(
        condition
            .operand_view()
            .syntax_equal(expected.operand_view())
    );
}

#[test]
fn wide_pointer_membership_keeps_both_counts_cold() {
    let _session = VerificationSession::enter();
    let base = Address::symbolic(Variable(10_993_438));
    let thin = ProgramValue::typed_pointer(base, ProgramType::UInt8Pointer);
    let ProgramValue::Pointer(thin) = thin else {
        panic!("thin pointer");
    };
    let format = MachineIntegerType::UInt64;
    let guard = KernelTerm::variable(KernelType::Bool, Variable(10_993_439));
    let count = |bits| {
        KernelTerm::machine_if_shared(
            format,
            [
                guard.clone(),
                KernelTerm::written_machine_literal(format, bits),
                KernelTerm::written_machine_literal(format, 0),
            ],
        )
    };
    let counts = [count(1), count(2)];
    let pointers = counts
        .each_ref()
        .map(|count| thin.shared().with_element_count(count.clone()));
    let [left, right] = pointers
        .clone()
        .map(|pointer| ExecutionValue::Shared(KernelTerm::shared_pointer_value(pointer)));
    let element = StoredProgramValue::from(left);
    let sequence = SequenceTerm {
        element_type: Some(element.program_type()),
        node: std::sync::Arc::new(SequenceTermNode::Literal(SequenceValues::from_values([
            right,
        ]))),
    };
    let exports = crate::kernel::KernelTermExport::machine_export_count();
    let mut comparisons = sequence_member_comparisons(&element, &sequence);
    let Some(Proposition::ConditionIs(condition, true)) = comparisons.next() else {
        panic!("complete pointer equality");
    };
    let Some(crate::kernel::PointerEquality::Pointer([left, right])) = condition.pointer_equality()
    else {
        panic!("complete pointer operands");
    };
    for ((pointer, expected), count) in [left, right].into_iter().zip(&pointers).zip(&counts) {
        assert!(pointer.same_source_payload(expected));
        assert_eq!(pointer.len(), Some(count));
        assert!(!count.has_cached_machine_leaf());
    }
    assert!(comparisons.next().is_none());
    assert_eq!(
        crate::kernel::KernelTermExport::machine_export_count(),
        exports
    );
}

#[test]
fn null_pointer_membership_uses_retained_addresses_in_both_orders() {
    let _session = VerificationSession::enter();
    let addresses = [Address::symbolic(Variable(10_993_440)), Address::null()];
    let roots = addresses.clone().map(|address| {
        let pointer = Pointer::new(address, ProgramType::UInt8Pointer);
        KernelTerm::shared_pointer_value(pointer.shared().clone())
    });
    for [left, right] in [[0, 1], [1, 0]] {
        let element = StoredProgramValue::from(ExecutionValue::Shared(roots[left].clone()));
        let sequence = SequenceTerm {
            element_type: Some(element.program_type()),
            node: std::sync::Arc::new(SequenceTermNode::Literal(SequenceValues::from_values([
                ExecutionValue::Shared(roots[right].clone()),
            ]))),
        };
        let expected = Proposition::condition_is(
            StoredConditionTerm::address_equal(&addresses[left], &addresses[right]),
            true,
        );
        let mut comparisons = sequence_member_comparisons(&element, &sequence);
        assert_eq!(comparisons.next(), Some(expected));
        assert!(comparisons.next().is_none());
        assert!(!roots[left].has_cached_native_argument());
        assert!(!roots[right].has_cached_native_argument());
    }
}

#[test]
fn thin_pointer_membership_keeps_written_domain_selection_without_export() {
    let _session = VerificationSession::enter();
    let base = Address::symbolic(Variable(10_993_441));
    let left = Pointer::new(base.clone(), ProgramType::Int32Pointer);
    let displaced = left
        .clone()
        .with_address(base.with_offset(AddressOffset::constant(4)));
    let other = Pointer::new(
        Address::symbolic(Variable(10_993_442)),
        ProgramType::Int32Pointer,
    );
    for right in [displaced, other] {
        for [left, right] in [[&left, &right], [&right, &left]] {
            let expected = program_value_comparison_proposition(
                &ProgramValue::Pointer(left.clone()),
                ComparisonOperator::Equal,
                &ProgramValue::Pointer(right.clone()),
            )
            .expect("written thin pointer equality");
            let roots = [left, right]
                .map(|pointer| KernelTerm::shared_pointer_value(pointer.shared().clone()));
            let element = StoredProgramValue::from(ExecutionValue::Shared(roots[0].clone()));
            let sequence = SequenceTerm {
                element_type: Some(element.program_type()),
                node: std::sync::Arc::new(SequenceTermNode::Literal(SequenceValues::from_values(
                    [ExecutionValue::Shared(roots[1].clone())],
                ))),
            };
            let mut comparisons = sequence_member_comparisons(&element, &sequence);
            assert_eq!(comparisons.next(), Some(expected));
            assert!(comparisons.next().is_none());
            assert!(roots.iter().all(|root| !root.has_cached_native_argument()));
        }
    }
}

#[test]
fn incompatible_pointer_membership_refuses_with_cold_subobject_widths() {
    use crate::kernel::{SharedPointer, primitives::KernelSubobjectBounds};

    let _session = VerificationSession::enter();
    let format = MachineIntegerType::Int32;
    let address = Address::symbolic(Variable(10_993_450));
    let make_pointer = |id, program_type| {
        let guard = KernelTerm::variable(KernelType::Bool, Variable(id));
        let width = KernelTerm::machine_if_shared(
            format,
            [
                guard,
                KernelTerm::written_machine_literal(format, 8),
                KernelTerm::written_machine_literal(format, 16),
            ],
        );
        let pointer = Pointer::new(address.clone(), program_type)
            .with_provenance(Address::symbolic(Variable(id + 1)));
        let mut payload = pointer.shared().node().clone();
        payload.array = payload.array.with_bounds(Some(KernelSubobjectBounds::new(
            payload.address.clone(),
            width,
        )));
        SharedPointer::new(payload)
    };
    let pointers = [
        make_pointer(10_993_451, ProgramType::UInt8Pointer),
        make_pointer(10_993_453, ProgramType::UInt16Pointer),
    ];
    let [left, right] = pointers
        .clone()
        .map(|pointer| ExecutionValue::Shared(KernelTerm::shared_pointer_value(pointer)));
    let element = StoredProgramValue::from(left);
    let sequence = SequenceTerm {
        element_type: Some(ProgramType::UInt16Pointer),
        node: std::sync::Arc::new(SequenceTermNode::Literal(SequenceValues::from_values([
            right,
        ]))),
    };
    let exports = crate::kernel::KernelTermExport::machine_export_count();
    assert!(
        sequence_member_comparisons(&element, &sequence)
            .next()
            .is_none()
    );
    assert_eq!(
        crate::kernel::KernelTermExport::machine_export_count(),
        exports
    );
    for pointer in &pointers {
        assert!(matches!(
            pointer.node().array.bounds().unwrap().written_width(),
            MachineOperandView::Shared(_)
        ));
    }
}
