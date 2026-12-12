use super::*;

#[test]
fn pure_call_literal_array_cast_keeps_exact_arguments() {
    use crate::kernel::effective_type::{CAccessClass, CScalarClass};
    use crate::kernel::{KernelTermNode, SpecPureFunctionArgument, StringLiteralId};
    use ProgramType::{Int8, Int8Pointer, UInt8, UInt8Pointer, UInt64};

    let _session = crate::kernel::VerificationSession::enter();
    let literal = |ordinal| {
        crate::kernel::Pointer::new(
            crate::kernel::SymbolicMemory::string_literal_pointer(
                &StringLiteralId::new("report", ordinal),
                b"%d\0",
            ),
            Int8Pointer,
        )
    };
    let view = |pointer, target| {
        cast_pure_function_array_pointer(
            SpecExpression::value(ProgramValue::Pointer(pointer)),
            target,
        )
    };
    let state = ExecutionState::new().begin_function_entry_memory();
    let later = ExecutionState::new().begin_function_entry_memory();
    let observe = |state: &ExecutionState, pointer, element_type| {
        let call = SpecExpression::PureFunctionApplication {
            name: "width".into(),
            arguments: vec![SpecPureFunctionArgument::ArrayRef {
                point: Some(SpecPoint::Current),
                pointer,
                element_type,
            }],
            result_type: UInt64,
            pointer_result: None,
            result_object_class: None,
        };
        crate::kernel::program_evaluate_retained_spec_expression(
            state,
            &call,
            None,
            &crate::kernel::PureFactContext::new(),
        )
        .unwrap()
        .value
    };
    let original = literal(0);
    let pointer = view(original.clone(), UInt8Pointer);
    let first = observe(&state, pointer.clone(), UInt8);
    assert_eq!(first, observe(&state, pointer.clone(), UInt8));
    assert_ne!(first, observe(&later, pointer, UInt8));
    assert_ne!(
        first,
        observe(&state, view(literal(1), UInt8Pointer), UInt8)
    );

    let class = CAccessClass::Scalar(CScalarClass::Char);
    let qualified = original
        .clone()
        .with_declared_object_class(Some(class.clone()));
    let SpecExpression::Value(qualified_view) = view(qualified, UInt8Pointer) else {
        panic!("expected a formed literal view");
    };
    let qualified_pointer = qualified_view.pointer().unwrap();
    assert_eq!(qualified_pointer.object_class(), Some(class));
    assert_eq!(qualified_pointer.provenance(), original.provenance());
    assert_ne!(
        first,
        observe(&state, SpecExpression::Value(qualified_view), UInt8)
    );
    assert_ne!(
        first,
        observe(&state, view(original.clone(), Int8Pointer), Int8)
    );

    let destination = ProgramType::SlicePointer(crate::kernel::SliceElement::UInt8);
    let unsupported = view(original, destination);
    assert!(matches!(unsupported, SpecExpression::Cast(_, ty) if ty == destination));
    assert!(
        crate::kernel::program_evaluate_retained_spec_expression(
            &state,
            &unsupported,
            None,
            &crate::kernel::PureFactContext::new(),
        )
        .is_err()
    );
    assert!(matches!(first.node(), KernelTermNode::Call { .. }));
}

#[test]
fn addressed_result_members_bind_the_builtin_and_preserve_explicit_program_names() {
    let state = ExecutionState::new();
    let retained_states = RecordedStates::new();
    let predicates = PredicateEnvironment::new(&[]);
    let functions = ClickFunctionEnvironment::new(&[]);
    let (mut lowerer, mut context) = fixed_state_elaboration(
        BTreeMap::new(),
        BTreeMap::new(),
        &state,
        ProgramValueBindings::new(),
        ProgramValueBindings::new(),
        None,
        &retained_states,
        SpecDefinitions::new(&predicates, &functions),
        BTreeSet::new(),
        BTreeMap::new(),
    );
    // The contract result, a C variable `result`, and `bound` are declared
    // pointers whose member at offset 8 the addresses below select.
    lowerer.result_type = ProgramType::Int32Pointer;
    lowerer.program_parameter_types = std::sync::Arc::new(BTreeMap::from([
        ("bound".to_string(), ProgramType::Int32Pointer),
        ("result".to_string(), ProgramType::Int32Pointer),
    ]));
    context.contract_result_in_scope = true;
    let member = |name: &str| {
        crate::kernel::program_expression::typed_load(
            ProgramExpression::Subobject {
                pointer: Box::new(ProgramExpression::PointerOffsetBytes {
                    pointer: Box::new(ProgramExpression::Variable(name.into())),
                    bytes: 8.into(),
                }),
                width: 4,
            },
            ProgramType::Int32,
        )
    };
    for (base, expected, in_scope, operand_name) in [
        (
            SyntaxTerm::ProgramExpression(ProgramExpression::Variable("result".into())),
            crate::kernel::CONTRACT_RESULT,
            true,
            "result",
        ),
        (
            SyntaxTerm::ProgramBinding("result".into()),
            crate::kernel::BindingName::from("result"),
            true,
            "result",
        ),
        (
            SyntaxTerm::ProgramExpression(ProgramExpression::Variable("bound".into())),
            crate::kernel::BindingName::from("bound"),
            false,
            "bound",
        ),
    ] {
        context.contract_result_in_scope = in_scope;
        let place = member(operand_name);
        let expression = SyntaxTerm::CUnary {
            operand: Box::new(SyntaxTerm::Field {
                pointee_struct: None,
                base: Box::new(base),
                field: "value".into(),
                field_type: Some(crate::languages::interface::InterfaceType::Int32),
                lowered: place.clone(),
                offset_bytes: 8.into(),
            }),
            op: CUnaryOp::split(&ProgramExpression::AddressOf(Box::new(member("result"))))
                .expect("an address is a unary C operation")
                .0,
        };
        let lowered = lowerer
            .lower_written_native_term(&expression, &context)
            .expect("the selected member address lowers in the result scope");
        assert_eq!(
            lowered,
            SpecExpression::ObjectAddress(Box::new(crate::kernel::SpecObjectAddress {
                base: Box::new(SpecExpression::ProgramExpression(
                    ProgramExpression::Variable(expected)
                )),
                steps: vec![
                    crate::kernel::SpecAddressStep::Subobject { width: 4 },
                    crate::kernel::SpecAddressStep::OffsetBytes { bytes: 8.into() }
                ],
                value_type: ProgramType::Int32,
                volatile: false,
                pointee_constant: false,
                access_class: None,
                source: Default::default(),
                checked: false,
            })),
        );
    }
}

#[test]
fn struct_pointer_arithmetic_through_uint64_cast_uses_layout_width() {
    let function = crate::languages::c::syntax::parse_function(
        r#"
            struct pair {
                int32 a;
                int64 b;
            };
            int32 f(struct pair* p, int32 i) { return 0; }
        "#,
    )
    .expect("struct pointer function should parse");
    let state = ExecutionState::new();
    let retained_states = RecordedStates::new();
    let predicates = PredicateEnvironment::new(&[]);
    let functions = ClickFunctionEnvironment::new(&[]);
    let (lowerer, context) = fixed_state_elaboration(
        BTreeMap::new(),
        BTreeMap::new(),
        &state,
        ProgramValueBindings::new(),
        ProgramValueBindings::new(),
        None,
        &retained_states,
        SpecDefinitions::new(&predicates, &functions),
        BTreeSet::new(),
        parameter_pointer_element_widths(function.parameters()),
    );
    let pointer_add = ProgramExpression::Add(
        Box::new(ProgramExpression::Variable("p".into())),
        Box::new(ProgramExpression::Variable("i".into())),
    );
    let cast = ProgramExpression::Cast {
        expression: Box::new(pointer_add),
        target_type: ProgramType::UInt64,
        integer_mode: crate::kernel::IntegerCastMode::Standard,
        pointee_struct: None,
        pointee_struct_size: None,
        pointee_volatile: false,
        pointee_constant: false,
        explicit_qualification: false,
    };
    let lowered = lowerer
        .lower_program_expression_to_spec(&cast, &context)
        .expect("pointer arithmetic should lower");
    let SpecExpression::Cast(pointer, ProgramType::UInt64) = lowered else {
        panic!("expected a preserved uint64 cast around pointer arithmetic");
    };
    let SpecExpression::PointerOffset { byte_width, .. } = pointer.as_ref() else {
        panic!("expected pointer arithmetic to lower as a pointer offset");
    };
    assert_eq!(*byte_width, 16);
}

#[test]
fn integer_binder_contexts_share_unrelated_machine_bindings() {
    use crate::kernel::{IntegerTerm, SpecIntegerExpression};
    let mut all_costs = Vec::new();
    for unrelated in [0, 64, 256, 1024] {
        let context = SpecElaborationContext {
            values: (0..unrelated)
                .map(|index| {
                    (
                        format!("unrelated{index}"),
                        SpecExpression::value(crate::kernel::test_terms::int32_variable_value(
                            index,
                        )),
                    )
                })
                .collect(),
            ..SpecElaborationContext::default()
        };
        let mut costs = Vec::new();
        for depth in [8, 16, 32, 64] {
            let before = crate::persistent::persistent_node_allocations();
            let mut scope = context.clone();
            assert_eq!(crate::persistent::persistent_node_allocations(), before);
            for index in 0..depth {
                let mut child = scope.clone();
                child.integer_values.insert(
                    format!("bound{index}"),
                    SpecIntegerExpression::Term(IntegerTerm::var(Variable(index + 2000)).into()),
                );
                assert!(child.values.shares_root_with(&context.values));
                assert!(
                    child
                        .algebraic_values
                        .shares_root_with(&context.algebraic_values)
                );
                assert!(child.array_refs.shares_root_with(&context.array_refs));
                scope = child;
            }
            assert_eq!(context.integer_values.len(), 0);
            assert_eq!(scope.integer_values.len(), depth as usize);
            costs.push(crate::persistent::persistent_node_allocations() - before);
        }
        for pair in costs.windows(2) {
            assert!(pair[1] <= pair[0] * 3, "{costs:?}");
        }
        all_costs.push(costs);
    }
    assert!(
        all_costs.windows(2).all(|pair| pair[0] == pair[1]),
        "{all_costs:?}"
    );
}

thread_local! {
    pub(super) static PROPOSITION_VISITS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[test]
fn nested_state_propositions_lower_with_small_frames_and_linear_visits() {
    std::thread::Builder::new()
        .name("small-stack-proposition-lowering".into())
        .stack_size(1024 * 1024)
        .spawn(|| {
            let state = ExecutionState::new().with_local("x", int32(7));
            let predicates = PredicateEnvironment::new(&[]);
            let functions = ClickFunctionEnvironment::new(&[]);
            let mut retained_states = RecordedStates::default();
            retained_states.insert(ProgramPointSelector::test_entry("before".into()), state.clone());
            let atom = || SyntaxProposition::Comparison {
                left: SyntaxTerm::At {
                    selector: ProgramPointSelector::test_entry("before".into()),
                    expression: Box::new(SyntaxTerm::ProgramExpression(
                        ProgramExpression::Variable("x".into()),
                    )),
                },
                operator: ComparisonOperator::Equal,
                right: SyntaxTerm::ProgramExpression(crate::kernel::program_expression::int32_literal(7)),
            };
            for depth in [4, 8, 16, 32] {
                let mut proposition = atom();
                for level in 0..depth {
                    let left = Box::new(atom());
                    let right = Box::new(proposition);
                    proposition = match level % 3 {
                        0 => SyntaxProposition::And(left, right),
                        1 => SyntaxProposition::Or(left, right),
                        _ => SyntaxProposition::Implies(left, right),
                    };
                }
                let (mut lowerer, context) = fixed_state_elaboration(
                    BTreeMap::new(),
                    BTreeMap::new(),
                    &state,
                    ProgramValueBindings::from([("x".into(), int32(7))]),
                    ProgramValueBindings::from([("x".into(), int32(9))]),
                    None,
                    &retained_states,
                    SpecDefinitions::new(&predicates, &functions),
                    BTreeSet::new(),
                    BTreeMap::new(),
                );
                PROPOSITION_VISITS.with(|visits| visits.set(0));
                let lowered = lowerer
                    .click_proposition_to_spec_proposition(&proposition, &context)
                    .unwrap();
                assert_eq!(
                    PROPOSITION_VISITS.with(|visits| visits.get()),
                    2 * depth + 1
                );
                let mut pending = vec![&lowered];
                let mut leaves = 0;
                while let Some(node) = pending.pop() {
                    match node {
                        SpecProposition::And(left, right)
                        | SpecProposition::Or(left, right)
                        | SpecProposition::Implies(left, right) => {
                            pending.push(left);
                            pending.push(right);
                        }
                        SpecProposition::Comparison { left, right, .. } => {
                            assert!(
                                matches!(left, SpecExpression::Value(value) if value.old_form() == &int32(7))
                            );
                            assert!(
                                matches!(right, SpecExpression::Value(value) if value.old_form() == &int32(7))
                            );
                            leaves += 1;
                        }
                        _ => panic!("lowering changed the proposition shape"),
                    }
                }
                assert_eq!(leaves, depth + 1);
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

/// A `decreases` component is refused when it names a state of its own,
/// wherever inside the component that state is named. The kernel reads the one
/// declared component at two states and ranks the values; a component that
/// fixes its own state reads one state twice, so both `old(...)` and any
/// `at(...)` state, including a loop's own entry, are refused.
#[test]
fn a_fixed_state_anywhere_in_a_measure_is_found() {
    let current = SyntaxTerm::ProgramBinding("n".to_string());
    assert!(fixed_measure_state(&current).is_none());

    let old = SyntaxTerm::Subtract(
        Box::new(current.clone()),
        Box::new(SyntaxTerm::Old(Box::new(current.clone()))),
    );
    assert!(matches!(
        fixed_measure_state(&old),
        Some(FixedMeasureState::Old)
    ));

    let loop_entry = ProgramPointSelector::ProgramPoint(ProgramPointRef {
        region: CodeRegionRef::Loop(0),
        kind: ProgramPointKind::Entry,
    });
    let at = SyntaxTerm::Call {
        name: "head".to_string(),
        arguments: vec![SyntaxTerm::At {
            selector: loop_entry.clone(),
            expression: Box::new(current),
        }],
    };
    let found = fixed_measure_state(&at).expect("a state in a call argument is a state");
    let FixedMeasureState::At(selector) = &found else {
        panic!("the refusal names the state, not `old`");
    };
    assert_eq!(selector, &loop_entry);
    assert_eq!(found.spelling(), "at(loop(0).entry, ...)");
}

#[test]
fn surface_binder_streams_are_their_own_producers() {
    use crate::kernel::Producer;
    let mut next = 7;
    let variable = allocate_quantifier_variable(&mut next, Producer::ProofQuantifier).unwrap();
    assert_eq!(variable, Variable::produced(Producer::ProofQuantifier, 7));
    assert_eq!(next, 8);
    assert_ne!(variable, Variable(7));
    assert_ne!(
        variable,
        Variable::produced(Producer::FunctionQuantifier, 7)
    );
    let mut last = u64::MAX;
    assert!(allocate_quantifier_variable(&mut last, Producer::ProofQuantifier).is_err());

    // Algebraic binders have their own origin, so no index reaches another
    // producer's identities.
    let binder = algebraic_binder_variable(usize::MAX).unwrap();
    assert_eq!(binder.algebraic_binder_index(), Some(usize::MAX as u64));
    assert_ne!(binder, Variable(binder.0));
}

#[test]
fn captured_identities_of_other_producers_do_not_move_the_quantifier_stream() {
    use crate::kernel::Producer;
    let own = Variable::produced(Producer::ProofQuantifier, 12);
    let other = Variable::produced(Producer::FunctionQuantifier, 40);
    let ordinary = Variable((1 << 43) + 17);
    let term = |variable| {
        Box::new(crate::kernel::SpecIntegerExpression::Term(
            crate::kernel::IntegerTerm::var(variable).into(),
        ))
    };
    let captured = crate::kernel::SpecIntegerExpression::Add(
        term(own),
        Box::new(crate::kernel::SpecIntegerExpression::Add(
            term(other),
            term(ordinary),
        )),
    );
    assert_eq!(
        max_spec_integer_expression_variable(&captured, Producer::ProofQuantifier),
        Some(own)
    );
    assert_eq!(
        max_spec_integer_expression_variable(&captured, Producer::ResourceQuantifier),
        None
    );
}

#[cfg(test)]
mod scaling_tests {
    include!("../../../scaling_tests/surface/lowering/annotations/tests.rs");
}

/// One walk's loop index agrees with the per-index walk it replaces at every
/// index, across nested, `for`, `do` and `if`-arm loops, and past the end.
#[test]
fn c_loop_index_agrees_with_the_walk_at_every_loop() {
    let function = crate::languages::c::syntax::parse_function(
        r#"
            int32 f(int32 n) {
                int32 i;
                int32 j;
                i = 0;
                while (i < n) {
                    j = 0;
                    while (j < n) { j = j + 1; }
                    i = i + 1;
                }
                for (i = 0; i < n; i = i + 1) {
                    j = 0;
                    do { j = j + 1; } while (j < n);
                }
                if (n > 0) {
                    while (i > 0) { i = i - 1; }
                } else {
                    do { i = i + 1; } while (i < 2);
                }
                return 0;
            }
        "#,
    )
    .expect("loop function should parse");
    let index = c_loops_by_index(function.body());
    assert_eq!(index.len(), 6);
    for target in 0..index.len() + 2 {
        assert_eq!(
            index.get(target).and_then(Option::as_ref),
            c_loop_by_index(function.body(), target),
            "loop({target})"
        );
    }
}

#[test]
fn ordinary_integer_arithmetic_retains_structure_and_deferred_domain_checks() {
    use crate::kernel::{IntegerTerm as Int, SpecIntegerExpression as Spec};
    let state = ExecutionState::new();
    let retained_states = RecordedStates::new();
    let predicates = PredicateEnvironment::new(&[]);
    let functions = ClickFunctionEnvironment::new(&[]);
    let (mut lowerer, mut context) = fixed_state_elaboration(
        BTreeMap::new(),
        BTreeMap::new(),
        &state,
        ProgramValueBindings::new(),
        ProgramValueBindings::new(),
        None,
        &retained_states,
        SpecDefinitions::new(&predicates, &functions),
        BTreeSet::new(),
        BTreeMap::new(),
    );
    let x = Int::Variable(crate::kernel::Variable(914002));
    context.integer_values = context
        .integer_values
        .with_inserted("x", Spec::Term(x.clone().into()));
    let binding = || Box::new(SyntaxTerm::Binding("x".into()));
    let one = || Box::new(SyntaxTerm::IntegerLiteral("1".into()));
    for (expression, expected) in [
        (SyntaxTerm::Negate(binding()), Int::Negate(x.clone().into())),
        (
            SyntaxTerm::Add(binding(), one()),
            Int::Add(x.clone().into(), Int::constant_i64(1).into()),
        ),
        (
            SyntaxTerm::Subtract(binding(), binding()),
            Int::Subtract(x.clone().into(), x.clone().into()),
        ),
        (
            SyntaxTerm::Multiply(binding(), one()),
            Int::Multiply(x.clone().into(), Int::constant_i64(1).into()),
        ),
    ] {
        assert_eq!(
            lowerer
                .lower_written_integer_term(&expression, &context)
                .unwrap(),
            Spec::Term(expected.into())
        );
    }
    for name in ["truncating_quotient", "truncating_remainder"] {
        let call = |divisor| SyntaxTerm::Call {
            name: name.into(),
            arguments: vec![*binding(), divisor],
        };
        let pure = lowerer
            .lower_written_integer_term(&call(*one()), &context)
            .unwrap();
        assert_eq!(
            pure,
            Spec::Term(if name == "truncating_quotient" {
                Int::TruncatingQuotient(x.clone().into(), Int::constant_i64(1).into()).into()
            } else {
                Int::TruncatingRemainder(x.clone().into(), Int::constant_i64(1).into()).into()
            })
        );
        // A symbolic divisor still needs its ordinary nonzero obligation.
        let deferred = lowerer
            .lower_written_integer_term(&call(*binding()), &context)
            .unwrap();
        assert!(matches!(
            deferred,
            Spec::TruncatingQuotient(..) | Spec::TruncatingRemainder(..)
        ));
    }
}

#[test]
fn fixed_contract_result_is_separate_from_lexical_result_in_old_states() {
    use crate::kernel::{
        ExecutionValue, KernelTerm, KernelTermExport, KernelType, MachineBinaryOp,
        MachineIntegerType,
    };
    let _session = crate::kernel::VerificationSession::enter();
    let word = |id| {
        KernelTerm::machine_binary_shared(
            MachineIntegerType::Int32,
            MachineBinaryOp::Add,
            [id, id + 1].map(|id| {
                KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(id))
            }),
        )
    };
    let [result, current, entry, unrelated] = [996821, 996823, 996825, 996827].map(word);
    let captured =
        |root: &KernelTerm| RetainedProgramValue::from(ExecutionValue::Shared(root.clone()));
    let stored_result = ExecutionValue::Shared(result.clone()).into();
    let state = ExecutionState::new();
    let retained_states = RecordedStates::new();
    let predicates = PredicateEnvironment::new(&[]);
    let functions = ClickFunctionEnvironment::new(&[]);
    let exports = KernelTermExport::machine_export_count();
    let (mut lowerer, context) = fixed_state_elaboration(
        BTreeMap::new(),
        BTreeMap::new(),
        &state,
        [("result".into(), captured(&entry))].into_iter().collect(),
        [
            ("result".into(), captured(&current)),
            ("unrelated".into(), captured(&unrelated)),
        ]
        .into_iter()
        .collect(),
        Some(FixedStateResult::Retained(&stored_result)),
        &retained_states,
        SpecDefinitions::new(&predicates, &functions),
        BTreeSet::new(),
        BTreeMap::new(),
    );
    let old_context = context
        .old_state(&lowerer.entry_values, Some(&state.program_point()))
        .unwrap();
    for (context, lexical) in [(&context, &current), (&old_context, &entry)] {
        for (expression, expected) in [
            (SyntaxTerm::Binding("result".into()), &result),
            (
                SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                    crate::kernel::CONTRACT_RESULT,
                )),
                &result,
            ),
            (SyntaxTerm::ProgramBinding("result".into()), lexical),
        ] {
            let SpecExpression::Value(value) = lowerer
                .lower_written_native_term(&expression, context)
                .unwrap()
            else {
                panic!("fixed program value");
            };
            assert_eq!(value.root(), Some(expected));
        }
    }
    assert_eq!(KernelTermExport::machine_export_count(), exports);
    for root in [result, current, entry, unrelated] {
        assert!(!root.has_cached_native_argument());
    }
}

#[test]
fn common_integer_comparisons_keep_the_written_operator_operands_and_truth() {
    use crate::kernel::{
        IntegerComparisonOperator as Op, IntegerTerm, KernelTermNode, SpecIntegerExpression,
    };
    let _session = crate::kernel::VerificationSession::enter();
    let variable = Variable(999995);
    let bindings = PersistentBinderMap::default().with_inserted(
        "x",
        SpecIntegerExpression::Term(IntegerTerm::Variable(variable).into()),
    );
    let left = SyntaxTerm::Add(
        Box::new(SyntaxTerm::Binding("x".into())),
        Box::new(SyntaxTerm::IntegerLiteral("1".into())),
    );
    let right = SyntaxTerm::Binding("x".into());
    let a: crate::kernel::SharedIntegerTerm = IntegerTerm::Add(
        IntegerTerm::Variable(variable).into(),
        IntegerTerm::constant_i64(1).into(),
    )
    .into();
    let b: crate::kernel::SharedIntegerTerm = IntegerTerm::Variable(variable).into();
    for (operator, expected) in [
        (ComparisonOperator::Equal, Op::Equal),
        (ComparisonOperator::NotEqual, Op::NotEqual),
        (ComparisonOperator::LessThan, Op::LessThan),
        (ComparisonOperator::LessEqual, Op::LessEqual),
        (ComparisonOperator::GreaterThan, Op::GreaterThan),
        (ComparisonOperator::GreaterEqual, Op::GreaterEqual),
    ] {
        let root = lower_surface_integer_comparison(&left, operator, &right, &bindings).unwrap();
        let KernelTermNode::IntegerCompare {
            operator: lowered,
            arguments,
        } = root.node()
        else {
            panic!()
        };
        assert_eq!(*lowered, expected);
        assert!(matches!(
            arguments[0].node(),
            KernelTermNode::IntegerOperation { .. }
        ));
        assert!(matches!(arguments[1].node(), KernelTermNode::Variable(v) if *v == variable));
        let source = SyntaxProposition::Comparison {
            left: left.clone(),
            operator,
            right: right.clone(),
        };
        assert_eq!(
            lower_integer_arithmetic_proposition(&source, &bindings)
                .unwrap()
                .written_integer_comparison(),
            Some((expected, [a.clone(), b.clone()], true))
        );
    }
}

/// `exact(place)` lowers the place as an ordinary read and names only its
/// outermost read by the state in scope (`design/exact-reads.md`): the
/// reads that compute the place's address stay ordinary, and wrapping an
/// inner read makes that read exact too. A place that is not a memory read
/// is refused rather than read as itself.
#[test]
fn an_exact_read_marks_only_its_outermost_read() {
    let state = ExecutionState::new();
    let retained_states = RecordedStates::new();
    let predicates = PredicateEnvironment::new(&[]);
    let functions = ClickFunctionEnvironment::new(&[]);
    let pp = ProgramValue::typed_pointer(
        Address::symbolic(Variable(914_101)),
        ProgramType::Int32PointerPointer,
    );
    let bindings = ProgramValueBindings::from([("pp".into(), pp.clone()), ("x".into(), int32(4))]);
    let (mut lowerer, context) = fixed_state_elaboration(
        BTreeMap::new(),
        BTreeMap::new(),
        &state,
        bindings.clone(),
        bindings,
        None,
        &retained_states,
        SpecDefinitions::new(&predicates, &functions),
        BTreeSet::new(),
        BTreeMap::new(),
    );
    let zero = || Box::new(crate::kernel::program_expression::int32_literal(0));
    // `pp[0]` and `pp[0][0]`, as C places.
    let inner =
        ProgramExpression::Index(Box::new(ProgramExpression::Variable("pp".into())), zero());
    let outer = ProgramExpression::Index(Box::new(inner.clone()), zero());
    let place = |expression: &ProgramExpression| {
        Box::new(SyntaxTerm::ProgramExpression(expression.clone()))
    };
    let mut lower =
        |expression: SyntaxTerm| lowerer.lower_written_native_term(&expression, &context);
    // Returns the read's `exact` flag and, for a read through a pointer read,
    // that inner read's flag.
    fn flags(read: &SpecExpression) -> (bool, Option<bool>) {
        let SpecExpression::MemoryLoad { pointer, exact, .. } = read else {
            panic!("a memory read: {read:?}")
        };
        let inner = match pointer.as_ref() {
            SpecExpression::PointerOffset { pointer, .. } => match pointer.as_ref() {
                SpecExpression::MemoryLoad { exact, .. } => Some(*exact),
                _ => None,
            },
            _ => None,
        };
        (*exact, inner)
    }
    let ordinary = lower(*place(&inner)).unwrap();
    let exact = lower(SyntaxTerm::Exact(place(&inner))).unwrap();
    assert_eq!(flags(&ordinary), (false, None));
    assert_eq!(flags(&exact), (true, None));
    // Apart from naming, the exact read is the ordinary one.
    let unmarked = match exact.clone() {
        SpecExpression::MemoryLoad {
            point,
            pointer,
            value_type,
            ..
        } => SpecExpression::MemoryLoad {
            point,
            pointer,
            value_type,
            exact: false,
        },
        _ => unreachable!(),
    };
    assert_eq!(unmarked, ordinary);

    // `exact(pp[0][0])`: the address read `pp[0]` stays ordinary.
    let outermost = lower(SyntaxTerm::Exact(place(&outer))).unwrap();
    assert_eq!(flags(&outermost), (true, Some(false)));
    assert_eq!(flags(&lower(*place(&outer)).unwrap()), (false, Some(false)));
    // `exact(exact(pp[0])[0])` makes both reads exact.
    let both = lower(SyntaxTerm::Exact(Box::new(SyntaxTerm::Index(
        Box::new(SyntaxTerm::Exact(place(&inner))),
        Box::new(SyntaxTerm::IntegerLiteral("0".into())),
    ))))
    .unwrap();
    assert_eq!(flags(&both), (true, Some(true)));

    // A parameter's value is not a memory read.
    let refused = lower(SyntaxTerm::Exact(Box::new(SyntaxTerm::Binding("x".into())))).unwrap_err();
    assert!(
        refused.contains("`exact` takes a memory read, such as `p[i]` or `h->next`"),
        "{refused}"
    );
}
