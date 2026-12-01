// Scaling tests of `src/surface/proof/surface_synthesis/tests.rs`: deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;
use crate::surface::tests::raw_machine_comparison;

#[test]
fn read_origin_raising_ignores_other_points_with_equal_memory() {
    let _session = crate::kernel::VerificationSession::enter();
    let source = ExecutionState::new().begin_function_entry_memory();
    let point = source.program_point();
    let slot = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(0));
    let indexed = point
        .ordinary_typed_version(&slot, ProgramType::Int32)
        .expect("the read selects its function-entry point");
    let mark = ProgramPointSelector::Mark("original_read".into());
    let current = ExecutionState::new().begin_function_entry_memory();
    let operand = SyntaxTerm::IntegerLiteral("7".into());
    let named = SyntaxTerm::At {
        selector: mark.clone(),
        expression: Box::new(operand.clone()),
    };
    let work = [4, 16, 64, 256].map(|count| {
        let mut points = RecordedStates::new();
        points.insert(mark.clone(), source.clone());
        for index in 0..count {
            let other = ExecutionState::new().begin_function_entry_memory();
            assert_eq!(other.memory(), source.memory());
            points.insert(ProgramPointSelector::Mark(format!("other_{index}")), other);
        }
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            assert_eq!(points.point_reading_load(&point, &slot).unwrap().0, &mark);
            let _points = SynthesisRecordedPointsScope::enter(&points);
            for retained in [&point, &indexed] {
                assert_eq!(
                    synthesize_at_read_origin(retained, &current, |_| Some(operand.clone())),
                    Some(named.clone()),
                );
            }
        });
        work
    });
    assert!(work.iter().all(|units| *units == work[0]), "{work:?}");

    let replacement = source.clone().with_materialized_memory_at_current_point(
        source
            .memory()
            .clone()
            .store(slot, ProgramValue::Int32(OldMachineTerm::constant(7))),
    );
    assert_eq!(replacement.observation_point_id(), point.id());
    let mut points = RecordedStates::new();
    points.insert(mark, replacement);
    let _points = SynthesisRecordedPointsScope::enter(&points);
    assert_eq!(
        synthesize_at_read_origin(&indexed, &current, |_| Some(operand.clone())),
        None
    );
}

#[test]
fn boolean_local_synthesis_round_trips_and_scales_with_local_population() {
    for size in [16usize, 64, 256, 1024] {
        let mut state = ExecutionState::new();
        for index in 0..size {
            state = state.with_local(
                format!("a_{index:04}"),
                crate::kernel::bool_value(OldMachineTerm::Variable(Variable(2000 + index as u64))),
            );
        }
        let value = crate::kernel::bool_value(OldMachineTerm::Variable(Variable(9000)));
        let ProgramValue::Bool(term) = &value else {
            unreachable!()
        };
        state = state.with_local("z_bool", value.clone());
        let (surface, work) = crate::instrumentation::measure_deterministic_work(|| {
            synthesize_surface_bitvector(
                term,
                ParameterBinding::default(),
                &state,
                &BTreeMap::new(),
            )
        });
        let surface = surface.expect("a normalized Boolean local has its source spelling");
        assert_eq!(
            surface,
            SyntaxTerm::ProgramExpression(ProgramExpression::Variable("z_bool".into()))
        );
        assert!(
            work >= size && work <= size + 64,
            "{size} locals: {work} work"
        );
        let equality = SyntaxProposition::Comparison {
            left: surface.clone(),
            operator: ComparisonOperator::Equal,
            right: surface,
        };
        let lowered = relower_written_proposition(&equality, &state).unwrap();
        let Proposition::ConditionIs(condition, true) = &lowered else {
            panic!("expected the retained Boolean equality: {lowered:?}");
        };
        let [left, right] = condition.operand_view().equality().unwrap();
        assert!(left.syntax_equal(right));
        assert_eq!(
            PureFactContext::new().decide_boolean_operand(condition.operand_view()),
            Some(true)
        );
    }
}

#[test]
fn pointer_spelling_skips_cyclic_offsets_and_tries_the_next_local() {
    std::thread::Builder::new()
        .stack_size(1792 * 1024)
        .spawn(|| {
            for size in [1usize, 8, 32, 128] {
                let pointer = Address::new(
                    crate::kernel::AddressBase::ExternalArgument,
                    AddressOffset::constant(0),
                );
                let cyclic = pointer.with_offset(AddressOffset::scaled_int32_node(
                    OldMachineTerm::integer_address(pointer.clone()),
                    4,
                ));
                let mut state = ExecutionState::new();
                for index in 0..size {
                    state = state.with_local(
                        format!("a_{index:04}"),
                        ProgramValue::typed_pointer(cyclic.clone(), ProgramType::Int32Pointer),
                    );
                }
                let synthesize = |state: &ExecutionState| {
                    synthesize_surface_pointer(
                        &pointer,
                        ParameterBinding::default(),
                        state,
                        &BTreeMap::new(),
                    )
                };
                let (missing, work) =
                    crate::instrumentation::measure_deterministic_work(|| synthesize(&state));
                assert!(missing.is_none());
                assert!(work >= size && work <= 4 * size + 64, "{size}: {work}");
                state = state.with_local(
                    "z_pointer",
                    ProgramValue::typed_pointer(pointer.clone(), ProgramType::Int32Pointer),
                );
                for _ in 0..2 {
                    let (found, work) =
                        crate::instrumentation::measure_deterministic_work(|| synthesize(&state));
                    assert_eq!(found, Some(ProgramExpression::Variable("z_pointer".into())));
                    assert!(work >= size && work <= 4 * size + 64, "{size}: {work}");
                }
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn pointer_local_synthesis_skips_unrelated_address_bases() {
    let mut samples = Vec::new();
    for size in [4usize, 16, 64, 256, 1024] {
        let mut state = ExecutionState::new();
        for i in 0..size {
            state = state.with_local(
                format!("a_{i:04}"),
                ProgramValue::pointer(Address::symbolic(Variable(982_000 + i as u64))),
            );
        }
        let base = Address::symbolic(Variable(984_000));
        state = state.with_local("z_base", ProgramValue::pointer(base.clone()));
        let selected = base.offset_by_bytes(8);
        let (expression, work) = crate::instrumentation::measure_deterministic_work(|| {
            synthesize_surface_pointer(
                &selected,
                ParameterBinding::default(),
                &state,
                &BTreeMap::new(),
            )
        });
        assert_eq!(
            expression,
            Some(ProgramExpression::Add(
                Box::new(ProgramExpression::Variable("z_base".into())),
                Box::new(ProgramExpression::Value(int32(2))),
            ))
        );
        samples.push(work);
    }
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 32),
        "{samples:?}"
    );
}

#[test]
fn integer_division_synthesis_work_tracks_the_selected_expression() {
    use crate::kernel::{IntegerTerm, SharedIntegerTerm};
    let variable = Variable(8_410_000);
    let names = (BTreeMap::<_, String>::from([(variable, "n".to_string())]))
        .into_iter()
        .map(|(var, name)| (var, SurfaceBinder::from(name)))
        .collect::<BTreeMap<_, _>>();
    let state = ExecutionState::new();
    let samples = [4usize, 8, 16, 32].map(|size| {
        let mut term: SharedIntegerTerm = IntegerTerm::Variable(variable).into();
        for level in 0..size {
            let divisor = IntegerTerm::Constant(4.into()).into();
            term = if level % 2 == 0 {
                IntegerTerm::TruncatingQuotient(term, divisor)
            } else {
                IntegerTerm::TruncatingRemainder(term, divisor)
            }
            .into();
        }
        let _scope = SurfaceSynthesisScope::enter();
        let surface =
            synthesize_surface_integer(&term, ParameterBinding::default(), &state, &names)
                .expect("the selected quotient/remainder chain is spellable");
        let mut cursor = &surface;
        for level in (0..size).rev() {
            let SyntaxTerm::Call { name, arguments } = cursor else {
                panic!("the selected division node lost its spelling");
            };
            assert_eq!(
                name,
                if level % 2 == 0 {
                    "truncating_quotient"
                } else {
                    "truncating_remainder"
                }
            );
            assert_eq!(arguments.len(), 2);
            assert_eq!(arguments[1], SyntaxTerm::IntegerLiteral("4".into()));
            cursor = &arguments[0];
        }
        assert_eq!(*cursor, SyntaxTerm::Binding("n".into()));
        let work = SURFACE_SYNTHESIS_BUDGET.with(|slot| {
            let slot = slot.borrow();
            let budget = slot.as_ref().unwrap();
            assert_eq!(budget.depth, 0);
            assert_eq!(budget.exhausted_category, None);
            SURFACE_SYNTHESIS_WORK_LIMIT - budget.remaining_work
        });
        assert!(work >= size && work <= 3 * size + 8, "{size}: {work}");
        work
    });
    for pair in samples.windows(2) {
        assert!(pair[1] > pair[0] && pair[1] <= 2 * pair[0], "{samples:?}");
    }
}

#[test]
fn integer_division_synthesis_refuses_shared_dag_expansion_within_its_budget() {
    use crate::kernel::{IntegerTerm, SharedIntegerTerm};
    let variable = Variable(8_420_000);
    let names = (BTreeMap::<_, String>::from([(variable, "n".to_string())]))
        .into_iter()
        .map(|(var, name)| (var, SurfaceBinder::from(name)))
        .collect::<BTreeMap<_, _>>();
    let state = ExecutionState::new();
    for size in [16usize, 32, 64, 128] {
        let mut term: SharedIntegerTerm = IntegerTerm::Variable(variable).into();
        for _ in 0..size {
            term = IntegerTerm::TruncatingRemainder(term.clone(), term).into();
        }
        let _scope = SurfaceSynthesisScope::enter();
        assert!(
            synthesize_surface_integer(&term, ParameterBinding::default(), &state, &names)
                .is_none()
        );
        SURFACE_SYNTHESIS_BUDGET.with(|slot| {
            let slot = slot.borrow();
            let budget = slot.as_ref().unwrap();
            assert_eq!(budget.depth, 0);
            assert_eq!(budget.exhausted_category, Some("integer"));
            let work = SURFACE_SYNTHESIS_WORK_LIMIT - budget.remaining_work;
            assert!(
                work > 0 && work <= SURFACE_SYNTHESIS_WORK_LIMIT,
                "{size}: {work}"
            );
        });
    }
}

#[test]
fn allocation_result_names_use_one_index_as_recorded_history_grows() {
    let mut samples = Vec::new();
    let mut insertion_samples = Vec::new();
    for count in [4usize, 16, 64, 128] {
        let source = format!(
            "void f() {{ int32* p; {} }}",
            "p = malloc(4);".repeat(count)
        );
        let function = crate::languages::c::syntax::parse_function(&source).unwrap();
        let layout =
            crate::surface::lowering::SourceExecutionLayout::for_function(&function).unwrap();
        let mut retained_states = RecordedStates::new().with_source_layout(layout.clone());
        let mut last = Address::null();
        let mut last_region = 0;
        let mut insertion_work = 0;
        for n in 0..count {
            last = Address::new(
                AddressBase::Heap(990_000 + n as u64),
                AddressOffset::constant(0),
            );
            last_region = layout
                .source_path_region(&[SourcePathStep::Statement(n + 1)], ProgramPointKind::Exit)
                .unwrap();
            let (_, work) = crate::persistent::measure_persistent_work(|| {
                retained_states.insert(
                    ProgramPointRef {
                        region: CodeRegionRef::Region(last_region),
                        kind: ProgramPointKind::Exit,
                    },
                    ExecutionState::new().with_local(
                        crate::kernel::BindingName::Local(crate::kernel::LocalBindingId::new(
                            crate::kernel::LocalFunctionId::new(None, "f".into()),
                            false,
                            0,
                            Some("p".into()),
                        )),
                        ProgramValue::typed_pointer(last.clone(), ProgramType::Int32Pointer),
                    ),
                )
            });
            insertion_work += work;
        }
        insertion_samples.push((count, insertion_work));
        let ((answer, work), indexed) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                retained_states.allocation_result(&last)
            })
        });
        assert_eq!(answer, Some(CodeRegionRef::Region(last_region)));
        assert_eq!(work, 1);
        samples.push(indexed);
    }
    let (base_count, base_work) = insertion_samples[0];
    assert!(base_work > 0);
    assert!(
        insertion_samples
            .iter()
            .all(|(count, work)| { *work <= base_work * count / base_count * 4 }),
        "{insertion_samples:?}"
    );
    assert!(
        samples.iter().all(|work| *work <= samples[0] * 4 + 8),
        "{samples:?}"
    );
}

#[test]
fn boolean_synthesis_tracks_expression_size_not_unrelated_names() {
    use crate::kernel::{KernelTerm, KernelType, StoredConditionTerm};
    let mut costs = Vec::new();
    for size in [4usize, 16, 64, 256] {
        let mut names = BTreeMap::<Variable, SurfaceBinder>::new();
        for i in 0..size {
            names.insert(Variable(9100 + i as u64), format!("unused_{i}").into());
        }
        names.insert(Variable(9000), "flag".into());
        let flag = KernelTerm::variable(KernelType::Bool, Variable(9000));
        let call = KernelTerm::checked_call(KernelType::Bool, "choose".into(), vec![flag]);
        let fact = Proposition::condition_is(StoredConditionTerm::from_root(call).unwrap(), true);
        let (surface, work) = crate::instrumentation::measure_deterministic_work(|| {
            synthesize_surface_proposition_with_bound_variable_names(
                &fact,
                ParameterBinding::default(),
                &ExecutionState::new(),
                &names,
            )
        });
        assert!(surface.is_some());
        costs.push(work);
    }
    assert!(
        costs[0] > 0 && costs.iter().all(|cost| *cost <= costs[0] + 64),
        "{costs:?}"
    );
    for size in [4usize, 8, 16, 32] {
        let mut condition = KernelTerm::boolean_literal(false);
        for i in 0..size {
            condition = KernelTerm::boolean_if([
                KernelTerm::checked_call(KernelType::Bool, format!("p{i}"), vec![]),
                KernelTerm::boolean_literal(true),
                condition,
            ]);
        }
        let fact =
            Proposition::condition_is(StoredConditionTerm::from_root(condition).unwrap(), true);
        let (surface, work) = crate::instrumentation::measure_deterministic_work(|| {
            synthesize_surface_proposition(
                &fact,
                ParameterBinding::default(),
                &ExecutionState::new(),
            )
        });
        assert!(surface.is_some());
        assert!(work >= size && work <= 20 * size + 64, "{size}: {work}");
    }
}

#[test]
fn leading_domain_recognition_retains_shared_arithmetic() {
    use crate::kernel::{
        IntegerTerm, KernelTerm, KernelType, MachineBinaryOp, SharedMachineIntegerTerm, Variable,
    };
    let mut previous = None;
    for size in [8, 32, 96] {
        let _session = crate::kernel::VerificationSession::enter();
        let mut root = KernelTerm::variable(
            KernelType::Program(MachineIntegerType::Int32.program_type()),
            Variable(991704),
        );
        for _ in 0..size {
            root = KernelTerm::machine_binary_shared(
                MachineIntegerType::Int32,
                MachineBinaryOp::Add,
                [root.clone(), root.clone()],
            );
        }
        let operand =
            SharedMachineIntegerTerm::from_shared(MachineIntegerType::Int32, root).unwrap();
        for subtract in [false, true] {
            let left = IntegerTerm::Machine(operand.clone()).into();
            let right = IntegerTerm::constant(1.into()).into();
            let exact = if subtract {
                IntegerTerm::Subtract(left, right)
            } else {
                IntegerTerm::Add(left, right)
            };
            let upper = Proposition::condition_is(
                crate::kernel::IntegerComparisonOperator::LessEqual.written(
                    exact.clone().into(),
                    IntegerTerm::constant(i32::MAX.into()).into(),
                ),
                true,
            );
            let lower = Proposition::condition_is(
                crate::kernel::IntegerComparisonOperator::GreaterEqual
                    .written(exact.into(), IntegerTerm::constant(i32::MIN.into()).into()),
                true,
            );
            assert!(!is_leading_add_definedness_guard(&upper));
            let domain = Proposition::And(Box::new(upper), Box::new(lower));
            let (recognized, work) = crate::instrumentation::measure_deterministic_work(|| {
                is_leading_add_definedness_guard(&domain)
            });
            assert_eq!(recognized, !subtract);
            assert!(!operand.has_boxed_operand());
            if !subtract {
                if let Some((old_size, old_work)) = previous {
                    assert!(work <= old_work * size / old_size + 32);
                }
                previous = Some((size, work));
            }
        }
    }
}

#[test]
fn common_arithmetic_names_ignore_unrelated_locals_without_exports() {
    use crate::kernel::{KernelTermExport, KernelTermImport, VerificationSession};
    for size in [16, 64, 256] {
        let _session = VerificationSession::enter();
        let native = OldMachineTerm::logical_machine_binary(
            MachineIntegerType::Int32,
            MachineBinaryOp::Add,
            OldMachineTerm::Variable(Variable(993410)),
            OldMachineTerm::constant(1),
        );
        let root = KernelTermImport::default().machine(MachineIntegerType::Int32, &native);
        let mut state = ExecutionState::new().with_local("current", ProgramValue::Int32(native));
        for index in 0..size {
            state = state.with_local(
                format!("noise_{index}"),
                ProgramValue::Int32(OldMachineTerm::Variable(Variable(994000 + index))),
            );
        }
        let exports = KernelTermExport::machine_export_count();
        let (surface, work) = crate::instrumentation::measure_deterministic_work(|| {
            raise_kernel_term(&root, ParameterBinding::default(), &state, &BTreeMap::new())
        });
        assert_eq!(
            surface,
            Some(SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                "current".into()
            )))
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(work <= 32, "{size} unrelated locals: {work} work");
    }
}

#[test]
fn nested_fold_surface_raising_scales_without_ambient_local_scan() {
    let mut baseline = BTreeMap::new();
    for unrelated in [0, 64, 256] {
        for size in [3, 9, 27] {
            let _session = crate::kernel::VerificationSession::enter();
            let n = OldMachineTerm::Variable(Variable(720000));
            let mut state = ExecutionState::new().with_local("n", ProgramValue::Int32(n.clone()));
            for i in 0..unrelated {
                state = state.with_local(
                    format!("unused_{i}"),
                    ProgramValue::Int32(OldMachineTerm::Variable(Variable(730000 + i))),
                );
            }
            let mut term = OldMachineTerm::Variable(Variable(720001));
            for _ in 0..size {
                term = OldMachineTerm::RangeFold {
                    start: Box::new(OldMachineTerm::constant(0)),
                    end: Box::new(n.clone()),
                    initial: Box::new(OldMachineTerm::constant(0)),
                    accumulator: Variable(720001),
                    item: Variable(720002),
                    body: Box::new(term),
                };
            }
            let (surface, work) = crate::instrumentation::measure_deterministic_work(|| {
                synthesize_surface_bitvector(
                    &term,
                    ParameterBinding::default(),
                    &state,
                    &BTreeMap::new(),
                )
            });
            assert!(surface.is_some(), "size={size}");
            if unrelated == 0 {
                baseline.insert(size, work);
            } else {
                assert_eq!(work, baseline[&size], "size={size}, unrelated={unrelated}");
            }
            assert!(work <= 100 * size + 100, "size={size}: {work}");
        }
    }
}

#[test]
fn common_match_surface_work_tracks_selected_body_without_exports() {
    use crate::kernel::{
        AlgebraicTermNode, AlgebraicValueType, BindingNames, KernelMatch, KernelMatchArm,
        KernelTerm, KernelTermExport, KernelTermImport, KernelType, MachineBinaryOp,
        PureFunctionArgument,
    };
    for size in [8, 32, 128] {
        let _session = crate::kernel::VerificationSession::enter();
        let scrutinee =
            KernelMatch::test_scrutinee(vec![AlgebraicValueType::Program(ProgramType::Int32)]);
        let AlgebraicTermNode::Variable(id) = scrutinee.node else {
            panic!()
        };
        let mut import = KernelTermImport::default();
        let scrutinee = import.argument(&PureFunctionArgument::Algebraic(scrutinee));
        let bound = KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(991950));
        let mut body = bound.clone();
        for _ in 0..size {
            body = KernelTerm::machine_binary_shared(
                MachineIntegerType::Int32,
                MachineBinaryOp::Add,
                [body, bound.clone()],
            );
        }
        let matched = KernelMatch::new(
            KernelType::Program(ProgramType::Int32),
            scrutinee,
            vec![(
                KernelMatchArm {
                    variant: "Arm".into(),
                    bindings: vec![bound],
                    binding_names: BindingNames::written(&["item".into()]),
                },
                body,
            )],
        )
        .unwrap();
        let names = (BTreeMap::<_, String>::from([(id, "payload".into())]))
            .into_iter()
            .map(|(var, name)| (var, SurfaceBinder::from(name)))
            .collect::<BTreeMap<_, _>>();
        let exports = KernelTermExport::machine_export_count();
        let (surface, work) = crate::instrumentation::measure_deterministic_work(|| {
            matches::raise_match(
                &matched,
                ParameterBinding::default(),
                &ExecutionState::new(),
                &names,
            )
        });
        assert!(surface.is_some());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(work <= 100 * size + 100, "size={size}, work={work}");
    }
}

#[test]
fn nested_fold_match_call_surface_work_ignores_unrelated_locals() {
    use crate::kernel::{
        AlgebraicValueType, BindingNames, KernelFold, KernelFoldIndex, KernelMatch, KernelMatchArm,
        KernelTerm, KernelTermExport, KernelTermImport, KernelType, PureFunctionArgument,
    };
    let mut baseline = BTreeMap::new();
    for unrelated in [0, 64, 256] {
        for depth in [3, 9, 27] {
            let _session = crate::kernel::VerificationSession::enter();
            let n = OldMachineTerm::Variable(Variable(992000));
            let mut state = ExecutionState::new().with_local("n", ProgramValue::Int32(n.clone()));
            for i in 0..unrelated {
                state = state.with_local(
                    format!("unused_{i}"),
                    ProgramValue::Int32(OldMachineTerm::Variable(Variable(993000 + i))),
                );
            }
            let mut import = KernelTermImport::default();
            let scrutinee = import.argument(&PureFunctionArgument::Algebraic(
                KernelMatch::test_scrutinee(vec![AlgebraicValueType::Program(ProgramType::Int32)]),
            ));
            let ty = KernelType::Program(ProgramType::Int32);
            let zero = import.machine(MachineIntegerType::Int32, &OldMachineTerm::constant(0));
            let end = import.machine(MachineIntegerType::Int32, &n);
            let declaration = KernelTerm::variable(ty.clone(), Variable(992003));
            let mut root = KernelTerm::variable(ty.clone(), Variable(992001));
            for _ in 0..depth {
                let matched = KernelMatch::new(
                    ty.clone(),
                    scrutinee.clone(),
                    vec![(
                        KernelMatchArm {
                            variant: "Arm".into(),
                            bindings: vec![declaration.clone()],
                            binding_names: BindingNames::written(&["field".into()]),
                        },
                        root,
                    )],
                )
                .unwrap()
                .into_term();
                let folded = KernelFold::new(
                    KernelFoldIndex::Int32,
                    Variable(992001),
                    Variable(992002),
                    [zero.clone(), end.clone(), zero.clone(), matched],
                )
                .unwrap()
                .into_term();
                root = KernelTerm::checked_call(ty.clone(), "wrapped".into(), vec![folded]);
            }
            let names = (BTreeMap::<_, String>::from([(Variable(991900), "payload".into())]))
                .into_iter()
                .map(|(var, name)| (var, SurfaceBinder::from(name)))
                .collect::<BTreeMap<_, _>>();
            let exports = KernelTermExport::machine_export_count();
            let (surface, work) = crate::instrumentation::measure_deterministic_work(|| {
                raise_kernel_term(&root, ParameterBinding::default(), &state, &names)
            });
            let surface = surface.expect("nested fold/match/call spelling");
            let text = crate::surface::diagnostics::describe_contract_expression(&surface);
            assert!(!text.contains('\0'));
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            if unrelated == 0 {
                baseline.insert(depth, work);
            } else {
                assert_eq!(
                    work, baseline[&depth],
                    "depth={depth}, unrelated={unrelated}"
                );
            }
            assert!(work <= 500 * depth + 500, "depth={depth}, work={work}");
        }
    }
}

#[test]
fn array_argument_state_lookup_ignores_unrelated_recorded_history() {
    let _session = crate::kernel::VerificationSession::enter();
    let pointer = ProgramValue::pointer(Address::symbolic(Variable(981_400)));
    let cell = Address::new(
        AddressBase::Concrete("selected-array-memory".into()),
        AddressOffset::constant(0),
    );
    let selected = ExecutionState::new()
        .with_local("p", pointer.clone())
        .with_memory(
            SymbolicMemory::new()
                .with_block("selected-array-memory", 4)
                .store(cell.clone(), int32(1)),
        );
    let selector = ProgramPointSelector::from(ProgramPointRef {
        region: CodeRegionRef::Region(0),
        kind: ProgramPointKind::Exit,
    });
    let arguments = [crate::kernel::PureFunctionArgument::ArrayRef {
        point: Some(crate::kernel::ProgramPoint::of_memory(selected.memory())),
        pointer,
        element_type: ProgramType::Int32,
    }];
    let mut samples = Vec::new();
    let mut baseline = None;
    for size in [8, 32, 128, 512] {
        let mut points = RecordedStates::new();
        points.insert(selector.clone(), selected.clone());
        for index in 1..=size {
            points.insert(
                ProgramPointRef {
                    region: CodeRegionRef::Region(index),
                    kind: ProgramPointKind::Exit,
                },
                selected.clone().with_memory(
                    SymbolicMemory::new()
                        .with_block("selected-array-memory", 4)
                        .store(cell.clone(), int32(index as u32 + 1)),
                ),
            );
        }
        let current = selected.clone().with_memory(
            SymbolicMemory::new()
                .with_block("selected-array-memory", 4)
                .store(cell.clone(), int32(u32::MAX)),
        );
        let _points = SynthesisRecordedPointsScope::enter(&points);
        synthesize_surface_call(
            "selected",
            &arguments,
            ParameterBinding::default(),
            &current,
            &BTreeMap::new(),
        )
        .unwrap();
        let ((call, work), map_work) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                synthesize_surface_call(
                    "selected",
                    &arguments,
                    ParameterBinding::default(),
                    &current,
                    &BTreeMap::new(),
                )
                .expect("the selected memory is recorded")
            })
        });
        let SyntaxTerm::Call { arguments, .. } = call else {
            panic!("call")
        };
        assert!(
            matches!(&arguments[0], SyntaxTerm::At { selector: actual, .. } if *actual == selector)
        );
        assert_eq!(*baseline.get_or_insert(work), work);
        samples.push(map_work);
    }
    assert!(
        samples[3] < samples[0] * 4 + 128,
        "state lookup scanned history: {samples:?}"
    );
}

#[test]
fn shared_constructor_spelling_visits_fields_without_exporting_the_tree() {
    use crate::kernel::{
        AlgebraicTermNode, AlgebraicValue, AlgebraicValueType, KernelMatch, KernelTermExport,
        KernelTermImport,
    };
    for size in [8, 32, 128] {
        let _session = crate::kernel::VerificationSession::enter();
        let mut native =
            KernelMatch::test_scrutinee(vec![
                AlgebraicValueType::Program(ProgramType::Int32);
                size
            ]);
        native.node = AlgebraicTermNode::Constructor {
            variant: "Arm".into(),
            fields: (0..size)
                .map(|i| AlgebraicValue::Program(int32(i as u32)))
                .collect(),
        };
        let root = KernelTermImport::default().algebraic(&native);
        let exports = KernelTermExport::algebraic_export_count();
        let (surface, work) = crate::instrumentation::measure_deterministic_work(|| {
            raise_kernel_term(
                &root,
                ParameterBinding::default(),
                &ExecutionState::new(),
                &BTreeMap::new(),
            )
        });
        let Some(SyntaxTerm::AlgebraicConstructor { arguments, .. }) = surface else {
            panic!("constructor spelling")
        };
        assert_eq!(arguments.len(), size);
        assert_eq!(KernelTermExport::algebraic_export_count(), exports);
        assert!(work <= 32 * size + 32, "{size} fields: {work} work");
    }
}

#[test]
fn nested_shared_constructors_and_named_leaf_do_not_export() {
    use crate::kernel::{
        AlgebraicTermNode, AlgebraicValue, AlgebraicValueType, KernelMatch, KernelTermExport,
        KernelTermImport,
    };
    for size in [8, 32, 64] {
        let _session = crate::kernel::VerificationSession::enter();
        let mut native = KernelMatch::test_scrutinee(vec![AlgebraicValueType::Algebraic {
            name: "MatchScope".into(),
            arguments: vec![],
        }]);
        let AlgebraicTermNode::Variable(variable) = native.node else {
            panic!("named leaf")
        };
        let names = (BTreeMap::<_, String>::from([(variable, "payload".into())]))
            .into_iter()
            .map(|(var, name)| (var, SurfaceBinder::from(name)))
            .collect::<BTreeMap<_, _>>();
        for _ in 0..size {
            native = crate::kernel::AlgebraicTerm {
                algebraic_type: native.algebraic_type.clone(),
                node: AlgebraicTermNode::Constructor {
                    variant: "Arm".into(),
                    fields: vec![AlgebraicValue::Algebraic(native)],
                },
            };
        }
        let root = KernelTermImport::default().algebraic(&native);
        let exports = KernelTermExport::algebraic_export_count();
        let (surface, work) = crate::instrumentation::measure_deterministic_work(|| {
            raise_kernel_term(
                &root,
                ParameterBinding::default(),
                &ExecutionState::new(),
                &names,
            )
        });
        assert!(surface.is_some(), "{size} nested constructors");
        assert_eq!(KernelTermExport::algebraic_export_count(), exports);
        assert!(work <= 64 * size + 64, "{size} constructors: {work} work");
    }
}

#[test]
fn shared_overflow_spelling_does_not_export_growing_operands() {
    use crate::kernel::{KernelTerm, KernelTermExport, KernelTermImport, OverflowOperation};
    for size in [8, 32, 64] {
        let _session = crate::kernel::VerificationSession::enter();
        let variable = Variable(999987);
        let mut operand = OldMachineTerm::Variable(variable);
        for _ in 0..size {
            operand = OldMachineTerm::logical_machine_binary(
                MachineIntegerType::Int32,
                MachineBinaryOp::Add,
                operand,
                OldMachineTerm::constant(1),
            );
        }
        let format = MachineIntegerType::Int32;
        let mut import = KernelTermImport::default();
        let root = KernelTerm::boolean_overflow_raw(
            format,
            OverflowOperation::Add,
            [&operand, &OldMachineTerm::Variable(variable)]
                .map(|word| import.machine(format, word)),
        );
        let names = (BTreeMap::<_, String>::from([(variable, "x".into())]))
            .into_iter()
            .map(|(var, name)| (var, SurfaceBinder::from(name)))
            .collect::<BTreeMap<_, _>>();
        let exports = KernelTermExport::machine_export_count();
        let (surface, work) = crate::instrumentation::measure_deterministic_work(|| {
            raise_kernel_term(
                &root,
                ParameterBinding::default(),
                &ExecutionState::new(),
                &names,
            )
        });
        assert!(surface.is_some());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(work <= size * 64 + 128, "{size} operations: {work} work");
    }
}

#[test]
fn pointer_comparison_spelling_does_not_export_bounds_payloads() {
    use crate::kernel::{KernelTermExport, KernelTermImport, Pointer, SubobjectBounds};
    for size in [8, 32, 128] {
        let _session = crate::kernel::VerificationSession::enter();
        let pointer = Address::symbolic(Variable(999990));
        let mut width = OldMachineTerm::Variable(Variable(999991));
        for _ in 0..size {
            width = OldMachineTerm::logical_machine_binary(
                MachineIntegerType::Int32,
                MachineBinaryOp::Add,
                width,
                OldMachineTerm::constant(1),
            );
        }
        let value = Pointer::new(pointer.clone(), ProgramType::Int32Pointer)
            .with_bounds(Some(SubobjectBounds::new(pointer, width)));
        let parameters = [crate::languages::interface::ImportedParameter::new(
            InterfaceType::Int32Pointer,
            "p".into(),
            None,
        )];
        let arguments = [ProgramExpression::Value(ProgramValue::Pointer(
            value.clone(),
        ))];
        let root = KernelTermImport::default().condition(&OldConditionTerm::PointerEqual(
            Box::new(value.clone()),
            Box::new(value),
        ));
        let exports = KernelTermExport::machine_export_count();
        let (surface, work) = crate::instrumentation::measure_deterministic_work(|| {
            raise_kernel_term(
                &root,
                ParameterBinding::new(&parameters, &arguments),
                &ExecutionState::new(),
                &BTreeMap::new(),
            )
        });
        assert!(surface.is_some());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(
            work <= 128,
            "{size} unspelled bounds operations: {work} work"
        );
    }
}

#[test]
fn narrow_literal_comparison_spelling_ignores_unrelated_locals() {
    use crate::kernel::{CompareRelation as R, MachineIntegerType as T};
    for format in [T::Int8, T::UInt8, T::Int16, T::UInt16] {
        let mut first_work = None;
        for size in [0, 16, 64, 256] {
            let _session = crate::kernel::VerificationSession::enter();
            let mut state = ExecutionState::new();
            for index in 0..size {
                state = state.with_local(format!("unused_{index}"), int32(index));
            }
            let word = |n: i64| {
                crate::kernel::machine_integer::range::constant_word(format, &n.into()).unwrap()
            };
            let proposition = Proposition::condition_is(
                raw_machine_comparison(format, R::LessEqual, &word(9), &word(100)),
                true,
            );
            let (raised, work) = crate::instrumentation::measure_deterministic_work(|| {
                synthesize_surface_proposition(&proposition, ParameterBinding::default(), &state)
                    .unwrap()
            });
            let baseline = *first_work.get_or_insert(work);
            assert_eq!(work, baseline, "{format:?}, {size} unrelated locals");
            assert_eq!(
                relower_written_proposition(&raised, &state).unwrap(),
                proposition
            );
        }
    }
}

#[test]
fn narrow_comparison_spelling_scales_with_the_selected_proposition() {
    use crate::kernel::{CompareRelation as R, MachineIntegerType as T};
    for size in [8, 32, 128, 512] {
        let _session = crate::kernel::VerificationSession::enter();
        let state = ExecutionState::new();
        let word = |n: i64| {
            crate::kernel::machine_integer::range::constant_word(T::UInt8, &n.into()).unwrap()
        };
        let atom = Proposition::condition_is(
            raw_machine_comparison(T::UInt8, R::GreaterEqual, &word(9), &word(5)),
            true,
        );
        // Grow explicit input without hitting the independent spelling-depth
        // limit: a balanced tree has logarithmic nesting.
        let mut layer = vec![atom; size];
        while layer.len() > 1 {
            layer = layer
                .as_chunks::<2>()
                .0
                .iter()
                .map(|pair| Proposition::And(Box::new(pair[0].clone()), Box::new(pair[1].clone())))
                .collect();
        }
        let proposition = layer.pop().unwrap();
        let (raised, work) = crate::instrumentation::measure_deterministic_work(|| {
            synthesize_surface_proposition(&proposition, ParameterBinding::default(), &state)
                .unwrap()
        });
        assert!(
            work >= size && work <= 64 * size,
            "{size} comparisons: {work} work"
        );
        assert_eq!(
            relower_written_proposition(&raised, &state).unwrap(),
            proposition
        );
    }
}

#[test]
fn pthread_handle_names_ignore_unrelated_live_and_recorded_handles() {
    use crate::kernel::{KernelTermImport, ThreadHandleId};
    let mut samples = Vec::new();
    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let mut state = ExecutionState::new();
        let mut points = RecordedStates::new();
        for id in 0..size {
            state = state.with_local(
                format!("other_{id}"),
                ProgramValue::UInt64(OldMachineTerm::ThreadHandle(ThreadHandleId(id))),
            );
            points.insert(
                ProgramPointSelector::Mark(format!("other_{id}")),
                state.clone(),
            );
        }
        let native = OldMachineTerm::ThreadHandle(ThreadHandleId(999002));
        let root = KernelTermImport::default().machine(MachineIntegerType::UInt64, &native);
        state = state.with_local("h", ProgramValue::UInt64(native));
        points.insert(ProgramPointSelector::Mark("created".into()), state.clone());
        let now = state.clone().with_local(
            "h",
            ProgramValue::UInt64(OldMachineTerm::uint64_constant(0)),
        );
        let _points = SynthesisRecordedPointsScope::enter(&points);
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for (selected, expected) in [(&state, "h"), (&now, "at(created, h)")] {
                let surface = raise_kernel_term(
                    &root,
                    ParameterBinding::default(),
                    selected,
                    &BTreeMap::new(),
                )
                .unwrap();
                assert_eq!(
                    diagnostics::describe_contract_expression(&surface),
                    expected
                );
            }
        });
        samples.push(work);
    }
    assert!(samples[0] > 0);
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 32),
        "{samples:?}"
    );
}
