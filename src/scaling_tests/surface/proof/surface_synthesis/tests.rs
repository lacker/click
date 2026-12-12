// Scaling tests of `src/surface/proof/surface_synthesis/tests.rs`: deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;
use crate::surface::tests::raw_machine_comparison;

#[test]
fn folded_constructor_raising_uses_one_live_field_lookup() {
    use crate::kernel::{
        AlgebraicTermNode, AlgebraicValue, AlgebraicValueType, InstanceId, KernelMatch,
        KernelTermImport, ResourceContext, ResourceFact, ResourceFieldSchema, ResourceFieldType,
        ResourceFieldValues, ResourceInstance, StoredResourceField,
    };

    let _session = crate::kernel::VerificationSession::enter();
    let constructor = |payload| {
        let mut term =
            KernelMatch::test_scrutinee(vec![AlgebraicValueType::Program(ProgramType::Int32)]);
        term.node = AlgebraicTermNode::Constructor {
            variant: "Arm".into(),
            fields: vec![AlgebraicValue::Program(
                crate::kernel::test_terms::int32_variable_value(payload),
            )],
        };
        KernelTermImport::for_exact_field_inputs().algebraic(&term)
    };
    let target = constructor(700_001);
    let crate::kernel::KernelType::Algebraic(ty) = target.ty() else {
        unreachable!("constructor type");
    };
    let identity = InstanceId::from_variable(Variable(700_000));
    let cell = |identity, root, generation| {
        ResourceInstance::new_with_resource_arguments(
            identity,
            "cell".into(),
            vec![].into(),
            ResourceFieldSchema::new(vec![
                ("model".into(), ResourceFieldType::Algebraic(ty.clone())),
                (
                    "generation".into(),
                    ResourceFieldType::Program(ProgramType::Int32),
                ),
            ])
            .unwrap(),
            ResourceFieldValues::from_stored([
                StoredResourceField::Algebraic(root),
                StoredResourceField::from_minted(AlgebraicValue::Program(crate::kernel::int32(
                    generation,
                ))),
            ]),
            vec![],
        )
        .unwrap()
    };
    let resources = |instance| {
        ResourceContext::new().unchecked_with_fact(ResourceFact::own(Resource::Instance(instance)))
    };
    let work = [4u64, 16, 64, 256].map(|count| {
        let mut points = RecordedStates::new();
        points.bind_scope_name("c", identity, "cell");
        let target_cell = cell(identity, target.clone(), 0);
        let mut state = ExecutionState::new().with_resource_context(resources(target_cell.clone()));
        state.record_held_algebraic_field(&target_cell, 0, "model");
        for index in 0..count {
            let other = InstanceId::from_variable(Variable(710_000 + index));
            points.bind_scope_name(&format!("other_{index}"), other, "cell");
            state.record_held_algebraic_field(
                &cell(other, constructor(720_000 + index), 0),
                0,
                "model",
            );
        }
        let _points = SynthesisRecordedPointsScope::enter(&points);
        let (raised, work) = crate::instrumentation::measure_deterministic_work(|| {
            raise_held_algebraic_field(&target, &state)
        });
        assert!(matches!(raised, Some(SyntaxTerm::ResourceField(field)) if field.owner == "c"));
        let updated =
            state
                .clone()
                .with_resource_context(resources(cell(identity, target.clone(), 1)));
        let (raised, updated_work) = crate::instrumentation::measure_deterministic_work(|| {
            raise_held_algebraic_field(&target, &updated)
        });
        assert!(matches!(raised, Some(SyntaxTerm::ResourceField(field)) if field.owner == "c"));
        let replaced =
            state.with_resource_context(resources(cell(identity, constructor(700_002), 0)));
        assert!(raise_held_algebraic_field(&target, &replaced).is_none());
        (work, updated_work)
    });
    assert!(work.iter().all(|units| *units == work[0]), "{work:?}");
}

#[test]
fn read_origin_raising_ignores_other_points_with_equal_memory() {
    let _session = crate::kernel::VerificationSession::enter();
    let source = ExecutionState::new().begin_function_entry_memory();
    let point = source.program_point();
    let slot = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(0));
    let indexed = point
        .ordinary_typed_version(&slot, ProgramType::Int32)
        .expect("the read selects its function-entry point");
    let mark = ProgramPointSelector::test_entry("original_read".into());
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
            points.insert(
                ProgramPointSelector::test_entry(format!("other_{index}")),
                other,
            );
        }
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            assert_eq!(points.point_naming_read(&point).unwrap().0, &mark);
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
            .store(slot, crate::kernel::test_terms::int32_literal_value(7)),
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
                crate::kernel::bool_value(OldMachineTerm::var(Variable(2000 + index as u64))),
            );
        }
        let value = crate::kernel::bool_value(OldMachineTerm::var(Variable(9000)));
        let ProgramValue::Bool(term) = &value else {
            unreachable!()
        };
        state = state.with_local("z_bool", value.clone());
        let (surface, work) = crate::instrumentation::measure_deterministic_work(|| {
            raise_old_word(
                None,
                term.old_form(),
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
fn pointer_spelling_probes_its_derivation_without_trying_other_locals() {
    std::thread::Builder::new()
        .stack_size(1792 * 1024)
        .spawn(|| {
            for size in [1usize, 8, 32, 128] {
                let pointer = Address::new(
                    crate::kernel::AddressBase::ExternalArgument,
                    AddressOffset::constant(0),
                );
                // Locals into the same block whose offsets the pointer does
                // not contain: none is its derivation, and raising one's
                // displacement would recurse through the pointer itself.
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
                assert!(work <= 64, "{size}: {work}");
                state = state.with_local(
                    "z_pointer",
                    ProgramValue::typed_pointer(pointer.clone(), ProgramType::Int32Pointer),
                );
                let (found, work) =
                    crate::instrumentation::measure_deterministic_work(|| synthesize(&state));
                assert_eq!(found, Some(ProgramExpression::Variable("z_pointer".into())));
                assert!(work <= 64, "{size}: {work}");
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn pointer_spelling_names_the_local_it_was_derived_from() {
    let mut samples = Vec::new();
    for size in [1usize, 8, 32, 128] {
        let block = Address::symbolic(Variable(985_000));
        let index = OldMachineTerm::var(Variable(985_001));
        // `z = a + i`, then the pointer `z + 1`.
        let derived = block.with_offset(AddressOffset::scaled_int32_node(index.clone(), 4));
        let pointer = derived.with_offset(AddressOffset::add(
            derived.offset.clone(),
            AddressOffset::constant(4),
        ));
        let mut state = ExecutionState::new()
            .with_local("i", crate::kernel::int32(index))
            .with_local(
                "a",
                ProgramValue::typed_pointer(block.clone(), ProgramType::Int32Pointer),
            )
            .with_local(
                "z",
                ProgramValue::typed_pointer(derived.clone(), ProgramType::Int32Pointer),
            );
        // Other locals into the block, all before `z` in name order.
        for other in 0..size {
            state = state.with_local(
                format!("a_{other:04}"),
                ProgramValue::typed_pointer(
                    block.offset_by_bytes(4 * (other as u32 + 1)),
                    ProgramType::Int32Pointer,
                ),
            );
        }
        let (expression, work) = crate::instrumentation::measure_deterministic_work(|| {
            synthesize_surface_pointer(
                &pointer,
                ParameterBinding::default(),
                &state,
                &BTreeMap::new(),
            )
        });
        assert_eq!(
            expression,
            Some(ProgramExpression::Add(
                Box::new(ProgramExpression::Variable("z".into())),
                Box::new(ProgramExpression::value(int32(1))),
            ))
        );
        samples.push(work);
    }
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 8),
        "{samples:?}"
    );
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
                Box::new(ProgramExpression::value(int32(2))),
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
        let call = KernelTerm::fixture_call(KernelType::Bool, "choose".into(), vec![flag]);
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
                KernelTerm::fixture_call(KernelType::Bool, format!("p{i}"), vec![]),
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
fn common_arithmetic_names_ignore_unrelated_locals_without_exports() {
    use crate::kernel::{KernelTermExport, KernelTermImport, VerificationSession};
    for size in [16, 64, 256] {
        let _session = VerificationSession::enter();
        let native = OldMachineTerm::logical_machine_binary(
            MachineIntegerType::Int32,
            MachineBinaryOp::Add,
            OldMachineTerm::var(Variable(993410)),
            OldMachineTerm::constant(1),
        );
        let root = KernelTermImport::default().machine(MachineIntegerType::Int32, &native);
        let mut state = ExecutionState::new().with_local("current", crate::kernel::int32(native));
        for index in 0..size {
            state = state.with_local(
                format!("noise_{index}"),
                crate::kernel::test_terms::int32_variable_value(994000 + index),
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
            let n = OldMachineTerm::var(Variable(720000));
            let mut state = ExecutionState::new().with_local("n", crate::kernel::int32(n.clone()));
            for i in 0..unrelated {
                state = state.with_local(
                    format!("unused_{i}"),
                    crate::kernel::test_terms::int32_variable_value(730000 + i),
                );
            }
            let mut term = OldMachineTerm::var(Variable(720001));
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
                raise_old_word(
                    None,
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
        let scrutinee = import.argument(&PureFunctionArgument::algebraic(scrutinee));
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
            let n = OldMachineTerm::var(Variable(992000));
            let mut state = ExecutionState::new().with_local("n", crate::kernel::int32(n.clone()));
            for i in 0..unrelated {
                state = state.with_local(
                    format!("unused_{i}"),
                    crate::kernel::test_terms::int32_variable_value(993000 + i),
                );
            }
            let mut import = KernelTermImport::default();
            let scrutinee = import.argument(&PureFunctionArgument::algebraic(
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
                root = KernelTerm::fixture_call(ty.clone(), "wrapped".into(), vec![folded]);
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
        let mut operand = OldMachineTerm::var(variable);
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
            [&operand, &OldMachineTerm::var(variable)].map(|word| import.machine(format, word)),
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
    use crate::kernel::{KernelTermExport, Pointer, SubobjectBounds};
    for size in [8, 32, 128] {
        let _session = crate::kernel::VerificationSession::enter();
        let pointer = Address::symbolic(Variable(999990));
        let mut width = OldMachineTerm::var(Variable(999991));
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
        let arguments = [ProgramExpression::value(ProgramValue::Pointer(
            value.clone(),
        ))];
        let root = StoredConditionTerm::written_pointer_equal(&value, &value).kernel_operand();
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
    use crate::kernel::{KernelTerm, ThreadHandleId};
    let mut samples = Vec::new();
    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let mut state = ExecutionState::new();
        let mut points = RecordedStates::new();
        for id in 0..size {
            state = state.with_local(
                format!("other_{id}"),
                ProgramValue::UInt64(crate::kernel::RetainedUInt64::from_test_word(
                    crate::kernel::KernelTerm::thread_handle(ThreadHandleId(id))
                        .retained_machine_leaf()
                        .unwrap(),
                )),
            );
            points.insert(
                ProgramPointSelector::test_entry(format!("other_{id}")),
                state.clone(),
            );
        }
        let root = KernelTerm::thread_handle(ThreadHandleId(999002));
        state = state.with_retained_local("h", root.clone().into());
        points.insert(
            ProgramPointSelector::test_entry("created".into()),
            state.clone(),
        );
        let now = state
            .clone()
            .with_local("h", ProgramValue::uint64_literal(0));
        let _points = SynthesisRecordedPointsScope::enter(&points);
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for (selected, expected) in [(&state, "h"), (&now, "at(created.entry, h)")] {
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

#[test]
fn static_struct_field_spelling_ignores_unrelated_static_fields() {
    let _session = crate::kernel::VerificationSession::enter();
    let field_pointer = |object: usize| {
        SymbolicMemory::global_pointer(crate::kernel::BindingName::from(format!("s{object}")))
            .offset_by_bytes(8)
    };
    let selected = field_pointer(0);
    let work = [4, 64, 1024].map(|count| {
        let mut owners = SynthesisStructOwners::default();
        for object in 0..count {
            owners.storage_fields.insert(
                field_pointer(object),
                StorageField {
                    object: crate::kernel::BindingName::from(format!("s{object}")),
                    field: "value".into(),
                    offset: crate::kernel::LayoutOffset::Bytes(8),
                    ty: ProgramType::UInt64,
                },
            );
        }
        let _scope = LocalStructLayoutScope(
            SYNTHESIS_STRUCT_OWNERS.with(|slot| slot.replace(Some(std::sync::Arc::new(owners)))),
        );
        let state = ExecutionState::new();
        let (place, work) = crate::instrumentation::measure_deterministic_work(|| {
            synthesize_cell_place(
                &selected,
                ProgramType::UInt64,
                ParameterBinding::new(&[], &[]),
                &state,
                &BTreeMap::new(),
            )
        });
        let (place, ty) = place.expect("the field names the read");
        assert_eq!(ty, ProgramType::UInt64);
        assert!(
            matches!(&place, SyntaxTerm::Field { field, .. } if field == "value"),
            "{place:?}"
        );
        work
    });
    assert!(work.iter().all(|units| *units == work[0]), "{work:?}");
}

/// The work of the `have` whose `rewrite` carries a read through a cited pointer
/// equality, in a function with `unrelated` further pointer and integer
/// parameters. Presenting the rewritten goal spells the read's field
/// through its parameter and names the stored word: both select their
/// parameter from the naming index, so unrelated parameters add nothing.
fn rewrite_work_with_unrelated_parameters(unrelated: usize) -> usize {
    use crate::instrumentation::{VerificationEvent, collect};

    let c_parameters = (0..unrelated)
        .map(|index| format!(", struct node *o{index}, unsigned long k{index}"))
        .collect::<String>();
    let click_parameters = (0..unrelated)
        .map(|index| format!(", struct node *o{index}, uint64 k{index}"))
        .collect::<String>();
    let c_source = format!(
        "struct node {{ unsigned long pc; }};\n\
         void put(struct node *parent, struct node *id, unsigned long v{c_parameters}) {{\n\
         \x20   id->pc = v;\n}}\n"
    );
    let click_source = format!(
        r#"verifying "probe.c";
void put(struct node *parent, struct node *id, uint64 v{click_parameters}) {{
    owns id->pc;
    requires parent == id;
    ensures 1 == 1;
}} by {{
    step();
    have parent->pc == v by {{ rewrite(parent, id); close(); }}
    step_until(function.exit);
    close();
}}
"#
    );
    let (verified, events) =
        collect(|| crate::surface::verify_c_sources(&click_source, &[("probe.c", &c_source)]));
    verified.unwrap_or_else(|error| panic!("size {unrelated}: {}", error.message()));
    events
        .iter()
        .filter_map(|event| match event {
            VerificationEvent::TacticFinished { tactic, work, .. }
                if tactic.tactic_name == "have" =>
            {
                Some(*work)
            }
            _ => None,
        })
        .max()
        .expect("the `have` ran")
}

#[test]
fn rewritten_field_read_names_its_parameter_without_scanning_parameters() {
    let sizes = [2, 8, 32, 128];
    let work = sizes.map(rewrite_work_with_unrelated_parameters);
    // Index lookups grow with the logarithm of the parameter count; a scan
    // grew by about five units per unrelated pair.
    assert!(
        work.iter().all(|&units| units <= work[0] + 48),
        "rewrite work at {sizes:?} unrelated parameter pairs: {work:?}"
    );
}

/// An unminted instance a region consumed or changed, in that region's
/// footprint, is spelled `at(R.entry, b)`: one state lookup at the entry and
/// one lookup of the scope recorded there. The work is the same however many
/// other points are recorded and however many other instances the scope names.
#[test]
fn a_footprint_instance_is_spelled_at_its_region_entry_in_one_lookup() {
    use crate::kernel::{
        AlgebraicValue, InstanceId, Resource, ResourceContext, ResourceFact, ResourceFieldSchema,
        ResourceFieldType, ResourceInstance,
    };
    let _session = crate::kernel::VerificationSession::enter();
    let schema = ResourceFieldSchema::new(vec![(
        "v".into(),
        ResourceFieldType::Program(ProgramType::Int32),
    )])
    .unwrap();
    let identity = InstanceId::from_variable(Variable(932_001));
    let cell = |value: u64| {
        ResourceInstance::new(
            identity,
            "cell".into(),
            vec![].into(),
            schema.clone(),
            vec![AlgebraicValue::Program(
                crate::kernel::test_terms::int32_variable_value(value),
            )]
            .into(),
        )
        .unwrap()
    };
    let holding = |instance: ResourceInstance| {
        ExecutionState::new().with_resource_context(
            ResourceContext::new()
                .unchecked_with_fact(ResourceFact::own(Resource::Instance(instance))),
        )
    };
    let before = Resource::Instance(cell(932_002));
    let entry = ProgramPointSelector::test_entry("before".into());
    // The binder now names the value the region left.
    let state = holding(cell(932_003));
    let work = [4u64, 64, 1024].map(|count| {
        let mut points = RecordedStates::new();
        for index in 0..count {
            points.bind_scope_name(
                &format!("other_{index}"),
                InstanceId::from_variable(Variable(932_100 + index)),
                "cell",
            );
            points.insert(
                ProgramPointSelector::test_entry(format!("other_{index}")),
                ExecutionState::new(),
            );
        }
        points.bind_scope_name("r", identity, "cell");
        let Resource::Instance(held) = &before else {
            unreachable!()
        };
        points.insert(entry.clone(), holding(held.clone()));
        let _points = SynthesisRecordedPointsScope::enter(&points);
        let _entry = SynthesisFootprintEntryScope::enter(Some(entry.clone()));
        let (subject, work) = crate::instrumentation::measure_deterministic_work(|| {
            synthesize_surface_resource_subject(
                &before,
                ParameterBinding::default(),
                &state,
                &BTreeMap::new(),
            )
        });
        assert!(
            matches!(
                &subject,
                Some(ResourceSubject::At { selector, resource })
                    if *selector == entry
                        && matches!(
                            resource.as_ref(),
                            ResourceSubject::Instance { name, at: None, .. } if name == "r"
                        )
            ),
            "{subject:?}"
        );
        work
    });
    assert!(work.windows(2).all(|pair| pair[0] == pair[1]), "{work:?}");
}

/// A resource instance a proof binds is spelled by its binder in one lookup
/// of the path's proof scope, by the instance's identity: the work is the
/// same however many other instances the scope names.
#[test]
fn a_scope_bound_instance_is_spelled_by_its_binder_in_one_lookup() {
    use crate::kernel::{
        AlgebraicValue, InstanceId, Resource, ResourceContext, ResourceFact, ResourceFieldSchema,
        ResourceFieldType, ResourceInstance,
    };
    let _session = crate::kernel::VerificationSession::enter();
    let schema = ResourceFieldSchema::new(vec![(
        "v".into(),
        ResourceFieldType::Program(ProgramType::Int32),
    )])
    .unwrap();
    let identity = InstanceId::from_variable(Variable(931_001));
    let instance = ResourceInstance::new(
        identity,
        "cell".into(),
        vec![].into(),
        schema,
        vec![AlgebraicValue::Program(
            crate::kernel::test_terms::int32_variable_value(931_002),
        )]
        .into(),
    )
    .unwrap();
    let resource = Resource::Instance(instance);
    let state = ExecutionState::new().with_resource_context(
        ResourceContext::new().unchecked_with_fact(ResourceFact::own(resource.clone())),
    );
    let work = [4u64, 64, 1024].map(|count| {
        let mut points = RecordedStates::new();
        for index in 0..count {
            points.bind_scope_name(
                &format!("other_{index}"),
                InstanceId::from_variable(Variable(931_100 + index)),
                "cell",
            );
        }
        points.bind_scope_name("r", identity, "cell");
        let _points = SynthesisRecordedPointsScope::enter(&points);
        let (subject, work) = crate::instrumentation::measure_deterministic_work(|| {
            synthesize_surface_resource_subject(
                &resource,
                ParameterBinding::default(),
                &state,
                &BTreeMap::new(),
            )
        });
        assert!(
            matches!(
                &subject,
                Some(ResourceSubject::Instance { name, at: None, .. }) if name == "r"
            ),
            "{subject:?}"
        );
        work
    });
    assert!(work.windows(2).all(|pair| pair[0] == pair[1]), "{work:?}");
}

/// A loop-head value that no local holds now is spelled where it was
/// introduced, `at(loop(0).head, i)`, by one index lookup. Struct-pointer
/// parameters whose fields hold other values are not searched, however many
/// there are; one whose field holds this very value does not spell it either,
/// since `o->f` lowers to a read of the cell, not to the value.
#[test]
fn a_loop_head_value_is_spelled_at_its_introduction_not_by_a_holding_field() {
    let _session = crate::kernel::VerificationSession::enter();
    let fields = 4usize;
    let layout = crate::languages::interface::RecordLayout::from_explicit_fields(
        (0..fields)
            .map(|field| {
                (
                    format!("f{field}"),
                    InterfaceType::Int32,
                    4 * field as u32,
                    4,
                )
            })
            .collect(),
        4 * fields as u32,
        4,
    )
    .unwrap();
    let head = ProgramPointRef {
        region: CodeRegionRef::Loop(0),
        kind: ProgramPointKind::Head,
    };
    let variable = Variable(1_205_000);
    let term = OldMachineTerm::var(variable);
    let word = MachineIntegerType::Int32.symbolic_value(variable);
    let mut points = RecordedStates::new();
    points.insert(
        head.clone(),
        ExecutionState::new().with_local("i", word.clone()),
    );
    let _points = SynthesisRecordedPointsScope::enter(&points);
    let mut samples = Vec::new();
    for owners in [1usize, 4, 16, 64] {
        for holds in [false, true] {
            let mut parameters = Vec::new();
            let mut arguments = Vec::new();
            let mut current = ExecutionState::new();
            let mut memory = SymbolicMemory::new();
            for owner in 0..owners {
                let name = format!("o{owner}");
                let block = Address::new(
                    AddressBase::Concrete(name.clone()),
                    AddressOffset::constant(0),
                );
                let pointer = ProgramValue::typed_pointer(block, ProgramType::UInt8Pointer);
                parameters.push(
                    crate::languages::interface::ImportedParameter::new(
                        InterfaceType::UInt8Pointer,
                        name.clone(),
                        None,
                    )
                    .with_pointee_struct_layout("span".into(), layout.clone()),
                );
                arguments.push(ProgramExpression::value(pointer.clone()));
                current = current.with_local(name.as_str(), pointer);
                memory = memory.with_block(name.as_str(), (4 * fields) as u32);
                for field in 0..fields {
                    let cell = Address::new(
                        AddressBase::Concrete(name.clone()),
                        AddressOffset::constant(4 * field as i64),
                    );
                    // The last field of the last owner holds the value itself
                    // when `holds`; every other field holds a value of its own.
                    let value = if holds && owner + 1 == owners && field + 1 == fields {
                        word.clone()
                    } else {
                        int32((1000 * owner + field) as u32)
                    };
                    memory = memory.store(cell, value);
                }
            }
            let current = current.with_memory(memory);
            let binding = ParameterBinding::new(&parameters, &arguments);
            let (spelled, work) = crate::instrumentation::measure_deterministic_work(|| {
                raise_old_word(None, &term, binding, &current, &BTreeMap::new())
            });
            match spelled {
                Some(SyntaxTerm::At { selector, .. }) => {
                    assert_eq!(selector, ProgramPointSelector::from(head.clone()));
                }
                other => panic!("{owners} owners, holds {holds}: spelled {other:?}"),
            }
            samples.push((owners, holds, work));
        }
    }
    let base = samples[0].2;
    assert!(
        samples.iter().all(|(_, _, work)| *work <= base + 4),
        "spelling a loop-head value searched the struct owners: {samples:?}"
    );
}

// A variable that no keyed holding names is refused without walking the
// aggregate locals' fields: raising it costs the same however many aggregate
// locals, holding other values, the state has.
#[test]
fn an_unheld_variable_is_refused_without_walking_aggregate_locals() {
    use crate::kernel::{AggregateField, AggregateLayout, MachineOperandView};
    let _session = crate::kernel::VerificationSession::enter();
    let variable = Variable(7_650_000);
    let root = KernelTerm::written_machine_operand_view(
        MachineIntegerType::Int32,
        MachineOperandView::Old(&OldMachineTerm::var(variable)),
    );
    let layout = AggregateLayout::new(
        16,
        4,
        (0..4)
            .map(|field| AggregateField::new(format!("f{field}"), 4 * field, ProgramType::Int32))
            .collect(),
    );
    let mut costs = Vec::new();
    for size in [4u64, 64, 512] {
        let mut memory = SymbolicMemory::new();
        let mut state = ExecutionState::new();
        for owner in 0..size {
            let block = format!("local:aggregate-owner-{owner}");
            memory = memory.with_block(block.as_str(), 16);
            for field in 0..4 {
                memory = memory.store(
                    Address::new(
                        AddressBase::Concrete(block.clone().into()),
                        AddressOffset::constant(4 * field),
                    ),
                    int32((1000 * owner) as u32 + field as u32),
                );
            }
            state = state.with_aggregate_local(
                format!("owner{owner}"),
                layout.clone(),
                Address::new(
                    AddressBase::Concrete(block.into()),
                    AddressOffset::constant(0),
                ),
            );
        }
        let state = state.with_memory(memory);
        let _scope = SurfaceSynthesisScope::enter();
        let (raised, work) = crate::instrumentation::measure_deterministic_work(|| {
            raise_kernel_term(&root, ParameterBinding::default(), &state, &BTreeMap::new())
        });
        assert_eq!(raised, None);
        costs.push((size, work));
    }
    assert!(
        costs.iter().all(|(_, work)| *work == costs[0].1),
        "refusing an unheld variable must not walk the aggregate locals: {costs:?}"
    );
}

// A variable held in a local aggregate's field is named at the recorded
// point that stored it, by the cell that point recorded: the work does not
// grow, beyond map depth, however many other aggregate locals, holding other
// values, the point's state has.
#[test]
fn a_recorded_aggregate_field_is_named_without_walking_aggregate_locals() {
    use crate::kernel::{AggregateField, AggregateLayout, MachineOperandView};
    let _session = crate::kernel::VerificationSession::enter();
    let variable = Variable(7_650_001);
    let root = KernelTerm::written_machine_operand_view(
        MachineIntegerType::Int32,
        MachineOperandView::Old(&OldMachineTerm::var(variable)),
    );
    let layout = AggregateLayout::new(
        16,
        4,
        (0..4)
            .map(|field| AggregateField::new(format!("f{field}"), 4 * field, ProgramType::Int32))
            .collect(),
    );
    let point = |index| {
        ProgramPointSelector::from(ProgramPointRef {
            region: CodeRegionRef::Region(index),
            kind: ProgramPointKind::Exit,
        })
    };
    let cell = |owner: u64, field: i64| {
        Address::new(
            AddressBase::Concrete(format!("local:aggregate-owner-{owner}").into()),
            AddressOffset::constant(4 * field),
        )
    };
    let mut costs = Vec::new();
    for size in [4u64, 64, 512] {
        let mut memory = SymbolicMemory::new();
        let mut state = ExecutionState::new();
        for owner in 0..size {
            memory = memory.with_block(format!("local:aggregate-owner-{owner}").as_str(), 16);
            for field in 0..4 {
                memory = memory.store(
                    cell(owner, field),
                    int32((1000 * owner) as u32 + field as u32),
                );
            }
            state =
                state.with_aggregate_local(format!("owner{owner}"), layout.clone(), cell(owner, 0));
        }
        let held = memory
            .clone()
            .store(cell(size / 2, 2), int32(OldMachineTerm::var(variable)));
        let mut recorded = RecordedStates::new();
        recorded.insert(point(0), state.clone().with_memory(memory));
        recorded.insert(point(1), state.clone().with_memory(held));
        let _points = SynthesisRecordedPointsScope::enter(&recorded);
        let current = ExecutionState::new();
        let _scope = SurfaceSynthesisScope::enter();
        let (raised, work) = crate::instrumentation::measure_deterministic_work(|| {
            raise_kernel_term(
                &root,
                ParameterBinding::default(),
                &current,
                &BTreeMap::new(),
            )
        });
        assert_eq!(
            raised.map(|raised| diagnostics::describe_contract_expression(&raised)),
            Some(format!("at(region(1).exit, owner{}->f2)", size / 2))
        );
        costs.push((size, work));
    }
    // One ordered-map placement of the cell: at most map depth.
    let (first_size, first_work) = costs[0];
    assert!(
        costs
            .iter()
            .all(|(size, work)| *work <= first_work + (size / first_size).ilog2() as usize),
        "naming a recorded aggregate field walked the aggregate locals: {costs:?}"
    );
}

// Reads all share one held fingerprint, so a recorded point whose cells hold
// many reads keys each by its own read identity: naming one read held in a
// local aggregate's field reads that read's entry, at the same work however
// many other reads the point's cells hold.
#[test]
fn a_recorded_read_is_named_without_walking_colliding_reads() {
    use crate::kernel::{AggregateField, AggregateLayout, LoadKind};
    let _session = crate::kernel::VerificationSession::enter();
    let layout = AggregateLayout::new(
        4,
        4,
        vec![AggregateField::new("value", 0, ProgramType::Int32)],
    );
    let point = |index| {
        ProgramPointSelector::from(ProgramPointRef {
            region: CodeRegionRef::Region(index),
            kind: ProgramPointKind::Exit,
        })
    };
    let local = |owner: u64| {
        Address::new(
            AddressBase::Concrete(format!("local:read-owner-{owner}").into()),
            AddressOffset::constant(0),
        )
    };
    let source = |owner: u64| {
        Address::new(
            AddressBase::Concrete("read-source".into()),
            AddressOffset::constant(4 * owner as i64),
        )
    };
    let mut costs = Vec::new();
    for size in [4u64, 64, 512] {
        let mut memory = SymbolicMemory::new().with_block("read-source", 4 * size as u32);
        let mut state = ExecutionState::new();
        for owner in 0..size {
            memory = memory.with_block(format!("local:read-owner-{owner}").as_str(), 4);
            state =
                state.with_aggregate_local(format!("owner{owner}"), layout.clone(), local(owner));
        }
        let entry = state.clone().with_memory(memory.clone());
        let at = entry.program_point();
        let reads = (0..size)
            .map(|owner| {
                OldMachineTerm::read_named(at.clone(), Box::new(source(owner)), LoadKind::Int32)
            })
            .collect::<Vec<_>>();
        let held = reads
            .iter()
            .enumerate()
            .fold(memory, |memory, (owner, read)| {
                memory.store(local(owner as u64), int32(read.clone()))
            });
        let mut recorded = RecordedStates::new();
        recorded.insert(point(0), entry);
        recorded.insert(point(1), state.with_memory(held));
        let _points = SynthesisRecordedPointsScope::enter(&recorded);
        let _scope = SurfaceSynthesisScope::enter();
        let target = &reads[(size / 2) as usize];
        let (spelled, work) = crate::instrumentation::measure_deterministic_work(|| {
            synthesize_recorded_cell_value_with(MachineOperandView::Old(target), |cell_state| {
                synthesize_local_aggregate_field(MachineOperandView::Old(target), cell_state)
            })
        });
        assert_eq!(
            spelled.map(|spelled| diagnostics::describe_contract_expression(&spelled)),
            Some(format!("at(region(1).exit, owner{}->value)", size / 2))
        );
        costs.push((size, work));
    }
    // One keyed entry and one ordered-map placement: at most map depth.
    let (first_size, first_work) = costs[0];
    assert!(
        costs
            .iter()
            .all(|(size, work)| *work <= first_work + 2 * (size / first_size).ilog2() as usize),
        "naming a recorded read walked the colliding reads: {costs:?}"
    );
}

// The same read, raised as a wide written word, keys its holding from the
// kernel term: naming it in a recorded local aggregate's field reads that
// read's entry, at the same work however many other reads the point holds.
#[test]
fn a_wide_written_read_is_named_without_walking_colliding_reads() {
    use crate::kernel::{AggregateField, AggregateLayout, KernelTerm, LoadKind};
    let _session = crate::kernel::VerificationSession::enter();
    let layout = AggregateLayout::new(
        4,
        4,
        vec![AggregateField::new("value", 0, ProgramType::Int32)],
    );
    let point = |index| {
        ProgramPointSelector::from(ProgramPointRef {
            region: CodeRegionRef::Region(index),
            kind: ProgramPointKind::Exit,
        })
    };
    let local = |owner: u64| {
        Address::new(
            AddressBase::Concrete(format!("local:wide-owner-{owner}").into()),
            AddressOffset::constant(0),
        )
    };
    let source = |owner: u64| {
        Address::new(
            AddressBase::Concrete("wide-source".into()),
            AddressOffset::constant(4 * owner as i64),
        )
    };
    let mut costs = Vec::new();
    for size in [4u64, 64, 512] {
        let mut memory = SymbolicMemory::new().with_block("wide-source", 4 * size as u32);
        let mut state = ExecutionState::new();
        for owner in 0..size {
            memory = memory.with_block(format!("local:wide-owner-{owner}").as_str(), 4);
            state =
                state.with_aggregate_local(format!("owner{owner}"), layout.clone(), local(owner));
        }
        let entry = state.clone().with_memory(memory.clone());
        let at = entry.program_point();
        let reads = (0..size)
            .map(|owner| {
                OldMachineTerm::read_named(at.clone(), Box::new(source(owner)), LoadKind::Int32)
            })
            .collect::<Vec<_>>();
        let held = reads
            .iter()
            .enumerate()
            .fold(memory, |memory, (owner, read)| {
                memory.store(local(owner as u64), int32(read.clone()))
            });
        let mut recorded = RecordedStates::new();
        recorded.insert(point(0), entry);
        recorded.insert(point(1), state.clone().with_memory(held));
        let _points = SynthesisRecordedPointsScope::enter(&recorded);
        let _scope = SurfaceSynthesisScope::enter();
        let root = KernelTerm::written_machine_operand_view(
            MachineIntegerType::Int32,
            MachineOperandView::Old(&reads[(size / 2) as usize]),
        );
        let (spelled, work) = crate::instrumentation::measure_deterministic_work(|| {
            raise_kernel_term(&root, ParameterBinding::default(), &state, &BTreeMap::new())
        });
        assert_eq!(
            spelled.map(|spelled| diagnostics::describe_contract_expression(&spelled)),
            Some(format!("at(region(1).exit, owner{}->value)", size / 2))
        );
        costs.push((size, work));
    }
    // One keyed entry and one ordered-map placement: at most map depth.
    let (first_size, first_work) = costs[0];
    assert!(
        costs
            .iter()
            .all(|(size, work)| *work <= first_work + 2 * (size / first_size).ilog2() as usize),
        "naming a wide written read walked the colliding reads: {costs:?}"
    );
}
