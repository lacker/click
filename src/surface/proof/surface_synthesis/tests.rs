use super::*;
use crate::kernel::StoredConditionTerm;
use crate::kernel::binary_node;
use crate::kernel::{CompareRelation, MachineIntegerType, OverflowOperation};
use crate::kernel::{MachineCastSpelling, OldMachineTerm};
use crate::surface::tests::raw_machine_comparison;

#[test]
fn point_keyed_byte_test_does_not_raise_as_a_boolean_cell() {
    let _session = crate::kernel::VerificationSession::enter();
    let cell = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(0));
    let state = ExecutionState::new()
        .with_local(
            "byte",
            ProgramValue::typed_pointer(cell.clone(), ProgramType::UInt8Pointer),
        )
        .begin_function_entry_memory();
    let kind = crate::kernel::LoadKind::UInt8;
    let point = state
        .program_point()
        .point_for_read(&cell, kind)
        .expect("the byte's entry read");
    assert!(point.read_version_id().is_some());
    let format = MachineIntegerType::UInt8;
    let read = crate::kernel::KernelMemoryRead::at(point, &cell).scalar_operand(format, kind);
    let zero = crate::kernel::KernelTerm::written_machine_literal(format, 0);
    let zero_test = StoredConditionTerm::written_machine_comparison(
        format,
        CompareRelation::Equal,
        [&read, &zero].map(MachineOperandView::Shared),
    );
    let _synthesis = SurfaceSynthesisScope::enter();
    assert!(
        synthesize_boolean_cell_read(
            zero_test.producer_view(),
            ParameterBinding::default(),
            &state,
            &BTreeMap::new(),
        )
        .is_none()
    );
}

#[test]
fn loadable_byte_displacement_raises_through_its_bound_pointer() {
    let _session = crate::kernel::VerificationSession::enter();
    let definition = Variable(1_083_335);
    let base = Address::symbolic(definition).with_offset(AddressOffset::constant(8));
    let bytes = OldMachineTerm::constant(8);
    let state = ExecutionState::new();
    let bindings = BTreeMap::from([
        (definition, SurfaceBinder::from("payload")),
        (Variable(1_083_336), SurfaceBinder::from("other")),
    ]);
    let synthesize = || {
        synthesize_zero_based_loadable_segment(
            &base,
            MachineOperandView::Old(&bytes),
            ParameterBinding::default(),
            &state,
            &BTreeMap::new(),
        )
    };
    assert!(synthesize().is_none());
    let Some(SyntaxProposition::Loadable { segment }) =
        with_proof_binder_names(bindings.into(), synthesize)
    else {
        panic!("a loadable span over the match payload");
    };
    let ProgramExpression::Cast { expression, .. } = segment.base else {
        panic!("the range's element pointer type");
    };
    assert_eq!(
        *expression,
        ProgramExpression::PointerOffsetBytes {
            pointer: Box::new(ProgramExpression::Variable("payload".into())),
            bytes: 8.into(),
        }
    );
    assert_eq!(segment.start, ProgramExpression::value(int32(0)));
    assert_eq!(segment.end, ProgramExpression::value(int32(2)));
}

#[test]
fn separation_names_loaded_pointer_fields_at_their_declared_type() {
    use crate::kernel::{MemoryRange, Pointer, Resource};
    for scalar in ["uint8", "uint16", "int32", "uint64"] {
        let _session = crate::kernel::VerificationSession::enter();
        let function = syntax::parse_function(&format!(
            "struct Cursor {{ const {scalar}* data; }}; void read(struct Cursor* cursor) {{}}"
        ))
        .unwrap();
        let parameters = [function.parameters()[0].clone()];
        let base = Address::symbolic(Variable(997101));
        let memory = SymbolicMemory::new();
        let other = Address::symbolic(Variable(997102));
        let arguments = [ProgramExpression::value(ProgramValue::pointer(
            base.clone(),
        ))];
        let state = ExecutionState::new()
            .with_memory(memory)
            .with_local("cursor", ProgramValue::pointer(base.clone()))
            .with_local(
                "other",
                ProgramValue::typed_pointer(other.clone(), ProgramType::UInt8Pointer),
            );
        let loaded = Address::canonical_loaded_value(&state.program_point(), &base);
        let range = |pointer| {
            Resource::Memory(MemoryRange::from_pointer_value(
                &Pointer::new(pointer, ProgramType::UInt8Pointer),
                OldMachineTerm::constant(0),
                OldMachineTerm::constant(4),
                1,
            ))
        };
        let expected = Proposition::ResourceSeparate {
            left: Box::new(range(loaded)),
            right: Box::new(range(other)),
        };
        let raised = synthesize_surface_proposition(
            &expected,
            ParameterBinding::new(&parameters, &arguments),
            &state,
        )
        .expect("a loaded pointer field has its declared source spelling");
        let lowered = relower_written_proposition(&raised, &state).unwrap();
        assert_eq!(
            crate::kernel::proof::proposition_identity_key(&lowered),
            crate::kernel::proof::proposition_identity_key(&expected),
            "{scalar}: {raised:?}"
        );
    }
}

#[test]
fn parameter_naming_uses_the_selected_algebraic_variable() {
    use crate::kernel::{
        AlgebraicTermNode, ExecutionValue, KernelTerm, KernelTermExport, KernelType,
        StoredMachineTerm,
    };
    use crate::languages::interface::ImportedParameter;

    let _session = crate::kernel::VerificationSession::enter();
    let parameter = crate::kernel::TypeParameterName::intern("NamedAlgebraicParameter");
    let ty = parameter.algebraic_type();
    let selected = Variable(985_223);
    let read = StoredMachineTerm::read_at(
        &ExecutionState::new(),
        &Address::symbolic(Variable(985_224)),
        MachineIntegerType::Int32,
    );
    let read = read.root().expect("retained read");
    let compound = KernelTerm::algebraic_call(
        ty.clone(),
        "other_result".to_owned(),
        vec![(read.clone(), None)],
    );
    let variable = KernelTerm::variable(KernelType::Algebraic(ty.clone()), selected);
    let arguments = [&compound, &variable].map(|root| {
        ProgramExpression::value(ExecutionValue::Shared(KernelTerm::program_parameter(
            root.clone(),
        )))
    });
    let parameters = ["other", "selected"]
        .map(|name| ImportedParameter::new(InterfaceType::Parameter(parameter), name.into(), None));
    let term = crate::kernel::AlgebraicTerm {
        algebraic_type: ty,
        node: AlgebraicTermNode::Variable(selected),
    };
    let count = KernelTermExport::algebraic_export_count();
    let raised = synthesize_surface_algebraic(
        &term,
        ParameterBinding::new(&parameters, &arguments),
        &ExecutionState::new(),
        &BTreeMap::new(),
    )
    .expect("the retained variable has its declared source name");
    assert_eq!(
        diagnostics::describe_contract_expression(&raised),
        "selected"
    );
    assert_eq!(KernelTermExport::algebraic_export_count(), count);
    assert!(!compound.has_cached_native_argument());
    assert!(!variable.has_cached_native_argument());
    assert!(!read.has_cached_machine_leaf());
}

#[test]
fn selected_scalar_reads_raise_at_each_recorded_point_with_cold_leaves() {
    use crate::kernel::{KernelTermExport, StoredMachineTerm, VerificationSession};

    let _session = VerificationSession::enter();
    let cell = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(0));
    for (format, pointer_type) in [
        (MachineIntegerType::UInt8, ProgramType::UInt8Pointer),
        (MachineIntegerType::Int32, ProgramType::Int32Pointer),
        (MachineIntegerType::UInt32, ProgramType::UInt32Pointer),
        (MachineIntegerType::UInt64, ProgramType::UInt64Pointer),
    ] {
        let entry = ExecutionState::new()
            .with_local("p", ProgramValue::typed_pointer(cell.clone(), pointer_type))
            .begin_function_entry_memory();
        let first = local_read_test_store(&entry, &cell, format.program_type(), 7);
        let current = local_read_test_store(&first, &cell, format.program_type(), 9);
        let selector = ProgramPointSelector::test_entry("before_store".into());
        let mut points = RecordedStates::new();
        points.insert(selector.clone(), first.clone());
        let _points = SynthesisRecordedPointsScope::enter(&points);
        let reads =
            [&first, &current].map(|state| StoredMachineTerm::read_at(state, &cell, format));
        assert_ne!(reads[0].root(), reads[1].root());

        let exports = KernelTermExport::machine_export_count();
        for (index, read) in reads.iter().enumerate() {
            let root = read.root().expect("retained scalar read");
            let raised = raise_kernel_term(
                root,
                ParameterBinding::default(),
                &current,
                &BTreeMap::new(),
            )
            .expect("the selected scalar read has a point spelling");
            assert_eq!(
                matches!(&raised, SyntaxTerm::At { selector: actual, .. } if actual == &selector),
                index == 0,
                "{raised:?}"
            );
            let (point, address, kind) = root.written_read_descriptor().unwrap();
            assert_eq!(
                kind,
                crate::kernel::LoadKind::of_type(format.program_type()).unwrap()
            );
            let value_type = match format {
                MachineIntegerType::UInt64 => ProgramType::UInt64,
                _ => kind.scalar_read_type().unwrap(),
            };
            assert_eq!(
                Some(raised),
                synthesize_point_read(
                    point,
                    &address,
                    value_type,
                    ParameterBinding::default(),
                    &current,
                    &BTreeMap::new(),
                )
            );
            assert!(!root.has_cached_machine_leaf());
            assert!(!root.has_cached_native_argument());
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}

#[test]
fn point_named_pointer_raises_its_retained_displacement_at_either_stride() {
    use crate::kernel::{KernelTerm, KernelTermExport, KernelType, MachineBinaryOp};

    let _session = crate::kernel::VerificationSession::enter();
    let function =
        syntax::parse_function("struct Cursor { int32* data; }; void read(struct Cursor* c) {}")
            .unwrap();
    let parameter = Address::symbolic(Variable(997_105));
    let variable = Variable(997_106);
    let arguments = [ProgramExpression::value(ProgramValue::pointer(
        parameter.clone(),
    ))];
    let state = ExecutionState::new()
        .with_local("c", ProgramValue::pointer(parameter.clone()))
        .with_local("index", int32(OldMachineTerm::var(variable)))
        .begin_function_entry_memory();
    let loaded = Address::loaded_value_at(&state.program_point(), &parameter);
    assert!(loaded.as_loaded_value().unwrap().identity.is_point_named());

    let format = MachineIntegerType::Int32;
    let index = KernelTerm::machine_binary_shared(
        format,
        MachineBinaryOp::Add,
        [
            KernelTerm::variable(KernelType::Program(ProgramType::Int32), variable),
            KernelTerm::int32_literal(1),
        ],
    );
    let exports = KernelTermExport::machine_export_count();
    for stride in [4, 2] {
        let pointer = loaded.with_offset(AddressOffset::int32_scaled(
            MachineOperandView::Shared(&index).retain(format),
            stride,
        ));
        let _scope = SurfaceSynthesisScope::enter();
        let raised = synthesize_surface_pointer_expression_routes(
            &pointer,
            ParameterBinding::new(function.parameters(), &arguments),
            &state,
            &BTreeMap::new(),
        )
        .expect("the point-named field and its scaled displacement have source spellings");
        let SyntaxTerm::Add(base, offset) = raised else {
            panic!("the loaded pointer offset must be additive");
        };
        let cast_type = match base.as_ref() {
            SyntaxTerm::CUnary {
                op: CUnaryOp::Cast(CastShape { target_type, .. }),
                ..
            } => Some(target_type),
            _ => None,
        };
        assert_eq!(
            cast_type,
            (stride == 2).then_some(&ProgramType::UInt16Pointer)
        );
        let base = diagnostics::describe_contract_expression(&base);
        let offset = diagnostics::describe_contract_expression(&offset);
        assert!(base.contains("c->data"), "{base}");
        assert_eq!(base.contains("as (uint16 *)"), stride == 2, "{base}");
        assert!(
            offset.contains("index") && offset.contains("+ 1"),
            "{offset}"
        );
        assert!(!index.has_cached_native_argument());
        assert!(!index.has_cached_machine_leaf());
    }
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}

#[test]
fn recorded_scalar_read_keeps_its_store_point_and_access_kind() {
    use crate::kernel::{LoadKind, SymbolicMemory, VerificationSession, canonical_read_at};

    let _session = VerificationSession::enter();
    let cell = Address::new(
        "local:synthesis_read_cell".into(),
        AddressOffset::constant(0),
    );
    let entry = ExecutionState::new()
        .with_memory(SymbolicMemory::new().with_block(cell.base.clone(), 8))
        .begin_function_entry_memory();
    let store = |state: &ExecutionState, value| {
        state.clone().with_memory(
            state
                .memory()
                .clone()
                .store(cell.clone(), ProgramValue::uint64_literal(value)),
        )
    };
    let before = store(&entry, 1);
    let after = store(&before, 2);
    let read = canonical_read_at(&before.program_point(), &cell, LoadKind::Bits64);
    assert!(scalar_read_in_state(&read, &before));
    assert!(!scalar_read_in_state(&read, &after));
    assert_ne!(
        read,
        canonical_read_at(&before.program_point(), &cell, LoadKind::Int32),
    );

    let mark = ProgramPointSelector::test_entry("before_overwrite".into());
    let mut recorded = RecordedStates::new();
    recorded.insert(mark.clone(), before.clone());
    let _recorded = SynthesisRecordedPointsScope::enter(&recorded);
    let (selector, state) = recorded_point_of_load(&read).expect("the read's named store");
    assert_eq!(selector, mark);
    assert_eq!(state.program_point(), before.program_point());
}

#[test]
fn a_viewable_range_keeps_its_pointer_reads_selected_exit() {
    use crate::kernel::{KernelTerm, Load, StoredMachineTerm};

    let _session = crate::kernel::VerificationSession::enter();
    let function =
        syntax::parse_function("struct Cursor { int32* data; }; void read(struct Cursor* c) {}")
            .unwrap();
    let cell = Address::symbolic(Variable(997_107));
    let cursor = ProgramValue::pointer(cell.clone());
    let arguments = [ProgramExpression::value(cursor.clone())];
    let bindings = ParameterBinding::new(function.parameters(), &arguments);
    let before = ExecutionState::new()
        .with_local("c", cursor)
        .begin_function_entry_memory();
    let selected = before
        .program_point()
        .place_read_version(&cell, ProgramType::Int32Pointer)
        .expect("the earlier read of the declared pointer field");
    let saved_base = Load::at(selected.clone(), &cell).address();
    let after = before.clone().with_memory(before.memory().clone().store(
        cell.clone(),
        ProgramValue::typed_pointer(
            Address::symbolic(Variable(997_108)),
            ProgramType::Int32Pointer,
        ),
    ));
    assert_ne!(
        after
            .program_point()
            .place_read_version(&cell, ProgramType::Int32Pointer),
        Some(selected),
    );
    let selector = ProgramPointSelector::test_entry("before_store".into());
    let mut recorded = RecordedStates::new();
    recorded.insert(selector, before.clone());
    let _recorded = SynthesisRecordedPointsScope::enter(&recorded);
    for count in [4, 3] {
        let bytes = KernelTerm::int32_literal(count);
        let expected = Proposition::MemoryLoadable {
            memory: after.memory().clone(),
            point: after.program_point().path_link().clone(),
            base: saved_base.clone(),
            bytes: StoredMachineTerm::from_root(bytes.clone()).unwrap(),
            wide: false,
        };
        let raised = synthesize_surface_proposition(&expected, bindings, &after)
            .expect("the saved pointer and zero-based extent have source spellings");
        let text = crate::surface::printing::source_click_proposition(&raised);
        assert!(
            matches!(
                &raised,
                SyntaxProposition::ResourceViewable {
                    resource: ResourceSubject::SavedMemory {
                        base: SyntaxTerm::At { selector: name, .. },
                        ..
                    },
                } if name == &ProgramPointSelector::test_entry("before_store".into())
            ),
            "{text}"
        );
        assert!(text.contains("c->data"), "{text}");
        assert!(
            text.contains(if count == 4 { "[0..1]" } else { "[0..3]" }),
            "{text}"
        );
        let lowered = relower_written_proposition_with_states(&raised, &before, &after, &recorded)
            .expect("the saved pointer read lowers at its selected point");
        assert_eq!(lowered, expected, "{text}");
        assert!(!bytes.has_cached_native_argument());
    }
}

#[test]
fn separate_round_trips_without_generating_span_obligations() {
    use crate::kernel::{MemoryRange, Pointer, Resource};
    for wide in [false, true] {
        let pointer = Pointer::new(
            Address::symbolic(Variable(997001)),
            ProgramType::Int32Pointer,
        );
        let end = OldMachineTerm::var(Variable(997002));
        let zero = if wide {
            OldMachineTerm::uint64_constant(0)
        } else {
            OldMachineTerm::constant(0)
        };
        let range = if wide {
            MemoryRange::from_pointer_value_wide(&pointer, zero.clone(), end.clone(), 4)
        } else {
            MemoryRange::from_pointer_value(&pointer, zero.clone(), end.clone(), 4)
        };
        let empty = if wide {
            MemoryRange::from_pointer_value_wide(&pointer, zero.clone(), zero, 4)
        } else {
            MemoryRange::from_pointer_value(&pointer, zero.clone(), zero, 4)
        };
        let expected = Proposition::ResourceSeparate {
            left: Box::new(Resource::Memory(range)),
            right: Box::new(Resource::Memory(empty)),
        };
        let state = ExecutionState::new()
            .with_local("p", ProgramValue::Pointer(pointer.clone()))
            .with_local(
                "n",
                if wide {
                    ProgramValue::UInt64(crate::kernel::RetainedUInt64::from_test_word(end.clone()))
                } else {
                    crate::kernel::int32(end.clone())
                },
            );
        let parameters = vec![
            crate::languages::interface::ImportedParameter::new(
                InterfaceType::Int32Pointer,
                "p".into(),
                None,
            ),
            crate::languages::interface::ImportedParameter::new(
                if wide {
                    InterfaceType::UInt64(crate::languages::c::target::LongRank::LongLong)
                } else {
                    InterfaceType::Int32
                },
                "n".into(),
                None,
            ),
        ];
        let arguments = vec![
            ProgramExpression::value(ProgramValue::Pointer(pointer)),
            ProgramExpression::value(if wide {
                ProgramValue::UInt64(crate::kernel::RetainedUInt64::from_test_word(end))
            } else {
                crate::kernel::int32(end)
            }),
        ];
        let raised = synthesize_surface_proposition_with_names(
            &expected,
            ParameterBinding::new(&parameters, &arguments),
            &state,
            &BTreeMap::new(),
        )
        .expect("separation has a structural spelling");
        let text = crate::surface::printing::source_click_proposition(&raised);
        let ty = if wide { "uint64" } else { "int32" };
        let parsed = parser::parse(&format!(
            "theorem probe(p: int32*, n: {ty}) {{ requires {text}; ensures true; }}"
        ))
        .unwrap();
        let Requirement::Proposition(written) = &parsed.theorem_definitions()[0].requires()[0]
        else {
            panic!()
        };
        let (lowered, _, _, obligations) =
            crate::surface::proof::fixed_state_proofs::lower_fixed_state_proposition_retaining_requirements(
                written, &PureFactContext::new(),
                ContractEnvironment::new(&ProgramValueBindings::new(), &BTreeMap::new()),
                FixedStateFrame::new(&state, &state, None, &RecordedStates::default()),
                SpecDefinitions::new(&PredicateEnvironment::new(&[]), &ClickFunctionEnvironment::new(&[])),
                FixedStateLoweringOptions::default(),
            ).unwrap();
        assert_eq!(lowered, expected, "{text}");
        assert!(
            obligations.is_empty(),
            "naming ranges must not owe physical spans: {obligations:?}"
        );
    }
}

#[test]
fn observed_and_bare_conditional_reads_keep_the_written_comparison_on_replay() {
    let _session = crate::kernel::VerificationSession::enter();
    let state = ExecutionState::new()
        .begin_function_entry_memory()
        .with_local(
            "p",
            ProgramValue::typed_pointer(
                Address::symbolic(Variable(1_099_912)),
                ProgramType::Int32Pointer,
            ),
        )
        .with_local(
            "x",
            crate::kernel::test_terms::int32_variable_value(1_099_913),
        );
    let lower = |text: &str| {
        let parsed = parser::parse(&format!(
            "void probe(int32 *p, int32 x) {{ requires {text}; ensures true; }}"
        ))
        .unwrap();
        let Requirement::Proposition(requirement) = &parsed.function_blocks()[0].requires()[0]
        else {
            panic!("comparison requirement");
        };
        relower_written_proposition(requirement, &state).unwrap()
    };
    let conditional = "(if load<int32>(p) == 0 { 0 } else { 1 })";
    let observed = lower(&format!("to_integer({conditional}) <= to_integer(x)"));
    let bare = lower(&format!("{conditional} <= x"));
    // A comparison of two `int32` values is the `int32` comparison whatever
    // its operand holds, and the observations of a fixed-size conditional
    // compare as that same native comparison.
    assert_eq!(observed, bare);
    assert!(bare.written_machine_comparison().is_some());
    for proposition in [observed, bare] {
        let raised =
            synthesize_surface_proposition(&proposition, ParameterBinding::default(), &state)
                .expect("conditional comparison spelling");
        let spelling = crate::surface::printing::source_click_proposition(&raised);
        assert_eq!(lower(&spelling), proposition, "{spelling}");
    }
}

#[test]
fn masked_cell_conditional_replays_the_selected_machine_or_integer_guard() {
    let _session = crate::kernel::VerificationSession::enter();
    let state = ExecutionState::new()
        .begin_function_entry_memory()
        .with_local(
            "p",
            ProgramValue::typed_pointer(
                Address::symbolic(Variable(1_099_917)),
                ProgramType::Int32Pointer,
            ),
        )
        .with_local(
            "x",
            crate::kernel::test_terms::int32_variable_value(1_099_918),
        );
    let lower = |source: &str| {
        let parsed = parser::parse(&format!(
            "void probe(int32 *p, int32 x) {{ requires {source}; ensures true; }}"
        ))
        .unwrap();
        let Requirement::Proposition(requirement) = &parsed.function_blocks()[0].requires()[0]
        else {
            panic!("conditional")
        };
        relower_written_proposition(requirement, &state).unwrap()
    };
    let conditional = |guard: &str| {
        format!("to_integer(if {guard} {{ 0 as int32 }} else {{ 1 as int32 }}) <= to_integer(x)")
    };
    let machine = lower(&conditional(
        "(to_integer(load<int32>(p) & 1) : Integer) == 0",
    ));
    let integer = lower(&conditional(
        "((load<int32>(p) & 1) as int32) == (0 as int32)",
    ));
    // The masked guard `(load<int32>(p) & 1) as int32 == 0 as int32` compares
    // two `int32` values, so it is the native guard its observation also
    // lowers to.
    assert_eq!(machine, integer);
    for original in [machine, integer] {
        let raised =
            synthesize_surface_proposition(&original, ParameterBinding::default(), &state).unwrap();
        let source = crate::surface::printing::source_click_proposition(&raised);
        assert_eq!(lower(&source), original, "{source}");
    }
}

/// Compare structural lowering separately from proving the use site's debts.
/// Ordinary proof operations still check those debts before admitting a fact.
fn relower_written_proposition(
    surface: &SyntaxProposition,
    state: &ExecutionState,
) -> Result<Proposition, String> {
    relower_written_proposition_with_states(surface, state, state, &RecordedStates::default())
}

#[test]
fn a_printed_void_pointer_coercion_round_trips_its_pointer_type() {
    let parse = |text: &str| {
        parser::parse(&format!(
            "void probe(int32* pointer, void* other) {{ requires {text}; ensures true; }}"
        ))
        .unwrap()
    };
    let file = parse("other == pointer");
    let function = &file.function_blocks()[0];
    let Requirement::Proposition(mut proposition) = function.requires()[0].clone() else {
        panic!("expected a comparison requirement");
    };
    let SyntaxProposition::Comparison { right, .. } = &mut proposition else {
        panic!("expected a comparison");
    };
    *right = crate::surface::lowering::pure_function_parameter_argument(
        &function.signature().parameters()[1],
        right,
    );
    let state = ExecutionState::new()
        .with_local(
            "pointer",
            ProgramValue::typed_pointer(
                Address::symbolic(Variable(910_001)),
                ProgramType::Int32Pointer,
            ),
        )
        .with_local(
            "other",
            ProgramValue::typed_pointer(
                Address::symbolic(Variable(910_002)),
                ProgramType::VoidPointer,
            ),
        );
    let written = crate::surface::printing::source_click_proposition(&proposition);
    let parsed = parse(&written);
    let Requirement::Proposition(reparsed) = &parsed.function_blocks()[0].requires()[0] else {
        panic!("expected a comparison requirement");
    };
    assert_eq!(
        relower_written_proposition(reparsed, &state).unwrap(),
        relower_written_proposition(&proposition, &state).unwrap(),
        "{written}"
    );
}

/// `(wide & 1u64) == narrow` compares a `uint64` word with an `int32` one,
/// which lowering widens. Raising must leave the widening to lowering: with
/// it written as a cast, both operands have one format and the comparison
/// lowers to a different node.
#[test]
fn a_wide_equality_with_a_narrow_operand_round_trips() {
    let file = parser::parse(
        "void probe(uint64 wide, int32 narrow) { requires (wide & 1u64) == narrow; ensures true; }",
    )
    .unwrap();
    let Requirement::Proposition(written) = file.function_blocks()[0].requires()[0].clone() else {
        panic!("expected a comparison requirement");
    };
    let state = ExecutionState::new()
        .with_local(
            "wide",
            crate::kernel::test_terms::uint64_variable_value(910_101),
        )
        .with_local(
            "narrow",
            crate::kernel::test_terms::int32_variable_value(910_102),
        );
    let original = relower_written_proposition(&written, &state).unwrap();
    let raised = synthesize_surface_proposition(&original, ParameterBinding::default(), &state)
        .expect("the equality must be spellable");
    assert_eq!(
        relower_written_proposition(&raised, &state),
        Ok(original),
        "{}",
        crate::surface::printing::source_click_proposition(&raised)
    );
}

/// A pointer whose address is an integer word, as a tagged parent pointer
/// is read, raises as the conversion it was written as, with its word
/// unsigned. (Lowering the conversion needs a state that records the word's
/// address, so this checks the spelling.)
#[test]
fn an_integer_converted_pointer_is_spelled_as_its_conversion() {
    let word = OldMachineTerm::var(Variable(910_201));
    let other = Address::symbolic(Variable(910_202));
    let state = ExecutionState::new()
        .with_local(
            "word",
            ProgramValue::UInt64(crate::kernel::RetainedUInt64::from_test_word(word.clone())),
        )
        .with_local(
            "other",
            ProgramValue::typed_pointer(other.clone(), ProgramType::Int32Pointer),
        );
    let masked = OldMachineTerm::bitwise_and_at(
        MachineIntegerType::UInt64,
        word,
        OldMachineTerm::uint64_constant(!3),
    );
    let fact = Proposition::condition_is(
        StoredConditionTerm::reduced_pointer_equal(
            &crate::kernel::Pointer::new(
                Address::from_integer_address(masked)
                    .expect("test value reconstructs a numeric address"),
                ProgramType::Int32Pointer,
            ),
            &crate::kernel::Pointer::new(other, ProgramType::Int32Pointer),
        ),
        true,
    );
    let raised = synthesize_surface_proposition(&fact, ParameterBinding::default(), &state)
        .expect("the conversion must be spellable");
    assert_eq!(
        crate::surface::printing::source_click_proposition(&raised),
        "((word & 18446744073709551612u64) as (int32 *)) == other"
    );
}

/// A pointer converted from an entry-state field word raises as the tree
/// the parser builds for its written spelling: the member read narrowed to
/// its field, and the conversion as a written Click cast. A different tree
/// for the same text can lower differently.
#[test]
fn an_entry_field_word_conversion_raises_as_its_parsed_tree() {
    let _session = crate::kernel::VerificationSession::enter();
    let function = syntax::parse_function(
        "struct Node { uint64 bits; struct Node* next; }; \
         void probe(struct Node* n, int32* other) {}",
    )
    .unwrap();
    let parameters = function.parameters().to_vec();
    let layout = parameters[0]
        .pointee_struct_layout()
        .or_else(|| parameters[0].struct_layout())
        .expect("the parameter points to a struct")
        .clone();
    let base = Address::new(
        AddressBase::ExternalArgument,
        AddressOffset::scaled_int32_node(OldMachineTerm::var(Variable(981_401)), 4),
    );
    let other = Address::symbolic(Variable(981_402));
    let arguments = [
        ProgramExpression::value(ProgramValue::pointer(base.clone())),
        ProgramExpression::value(ProgramValue::typed_pointer(
            other.clone(),
            ProgramType::Int32Pointer,
        )),
    ];
    let entry = ExecutionState::new()
        .with_local("n", ProgramValue::pointer(base.clone()))
        .with_local(
            "other",
            ProgramValue::typed_pointer(other, ProgramType::Int32Pointer),
        )
        .begin_function_entry_memory();
    let post = entry.clone().with_memory(
        entry
            .memory()
            .clone()
            .store(base, ProgramValue::uint64_literal(8)),
    );
    let file = crate::surface::parser::parse_with_layouts_and_aggregate_objects(
        "void probe(struct Node* n, int32* other) { \
         requires old(((n->bits & 18446744073709551612u64) as (int32 *))) == other; \
         ensures true; }",
        crate::surface::parser::ProgramLayouts {
            struct_layouts: [("Node".to_string(), layout)].into(),
            ..Default::default()
        },
    )
    .unwrap();
    let Requirement::Proposition(written) = &file.function_blocks()[0].requires()[0] else {
        panic!("expected a proposition");
    };
    let points = RecordedStates::new();
    let original = relower_written_proposition_with_states(written, &entry, &post, &points)
        .expect("the entry conversion lowers");
    let raised = synthesize_surface_proposition_at_entry_and_post(
        &original,
        ParameterBinding::new(&parameters, &arguments),
        &entry,
        &post,
    )
    .expect("the entry conversion has a spelling");
    assert_eq!(
        format!("{raised:?}"),
        format!("{written:?}"),
        "{}",
        crate::surface::printing::source_click_proposition(&raised)
    );
    assert_eq!(
        relower_written_proposition_with_states(&raised, &entry, &post, &points),
        Ok(original),
    );
}

fn relower_written_proposition_with_states(
    surface: &SyntaxProposition,
    pre_state: &ExecutionState,
    state: &ExecutionState,
    recorded_states: &RecordedStates,
) -> Result<Proposition, String> {
    crate::surface::proof::fixed_state_proofs::lower_fixed_state_proposition_retaining_requirements(
        surface,
        &PureFactContext::new(),
        ContractEnvironment::new(&ProgramValueBindings::new(), &BTreeMap::new()),
        FixedStateFrame::new(pre_state, state, None, recorded_states),
        SpecDefinitions::new(
            &PredicateEnvironment::new(&[]),
            &ClickFunctionEnvironment::new(&[]),
        ),
        FixedStateLoweringOptions::default(),
    )
    .map(|(proposition, _, _, _)| proposition)
}

/// One cell of a foreign static or file-scope object, spelled the way a
/// caller's own contract writes it: the qualified name under the source
/// alias, then the flat cell index used by the caller-side resource range.
fn qualified_cell(name: &str, base: &ProgramValue, index: i32) -> SyntaxTerm {
    SyntaxTerm::Index(
        Box::new(SyntaxTerm::QualifiedC {
            name: name.to_string(),
            lowered: ProgramExpression::value(base.clone()),
        }),
        Box::new(SyntaxTerm::IntegerLiteral(index.to_string())),
    )
}

fn qualified_multidimensional_cell(
    name: &str,
    base: &ProgramValue,
    row: i32,
    column: i32,
    columns: i32,
) -> SyntaxTerm {
    let flat_index = row * columns + column;
    SyntaxTerm::ArrayIndex {
        base: Box::new(SyntaxTerm::QualifiedC {
            name: name.to_string(),
            lowered: ProgramExpression::value(base.clone()),
        }),
        indexes: vec![
            SyntaxTerm::ProgramExpression(ProgramExpression::value(int32(row as u32))),
            SyntaxTerm::ProgramExpression(ProgramExpression::value(int32(column as u32))),
        ],
        dimensions: vec![1, columns as u32],
        lowered: ProgramExpression::Index(
            Box::new(ProgramExpression::value(base.clone())),
            Box::new(ProgramExpression::value(int32(flat_index as u32))),
        ),
    }
}

/// The spellings a caller's own contract records for a foreign object's
/// cells, the state that holds the object, and the load term of each cell.
///
/// This is the situation at a call whose callee's precondition reads its own
/// `static` or file-scope array: the caller stated the cells in its own
/// contract, which records the qualified spellings against their kernel
/// pointers, and the emitted requirement then reads the very same cells.
fn recorded_qualified_cells(
    block: &str,
    name: &str,
    cells: i32,
) -> (ExecutionState, SurfacePropositionMap, Vec<OldMachineTerm>) {
    let state = ExecutionState::new()
        .with_memory(SymbolicMemory::new().with_block(block, 4 * u32::try_from(cells).unwrap()));
    let base = ProgramValue::typed_pointer(
        Address::new(
            AddressBase::Concrete(block.into()),
            AddressOffset::constant(0),
        ),
        ProgramType::Int32Pointer,
    );
    let mut sources = SurfacePropositionMap::default();
    let loads = (0..cells)
        .map(|index| {
            let written = SyntaxProposition::Comparison {
                left: qualified_cell(name, &base, index),
                operator: ComparisonOperator::Equal,
                right: SyntaxTerm::ProgramExpression(ProgramExpression::value(int32(5))),
            };
            let lowered = relower_written_proposition(&written, &state)
                .expect("a qualified cell comparison lowers at a state holding the object");
            sources
                .record_lowering(&written, &lowered)
                .expect("the comparison lowers to matching logical structure");
            // The load term as lowering produced it: a registered load
            // variable, one of the two forms an emitted requirement carries.
            let Some((MachineIntegerType::Int32, CompareRelation::Equal, [load, _], _)) =
                lowered.written_machine_comparison()
            else {
                panic!("a qualified cell comparison lowers to one load equality");
            };
            load.clone()
        })
        .collect();
    (state, sources, loads)
}

/// The precondition every `static_array_parity_*`, `static_local_arrays`, and
/// `file_scope_static_arrays` call carries: each cell of the callee's own
/// static array is strictly inside `(-1000, 1000)`, left-nested exactly as
/// the contract's `and` chain lowers.
fn cells_within_bounds(loads: &[OldMachineTerm]) -> Proposition {
    let clauses = loads.iter().flat_map(|load| {
        [
            Proposition::condition_is(
                raw_machine_comparison(
                    MachineIntegerType::Int32,
                    CompareRelation::GreaterThan,
                    load,
                    &OldMachineTerm::constant((-1000i32) as u32),
                ),
                true,
            ),
            Proposition::condition_is(
                raw_machine_comparison(
                    MachineIntegerType::Int32,
                    CompareRelation::LessThan,
                    load,
                    &OldMachineTerm::constant(1000),
                ),
                true,
            ),
        ]
    });
    clauses
        .reduce(|left, right| Proposition::And(Box::new(left), Box::new(right)))
        .expect("a bounded object has at least one cell")
}

fn synthesized_under_sources(
    proposition: &Proposition,
    sources: &SurfacePropositionMap,
    state: &ExecutionState,
) -> Option<SyntaxProposition> {
    let _sources = QualifiedSynthesisScope::enter(sources);
    let _budget = SurfaceSynthesisScope::enter();
    synthesize_surface_proposition(proposition, ParameterBinding::default(), state)
}

/// Every qualified name the spelling of a proposition reaches for.
fn qualified_names_in(proposition: &SyntaxProposition) -> BTreeSet<String> {
    let mut names = BTreeSet::new();
    let mut propositions = vec![proposition];
    while let Some(proposition) = propositions.pop() {
        match proposition {
            SyntaxProposition::And(left, right)
            | SyntaxProposition::Or(left, right)
            | SyntaxProposition::Implies(left, right) => {
                propositions.push(left);
                propositions.push(right);
            }
            SyntaxProposition::Comparison { left, right, .. } => {
                for expression in [left, right] {
                    let mut base = expression;
                    while let SyntaxTerm::Index(inner, _)
                    | SyntaxTerm::Field { base: inner, .. }
                    | SyntaxTerm::ArrayIndex { base: inner, .. } = base
                    {
                        base = inner;
                    }
                    if let SyntaxTerm::QualifiedC { name, .. } = base {
                        names.insert(name.clone());
                    }
                }
            }
            _ => {}
        }
    }
    names
}

/// A call requirement that reads a foreign static or file-scope object's
/// cells is spelled as the qualified indexed objects the caller can already
/// write, and that spelling lowers back to exactly the requirement.
///
/// Package 10(c2) needs this: the planner may only state a requirement in a
/// `have` whose goal equals the requirement, so a spelling that merely looks
/// right is useless. Before this, `record_lowering` indexed only a bare
/// qualified object, so an indexed one left `qualified_load_sources` empty
/// and the requirement had no spelling at all.
///
/// Both forms an emitted requirement carries are covered: the registered
/// load variable lowering produces, and the resolved `MemoryLoad` the
/// prerequisite check names when it resolves loads along the memory
/// derivations. Those two are one cell under the kernel's naming law, and
/// the comparison is made in the registry-resolved form so that a spelling
/// of either is checked against the same cells.
#[test]
fn spelling_validation_cannot_defer_its_debts_to_a_statement_probe() {
    let state = ExecutionState::new()
        .with_local("x", crate::kernel::test_terms::int32_variable_value(894321));
    let candidate = SyntaxProposition::Comparison {
        left: SyntaxTerm::Call {
            name: "to_integer".into(),
            arguments: vec![SyntaxTerm::Add(
                Box::new(SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                    "x".into(),
                ))),
                Box::new(SyntaxTerm::IntegerLiteral("1".into())),
            )],
        },
        operator: ComparisonOperator::Equal,
        right: SyntaxTerm::IntegerLiteral("0".into()),
    };
    let proposition = relower_written_proposition(&candidate, &state).unwrap();
    let (accepted, probe) = super::super::execution_planning::probe_open_obligations(|| {
        synthesized_surface_matches_proposition(
            &candidate,
            &proposition,
            ParameterBinding::default(),
            &state,
        )
    });
    assert!(
        !accepted,
        "a spelling check must refuse its own unproved arithmetic domain"
    );
    assert!(
        probe.recorded.is_empty(),
        "a presentation check must not add execution debts"
    );
}

#[test]
fn definedness_round_trips_at_distinct_points_after_unfold_names_a_cell() {
    let _session = crate::kernel::VerificationSession::enter();
    let file = crate::surface::parse(
        "resource cell(p: int32*) { owns *p; fact defined(*p); }\n\
         int32 read(int32* p) { owns cell(p); ensures true; }",
    )
    .unwrap();
    let [Requirement::Resource(resource)] = file.function_blocks()[0].requires() else {
        panic!("expected the cell resource as the only requirement");
    };
    let parsed = syntax::parse_function("int32 read(int32* p) { return *p; }").unwrap();
    let resources = ResourceEnvironment::new(file.resource_definitions());
    let predicates = PredicateEnvironment::new(&[]);
    let functions = ClickFunctionEnvironment::new(&[]);
    let specs = SpecDefinitions::new(&predicates, &functions);
    let pointer = Address::symbolic(Variable(981_301));
    let value = ProgramValue::typed_pointer(pointer.clone(), ProgramType::Int32Pointer);
    let arguments = [ProgramExpression::value(value.clone())];
    let parameters = ParameterBinding::new(parsed.parameters(), &arguments);
    let historical = ExecutionState::new()
        .with_memory(SymbolicMemory::new().with_block(pointer.base.clone(), 4))
        .with_local("p", value.clone())
        .with_resource_context(
            ResourceContext::new()
                .unchecked_with_fact(ResourceFact::own_composite("cell".into(), vec![value])),
        );
    // A later point with the same memory, as a contract call's exit reaches.
    let mut current = historical.clone();
    current.complete_staged_memory_at_new_point();
    assert_eq!(historical.memory(), current.memory());
    let unfold = |state: ExecutionState| {
        let point = state.observation_point_id().unwrap();
        assert!(!matches!(
            state.memory().load(&pointer),
            ExpressionOutcome::Value(_)
        ));
        let checked = super::super::resources::unfold_composite_resource_for_proof(
            &resources,
            None,
            resource,
            resource,
            parameters,
            state,
            crate::kernel::proof::PureFactStore::default(),
            &mut SurfacePropositionMap::default(),
            specs,
            "unfold before raising definedness",
            0,
            &[],
            true,
        )
        .unwrap();
        assert!(matches!(
            checked.state.memory().load(&pointer),
            ExpressionOutcome::Value(_)
        ));
        let fact = Proposition::MemoryReadDefined {
            point: Default::default(),
            at: Some(point),
            memory: checked.state.memory().clone(),
            pointer: pointer.clone(),
            value_type: ProgramType::Int32,
        };
        assert!(checked.added_facts.contains(&fact));
        (checked.state, fact)
    };
    let (historical, historical_fact) = unfold(historical);
    let (current, current_fact) = unfold(current);
    // Each materialized run retains the point where its resource was unfolded.
    assert_ne!(historical.memory(), current.memory());
    assert_ne!(
        historical.observation_point_id(),
        current.observation_point_id()
    );
    let selector = ProgramPointSelector::test_entry("observed".into());
    let mut points = RecordedStates::new();
    points.insert(selector.clone(), historical);
    let _points = SynthesisRecordedPointsScope::enter(&points);
    let historical = synthesize_surface_proposition(&historical_fact, parameters, &current)
        .expect("the historical observation should have a spelling");
    assert!(
        matches!(&historical, SyntaxProposition::At { selector: selected, .. } if selected == &selector)
    );
    let present = synthesize_surface_proposition(&current_fact, parameters, &current)
        .expect("the current observation should have a spelling");
    assert!(matches!(&present, SyntaxProposition::Defined { .. }));
    for (spelled, fact) in [(historical, historical_fact), (present, current_fact)] {
        assert_eq!(
            relower_written_proposition_with_states(&spelled, &current, &current, &points),
            Ok(fact)
        );
    }
}

#[test]
fn ordinary_entry_cell_read_round_trips_after_overwrite() {
    let _session = crate::kernel::VerificationSession::enter();
    let pointer = Address::new(
        AddressBase::ExternalArgument,
        AddressOffset::scaled_int32_node(OldMachineTerm::var(Variable(981_302)), 4),
    );
    let entry = ExecutionState::new()
        .with_local(
            "p",
            ProgramValue::typed_pointer(pointer.clone(), ProgramType::Int32Pointer),
        )
        .begin_function_entry_memory();
    let post = entry.clone().with_memory(entry.memory().clone().store(
        pointer.clone(),
        crate::kernel::test_terms::int32_literal_value(7),
    ));
    let parsed =
        crate::surface::parse("theorem probe(p: int32*) { requires old(*p) < 6; ensures true; }")
            .unwrap();
    let Requirement::Proposition(written) = &parsed.theorem_definitions()[0].requires()[0] else {
        panic!("expected a proposition");
    };
    let points = RecordedStates::new();
    let original = relower_written_proposition_with_states(written, &entry, &post, &points)
        .expect("the historical read lowers");
    let read = OldMachineTerm::read_named(
        entry
            .program_point()
            .ordinary_typed_version(&pointer, ProgramType::Int32)
            .expect("the read has an entry version"),
        Box::new(pointer),
        crate::kernel::LoadKind::Int32,
    );
    let Proposition::ConditionIs(condition, true) = &original else {
        panic!("expected the read comparison");
    };
    let view = crate::kernel::machine_integer::comparison::structural_boolean_comparison_view(
        condition.producer_view(),
    )
    .unwrap();
    assert_eq!(
        crate::kernel::KernelTerm::retained_machine_operand(
            view.format,
            view.operands[0].operand_view(),
        ),
        crate::kernel::KernelTerm::retained_machine_operand(
            view.format,
            crate::kernel::MachineOperandView::Old(&read),
        ),
    );
    let raised = synthesize_surface_proposition_at_entry_and_post(
        &original,
        ParameterBinding::default(),
        &entry,
        &post,
    )
    .expect("the entry version has a spelling");
    let spelling = crate::surface::printing::source_click_proposition(&raised);
    assert!(spelling.contains("old("), "{spelling}");
    assert_eq!(
        relower_written_proposition_with_states(&raised, &entry, &post, &points),
        Ok(original),
    );
}

#[test]
fn qualified_static_read_spellings_retain_entry_and_current_epochs() {
    let _session = crate::kernel::VerificationSession::enter();
    let (entry, sources, loads) =
        recorded_qualified_cells("file-static:alpha.c:calls", "alpha::calls", 1);
    let address = Address::new(
        AddressBase::Concrete("file-static:alpha.c:calls".into()),
        AddressOffset::constant(0),
    );
    let post = entry
        .clone()
        .with_memory(entry.memory().clone().store(address.clone(), int32(7)));
    let current = crate::kernel::canonical_form_of_load(
        crate::kernel::intern_memory_ref(post.memory()),
        address,
        crate::kernel::LoadKind::Int32,
    );
    let named = Proposition::condition_is(
        raw_machine_comparison(
            MachineIntegerType::Int32,
            CompareRelation::Equal,
            &current,
            &loads[0],
        ),
        true,
    );
    let resolve = crate::kernel::resolve_load_variables_from_registry;
    let shared = Proposition::condition_is(
        crate::kernel::IntegerComparisonOperator::Equal.condition(
            crate::kernel::IntegerTerm::from_machine(MachineIntegerType::Int32, current).unwrap(),
            crate::kernel::IntegerTerm::add(
                crate::kernel::IntegerTerm::from_machine(
                    MachineIntegerType::Int32,
                    loads[0].clone(),
                )
                .unwrap(),
                crate::kernel::IntegerTerm::constant_i64(1),
            ),
        ),
        true,
    );
    let _sources = QualifiedSynthesisScope::enter(&sources);
    for goal in [named.clone(), resolve(&named), shared] {
        let spelled = synthesize_surface_proposition_at_entry_and_post(
            &goal,
            ParameterBinding::default(),
            &entry,
            &post,
        )
        .expect("qualified static reads keep the selected epochs");
        assert!(format!("{spelled:?}").contains("Old("), "{spelled:?}");
        let lowered = relower_written_proposition_with_states(
            &spelled,
            &entry,
            &post,
            &RecordedStates::new(),
        )
        .unwrap();
        assert_eq!(resolve(&lowered), resolve(&goal), "{spelled:?}");
    }
}

#[test]
fn foreign_static_cell_requirements_round_trip_through_their_qualified_spelling() {
    let (state, sources, loads) = recorded_qualified_cells(
        "static:increment_twice:values#static0",
        "static_local::increment_twice::values",
        3,
    );
    let requirement = cells_within_bounds(&loads);
    let resolve = crate::kernel::resolve_load_variables_from_registry;
    for requirement in [requirement.clone(), resolve(&requirement)] {
        let spelled = synthesized_under_sources(&requirement, &sources, &state)
            .expect("the requirement must be spellable");
        assert_eq!(
            relower_written_proposition(&spelled, &state)
                .as_ref()
                .map(resolve),
            Ok(resolve(&requirement)),
            "the spelling must lower back to exactly the requirement"
        );

        // The spelling is the caller's own qualified path, not a raw cell
        // address the language cannot write.
        assert_eq!(
            qualified_names_in(&spelled),
            BTreeSet::from(["static_local::increment_twice::values".to_string()]),
            "unexpected spelling {spelled:?}"
        );

        // Without the recorded spelling there is no qualified path to use,
        // so this is the index doing the work, not an accident of the state.
        let unrecorded =
            synthesized_under_sources(&requirement, &SurfacePropositionMap::default(), &state);
        assert!(
            unrecorded.map(|surface| relower_written_proposition(&surface, &state)
                .as_ref()
                .map(resolve)
                == Ok(resolve(&requirement)))
                != Some(true),
            "the qualified index must be what makes this spellable"
        );
    }
}

#[test]
fn qualified_multidimensional_cell_recovery_preserves_its_source_rank() {
    let block = "static:increment_twice:values#static0";
    let state = ExecutionState::new().with_memory(SymbolicMemory::new().with_block(block, 12));
    let base = ProgramValue::typed_pointer(
        Address::new(
            AddressBase::Concrete(block.into()),
            AddressOffset::constant(0),
        ),
        ProgramType::Int32Pointer,
    );
    let surface = SyntaxProposition::Comparison {
        left: qualified_multidimensional_cell(
            "static_local::increment_twice::values",
            &base,
            0,
            2,
            3,
        ),
        operator: ComparisonOperator::Equal,
        right: SyntaxTerm::ProgramExpression(ProgramExpression::value(int32(5))),
    };
    let lowered = relower_written_proposition(&surface, &state)
        .expect("a qualified multidimensional cell comparison lowers");
    let mut sources = SurfacePropositionMap::default();
    sources
        .record_lowering(&surface, &lowered)
        .expect("the multidimensional source spelling records");
    let spelled = synthesized_under_sources(&lowered, &sources, &state)
        .expect("the recorded multidimensional spelling is recoverable");
    assert!(matches!(
        spelled,
        SyntaxProposition::Comparison {
            left: SyntaxTerm::ArrayIndex { .. },
            ..
        }
    ));
    assert_eq!(
        relower_written_proposition(&spelled, &state),
        Ok(lowered),
        "the recovered spelling must lower to the exact cell"
    );
}

/// One fixture's call requirement over a foreign object: spellable as that
/// object's qualified cells, and re-lowering to the same cells.
fn assert_foreign_object_requirement_is_spellable(block: &str, name: &str, cells: i32) {
    let (state, sources, loads) = recorded_qualified_cells(block, name, cells);
    let requirement = cells_within_bounds(&loads);
    let resolve = crate::kernel::resolve_load_variables_from_registry;
    let spelled = synthesized_under_sources(&requirement, &sources, &state)
        .unwrap_or_else(|| panic!("`{name}`: the call requirement must be spellable"));
    assert_eq!(
        qualified_names_in(&spelled),
        BTreeSet::from([name.to_string()]),
        "`{name}`: unexpected spelling {spelled:?}"
    );
    assert_eq!(
        relower_written_proposition(&spelled, &state)
            .as_ref()
            .map(resolve),
        Ok(resolve(&requirement)),
        "`{name}`: the spelling must lower back to the requirement"
    );
}

/// `file_scope_static_arrays` calls `alpha` and `beta`, each bounding the
/// two cells of its own translation unit's `static int32 values[2]`. Two
/// same-named file-scope objects stay separate spellings.
#[test]
fn file_scope_static_array_call_requirements_are_spellable() {
    assert_foreign_object_requirement_is_spellable(
        "global:values#file-static:alpha.c",
        "alpha_file::values",
        2,
    );
    assert_foreign_object_requirement_is_spellable(
        "global:values#file-static:beta.c",
        "beta_file::values",
        2,
    );
}

/// The caller of `forall_loadable_range.c`: `range_probe(uint8 bytes[],
/// int32 len)`, its byte pointer an external argument and its length
/// symbolic, exactly as the fixture reaches the call.
fn external_byte_range_caller() -> (
    Vec<crate::languages::interface::ImportedParameter>,
    Vec<ProgramExpression>,
    ExecutionState,
) {
    let pointer = Address::new(
        AddressBase::ExternalArgument,
        AddressOffset::scaled_int32_node(OldMachineTerm::var(Variable(100_000)), 1),
    );
    let pointer = ProgramValue::typed_pointer(pointer, ProgramType::UInt8Pointer);
    let length = crate::kernel::test_terms::int32_variable_value(1);
    let parameters = vec![
        crate::languages::interface::ImportedParameter::new(
            InterfaceType::UInt8Pointer,
            "bytes".to_string(),
            None,
        ),
        crate::languages::interface::ImportedParameter::new(
            InterfaceType::Int32,
            "len".to_string(),
            None,
        ),
    ];
    let arguments = vec![
        ProgramExpression::value(pointer.clone()),
        ProgramExpression::value(length.clone()),
    ];
    let state = ExecutionState::new()
        .with_local("bytes", pointer)
        .with_local("len", length);
    (parameters, arguments, state)
}

#[test]
fn exact_external_zero_based_byte_range_round_trips_symbolic_end() {
    let (parameters, arguments, state) = external_byte_range_caller();
    let requirement = Proposition::MemoryLoadable {
        point: Default::default(),
        memory: state.memory().clone(),
        base: match &arguments[0] {
            ProgramExpression::Value(literal_value)
                if let Some(pointer) = literal_value.value().pointer() =>
            {
                pointer.address().clone()
            }
            _ => unreachable!(),
        },
        bytes: (OldMachineTerm::add(
            OldMachineTerm::var(Variable(1)),
            OldMachineTerm::constant(1),
        ))
        .into(),
        wide: false,
    };
    let synthesized = synthesize_source_projection_proposition_with_bound_variable_names(
        &requirement,
        ParameterBinding::new(&parameters, &arguments),
        &state,
        &BTreeMap::new(),
    )
    .expect("the exact external byte range must be spellable");
    let SyntaxProposition::Loadable { segment } = &synthesized else {
        panic!("the requirement must remain one viewability: {synthesized:?}");
    };
    assert_eq!(segment.base, ProgramExpression::Variable("bytes".into()));
    assert_eq!(segment.start, ProgramExpression::value(int32(0)));
    assert_eq!(
        segment.end,
        ProgramExpression::Add(
            Box::new(ProgramExpression::Variable("len".into())),
            Box::new(ProgramExpression::value(int32(1))),
        )
    );
    assert_eq!(
        relower_written_proposition(&synthesized, &state),
        Ok(requirement)
    );
}

#[test]
fn exact_external_zero_based_byte_range_resolves_direct_variable_argument() {
    let (parameters, mut arguments, state) = external_byte_range_caller();
    let base = match &arguments[0] {
        ProgramExpression::Value(literal_value)
            if let Some(pointer) = literal_value.value().pointer() =>
        {
            pointer.address().clone()
        }
        _ => unreachable!(),
    };
    arguments[0] = ProgramExpression::Variable("bytes".into());
    let requirement = Proposition::MemoryLoadable {
        point: Default::default(),
        memory: state.memory().clone(),
        base,
        bytes: (OldMachineTerm::add(
            OldMachineTerm::var(Variable(1)),
            OldMachineTerm::constant(1),
        ))
        .into(),
        wide: false,
    };
    let synthesized = synthesize_source_projection_proposition_with_bound_variable_names(
        &requirement,
        ParameterBinding::new(&parameters, &arguments),
        &state,
        &BTreeMap::new(),
    )
    .expect("the exact named local argument must resolve to its declared byte parameter");
    let SyntaxProposition::Loadable { segment } = synthesized else {
        panic!("the requirement must remain one viewability");
    };
    assert_eq!(segment.base, ProgramExpression::Variable("bytes".into()));
}

#[test]
fn exact_external_zero_based_byte_range_rejects_ambiguous_alias() {
    let (mut parameters, mut arguments, state) = external_byte_range_caller();
    parameters.push(crate::languages::interface::ImportedParameter::new(
        InterfaceType::UInt8Pointer,
        "alias".to_string(),
        None,
    ));
    arguments.push(arguments[0].clone());
    let requirement = Proposition::MemoryLoadable {
        point: Default::default(),
        memory: state.memory().clone(),
        base: match &arguments[0] {
            ProgramExpression::Value(literal_value)
                if let Some(pointer) = literal_value.value().pointer() =>
            {
                pointer.address().clone()
            }
            _ => unreachable!(),
        },
        bytes: (OldMachineTerm::constant(4)).into(),
        wide: false,
    };
    assert!(
        synthesize_source_projection_proposition_with_bound_variable_names(
            &requirement,
            ParameterBinding::new(&parameters, &arguments),
            &state,
            &BTreeMap::new(),
        )
        .is_none(),
        "an exact aliased pointer must not select one source spelling by position"
    );
}

/// The `forall_loadable_range` call requirement as the kernel emits it:
/// every in-range byte of an external-argument pointer is loadable, its byte
/// count left as the written `(k + 1) - k`.
fn external_byte_range_requirement(binder: Variable, length: &OldMachineTerm) -> Proposition {
    let index = OldMachineTerm::var(binder);
    crate::kernel::quantifiers::test_forall(
        Default::default(),
        binder,
        Sort::ProgramInt32,
        Proposition::Implies(
            Box::new(Proposition::And(
                Box::new(Proposition::condition_is(
                    raw_machine_comparison(
                        MachineIntegerType::Int32,
                        CompareRelation::LessEqual,
                        &OldMachineTerm::constant(0),
                        &index,
                    ),
                    true,
                )),
                Box::new(Proposition::condition_is(
                    raw_machine_comparison(
                        MachineIntegerType::Int32,
                        CompareRelation::LessThan,
                        &index,
                        length,
                    ),
                    true,
                )),
            )),
            Box::new(Proposition::MemoryLoadable {
                point: Default::default(),
                memory: SymbolicMemory::new(),
                base: Address::new(
                    AddressBase::ExternalArgument,
                    AddressOffset::raw_add(
                        AddressOffset::scaled_int32_node(OldMachineTerm::var(Variable(100_000)), 1),
                        AddressOffset::scaled_int32_node(index.clone(), 1),
                    ),
                ),
                bytes: (binary_node!(
                    Int32,
                    Subtract,
                    binary_node!(Int32, Add, index.clone(), OldMachineTerm::constant(1),),
                    index,
                ))
                .into(),
                wide: false,
            }),
        ),
    )
}

fn external_symbolic_element_context(
    memory: SymbolicMemory,
) -> (
    Vec<crate::languages::interface::ImportedParameter>,
    Vec<ProgramExpression>,
    ExecutionState,
) {
    let pointer = Address::new(
        AddressBase::ExternalArgument,
        AddressOffset::scaled_int32_node(OldMachineTerm::var(Variable(100_000)), 1),
    );
    let pointer = ProgramValue::typed_pointer(pointer, ProgramType::UInt8Pointer);
    let index = crate::kernel::test_terms::int32_variable_value(100_001);
    let parameters = vec![
        crate::languages::interface::ImportedParameter::new(
            InterfaceType::UInt8Pointer,
            "bytes".to_string(),
            None,
        ),
        crate::languages::interface::ImportedParameter::new(
            InterfaceType::Int32,
            "index".to_string(),
            None,
        ),
    ];
    let arguments = vec![
        ProgramExpression::value(pointer.clone()),
        ProgramExpression::value(index.clone()),
    ];
    let state = ExecutionState::new()
        .with_memory(memory)
        .with_local("bytes", pointer)
        .with_local("index", index);
    (parameters, arguments, state)
}

fn external_symbolic_element_requirement(memory: SymbolicMemory, index: Variable) -> Proposition {
    external_symbolic_element_requirement_term(memory, OldMachineTerm::var(index))
}

fn external_symbolic_element_requirement_term(
    memory: SymbolicMemory,
    index: OldMachineTerm,
) -> Proposition {
    Proposition::MemoryLoadable {
        point: Default::default(),
        memory,
        base: Address::new(
            AddressBase::ExternalArgument,
            AddressOffset::raw_add(
                AddressOffset::scaled_int32_node(OldMachineTerm::var(Variable(100_000)), 1),
                AddressOffset::scaled_int32_node(index.clone(), 1),
            ),
        ),
        bytes: (binary_node!(
            Int32,
            Subtract,
            binary_node!(Int32, Add, index.clone(), OldMachineTerm::constant(1),),
            index,
        ))
        .into(),
        wide: false,
    }
}

fn external_symbolic_element_constant_byte_requirement(
    memory: SymbolicMemory,
    index: Variable,
) -> Proposition {
    let mut requirement = external_symbolic_element_requirement(memory, index);
    let Proposition::MemoryLoadable { bytes, .. } = &mut requirement else {
        unreachable!();
    };
    *bytes = OldMachineTerm::constant(1).into();
    requirement
}

/// The unresolved `strlen` carrier: an existential length whose successor is
/// defined, followed by a guarded universal one-byte loadability range. The
/// caller's outer `loadable(bytes[0..len + 1])` fact is a separate premise;
/// this regression targets the quantified `k` carrier that retains `1`.
fn full_external_guarded_range_surface() -> SyntaxProposition {
    let length_binder = SurfaceBinder::fresh();
    let index_binder = SurfaceBinder::fresh();
    let length = length_binder.reference();
    let index = index_binder.reference();
    let quantified_range = SyntaxProposition::Loadable {
        segment: ContractSegment {
            element_type: None,
            uninitialized: false,
            state: ContractSegmentState::Current,
            base: ProgramExpression::Variable("bytes".into()),
            start: ProgramExpression::Variable(index_binder.kernel_name()),
            end: ProgramExpression::Add(
                Box::new(ProgramExpression::Variable(index_binder.kernel_name())),
                Box::new(ProgramExpression::value(int32(1))),
            ),
            surface: ContractSegmentSurface::Range {
                base: SyntaxTerm::ProgramExpression(ProgramExpression::Variable("bytes".into())),
                start: index.clone(),
                end: SyntaxTerm::Add(
                    Box::new(index.clone()),
                    Box::new(SyntaxTerm::ProgramExpression(ProgramExpression::value(
                        int32(1),
                    ))),
                ),
            },
        },
    };
    let all_before_loadable = SyntaxProposition::ForAll {
        click_type: ClickType::Program(InterfaceType::Int32),
        name: index_binder,
        written_name: None,
        body: Box::new(SyntaxProposition::Implies(
            Box::new(SyntaxProposition::And(
                Box::new(SyntaxProposition::Comparison {
                    left: index.clone(),
                    operator: ComparisonOperator::GreaterEqual,
                    right: SyntaxTerm::ProgramExpression(ProgramExpression::value(int32(0))),
                }),
                Box::new(SyntaxProposition::Comparison {
                    left: index.clone(),
                    operator: ComparisonOperator::LessThan,
                    right: length.clone(),
                }),
            )),
            Box::new(quantified_range),
        )),
    };
    SyntaxProposition::Exists {
        click_type: ClickType::Program(InterfaceType::Int32),
        name: length_binder.clone(),
        written_name: None,
        body: Box::new(SyntaxProposition::And(
            Box::new(SyntaxProposition::Defined {
                expression: SyntaxTerm::ProgramExpression(ProgramExpression::Add(
                    Box::new(ProgramExpression::Variable(length_binder.kernel_name())),
                    Box::new(ProgramExpression::value(int32(1))),
                )),
            }),
            Box::new(all_before_loadable),
        )),
    }
}

fn replace_full_external_cstr_range_with_constant_byte_count(requirement: &mut Proposition) {
    fn replace(proposition: &mut Proposition, inside_forall: bool) -> bool {
        match proposition {
            Proposition::MemoryLoadable { bytes, .. } if inside_forall => {
                *bytes = OldMachineTerm::constant(1).into();
                true
            }
            Proposition::And(left, right)
            | Proposition::Or(left, right)
            | Proposition::Implies(left, right) => {
                replace(left, inside_forall) || replace(right, inside_forall)
            }
            Proposition::Not(body) | Proposition::Exists { body, .. } => {
                replace(body, inside_forall)
            }
            Proposition::ForAll { body, .. } => replace(body, true),
            _ => false,
        }
    }
    assert!(
        replace(requirement, false),
        "the strlen requirement must contain a quantified range"
    );
}

#[test]
fn full_guarded_requirement_with_variable_argument_round_trips() {
    let memory = SymbolicMemory::new().with_block("strlen:production-bytes", 16);
    let (parameters, concrete_arguments, state) = external_symbolic_element_context(memory.clone());
    let pointer = match &concrete_arguments[0] {
        ProgramExpression::Value(literal_value)
            if let Some(pointer) = literal_value.value().pointer() =>
        {
            pointer.clone()
        }
        _ => panic!("the production-shaped argument must be a pointer"),
    };
    let arguments = vec![
        ProgramExpression::Variable(("bytes".to_string()).into()),
        concrete_arguments[1].clone(),
    ];
    let requirement_surface = full_external_guarded_range_surface();
    let requirement = relower_written_proposition(&requirement_surface, &state)
        .expect("the production-shaped strlen requirement must lower");
    let synthesized = {
        let _budget = SurfaceSynthesisScope::enter();
        synthesize_surface_proposition(
            &requirement,
            ParameterBinding::new(&parameters, &arguments),
            &state,
        )
        .expect("the guarded strlen requirement must be spellable")
    };
    assert!(matches!(synthesized, SyntaxProposition::Exists { .. }));
    let lowered = relower_written_proposition(&synthesized, &state)
        .expect("the synthesized existential must lower through the have path");
    let resolve = crate::kernel::resolve_load_variables_from_registry;
    assert!(
        crate::kernel::proof::propositions_are_alpha_equal(
            &resolve(&lowered),
            &resolve(&requirement)
        ),
        "lowered: {lowered:?}\nrequirement: {requirement:?}"
    );
    assert_eq!(
        crate::kernel::proof::proposition_identity_key(&resolve(&lowered)),
        crate::kernel::proof::proposition_identity_key(&resolve(&requirement)),
        "the variable argument must preserve canonical load identity"
    );
    assert_eq!(
        state.locals().get_native("bytes").as_deref(),
        Some(&ProgramValue::Pointer(pointer))
    );
}

#[test]
fn full_guarded_constant_byte_requirement_with_variable_argument_round_trips() {
    let memory = SymbolicMemory::new().with_block("strlen:production-constant-bytes", 16);
    let (parameters, concrete_arguments, state) = external_symbolic_element_context(memory.clone());
    let pointer = match &concrete_arguments[0] {
        ProgramExpression::Value(literal_value)
            if let Some(pointer) = literal_value.value().pointer() =>
        {
            pointer.clone()
        }
        _ => panic!("the production-shaped argument must be a pointer"),
    };
    let arguments = vec![
        ProgramExpression::Variable(("bytes".to_string()).into()),
        concrete_arguments[1].clone(),
    ];
    let requirement_surface = full_external_guarded_range_surface();
    let mut requirement = relower_written_proposition(&requirement_surface, &state)
        .expect("the production-shaped strlen requirement must lower");
    replace_full_external_cstr_range_with_constant_byte_count(&mut requirement);
    let synthesized = {
        let _budget = SurfaceSynthesisScope::enter();
        synthesize_surface_proposition(
            &requirement,
            ParameterBinding::new(&parameters, &arguments),
            &state,
        )
        .expect("the guarded constant-byte strlen requirement must be spellable")
    };
    assert!(matches!(synthesized, SyntaxProposition::Exists { .. }));
    let lowered = relower_written_proposition(&synthesized, &state)
        .expect("the synthesized existential must lower through the have path");
    let resolve = crate::kernel::resolve_load_variables_from_registry;
    assert!(
        crate::kernel::proof::propositions_are_alpha_equal(
            &resolve(&lowered),
            &resolve(&requirement)
        ),
        "lowered: {lowered:?}\nrequirement: {requirement:?}"
    );
    assert_eq!(
        crate::kernel::proof::proposition_identity_key(&resolve(&lowered)),
        crate::kernel::proof::proposition_identity_key(&resolve(&requirement)),
        "the variable argument must preserve canonical load identity"
    );
    assert_eq!(
        state.locals().get_native("bytes").as_deref(),
        Some(&ProgramValue::Pointer(pointer))
    );
}

#[test]
fn strlen_symbolic_element_range_round_trips_exactly() {
    let memory = SymbolicMemory::new().with_block("strlen:bytes", 16);
    let (parameters, arguments, state) = external_symbolic_element_context(memory.clone());
    let requirement = external_symbolic_element_requirement(memory, Variable(100_001));
    let synthesized = {
        let _budget = SurfaceSynthesisScope::enter();
        synthesize_surface_proposition(
            &requirement,
            ParameterBinding::new(&parameters, &arguments),
            &state,
        )
        .expect("strlen's reduced one-element range must be spellable")
    };
    let SyntaxProposition::Loadable { segment } = &synthesized else {
        panic!("the requirement must remain one viewability: {synthesized:?}");
    };
    assert_eq!(segment.base, ProgramExpression::Variable("bytes".into()));
    assert_eq!(segment.start, ProgramExpression::Variable("index".into()));
    assert_eq!(
        segment.end,
        ProgramExpression::Add(
            Box::new(ProgramExpression::Variable("index".into())),
            Box::new(ProgramExpression::value(int32(1))),
        )
    );
    let lowered = relower_written_proposition(&synthesized, &state)
        .expect("the synthesized range must lower through the have path");
    assert_eq!(lowered, requirement);
}

#[test]
fn strlen_symbolic_element_constant_byte_range_round_trips_exactly() {
    let memory = SymbolicMemory::new().with_block("strlen:constant-symbolic-bytes", 16);
    let (parameters, arguments, state) = external_symbolic_element_context(memory.clone());
    let requirement =
        external_symbolic_element_constant_byte_requirement(memory, Variable(100_001));
    let synthesized = {
        let _budget = SurfaceSynthesisScope::enter();
        synthesize_surface_proposition(
            &requirement,
            ParameterBinding::new(&parameters, &arguments),
            &state,
        )
        .expect("a constant one-byte symbolic range must be spellable")
    };
    let SyntaxProposition::Loadable { segment } = &synthesized else {
        panic!("the requirement must remain one viewability: {synthesized:?}");
    };
    assert_eq!(
        segment.base,
        ProgramExpression::Add(
            Box::new(ProgramExpression::Variable("bytes".into())),
            Box::new(ProgramExpression::Variable("index".into())),
        )
    );
    assert_eq!(segment.start, ProgramExpression::value(int32(0)));
    assert_eq!(segment.end, ProgramExpression::value(int32(1)));
    assert_eq!(
        relower_written_proposition(&synthesized, &state),
        Ok(requirement)
    );
}

#[test]
fn strlen_symbolic_element_range_rejects_wrong_identity() {
    let memory = SymbolicMemory::new().with_block("strlen:bytes", 16);
    let (parameters, arguments, state) = external_symbolic_element_context(memory.clone());

    let wrong_base = Proposition::MemoryLoadable {
        point: Default::default(),
        memory: memory.clone(),
        base: Address::new(
            AddressBase::ExternalArgument,
            AddressOffset::raw_add(
                AddressOffset::scaled_int32_node(OldMachineTerm::var(Variable(100_002)), 1),
                AddressOffset::scaled_int32_node(OldMachineTerm::var(Variable(100_001)), 1),
            ),
        ),
        bytes: (binary_node!(
            Int32,
            Subtract,
            binary_node!(
                Int32,
                Add,
                OldMachineTerm::var(Variable(100_001)),
                OldMachineTerm::constant(1),
            ),
            OldMachineTerm::var(Variable(100_001)),
        ))
        .into(),
        wide: false,
    };
    assert!(
        synthesize_surface_proposition(
            &wrong_base,
            ParameterBinding::new(&parameters, &arguments),
            &state
        )
        .is_none()
    );

    let wrong_index = external_symbolic_element_requirement(memory.clone(), Variable(100_002));
    assert!(
        synthesize_surface_proposition(
            &wrong_index,
            ParameterBinding::new(&parameters, &arguments),
            &state
        )
        .is_none(),
        "an index with no source binding must not be inferred from the ambient state"
    );

    let wrong_width = {
        let mut requirement =
            external_symbolic_element_requirement(memory.clone(), Variable(100_001));
        let Proposition::MemoryLoadable { base, .. } = &mut requirement else {
            unreachable!();
        };
        base.set_offset(AddressOffset::raw_add(
            AddressOffset::scaled_int32_node(OldMachineTerm::var(Variable(100_000)), 2),
            AddressOffset::scaled_int32_node(OldMachineTerm::var(Variable(100_001)), 2),
        ));
        requirement
    };
    assert!(
        synthesize_surface_proposition(
            &wrong_width,
            ParameterBinding::new(&parameters, &arguments),
            &state
        )
        .is_none(),
        "the element width must be the declared one-byte parameter width"
    );

    let ambient_only = external_symbolic_element_requirement(memory, Variable(100_001));
    assert!(
        synthesize_surface_proposition(&ambient_only, ParameterBinding::default(), &state)
            .is_none(),
        "a local pointer must not substitute for the producer's external parameter"
    );
}

#[test]
fn strlen_constant_element_range_falls_back_to_general_synthesis() {
    let memory = SymbolicMemory::new().with_block("strlen:constant-bytes", 16);
    let (parameters, arguments, state) = external_symbolic_element_context(memory.clone());
    let requirement =
        external_symbolic_element_requirement_term(memory, OldMachineTerm::constant(3));
    let synthesized = synthesize_surface_proposition(
        &requirement,
        ParameterBinding::new(&parameters, &arguments),
        &state,
    )
    .expect("a constant reduced element must retain the historical range fallback");
    let SyntaxProposition::Loadable { segment } = &synthesized else {
        panic!("the requirement must remain one viewability: {synthesized:?}");
    };
    assert_eq!(segment.base, ProgramExpression::Variable("bytes".into()));
    assert_eq!(segment.start, ProgramExpression::value(int32(3)));
    assert_eq!(segment.end, ProgramExpression::value(int32(4)));
    let lowered = relower_written_proposition(&synthesized, &state)
        .expect("the historical fallback must still lower the constant range");
    let Proposition::MemoryLoadable { base, bytes, .. } = lowered else {
        panic!("the lowered fallback must remain one viewability");
    };
    assert_eq!(bytes.old_form(), &OldMachineTerm::constant(1));
    assert_eq!(
        base.offset,
        AddressOffset::raw_add(
            AddressOffset::scaled_int32_node(OldMachineTerm::var(Variable(100_000)), 1),
            AddressOffset::constant(3)
        )
    );
}

#[test]
fn strlen_zero_based_element_range_round_trips_exactly() {
    let memory = SymbolicMemory::new().with_block("strlen:zero-based-bytes", 16);
    let (parameters, mut arguments, state) = external_symbolic_element_context(memory.clone());
    let pointer = ProgramValue::typed_pointer(
        Address::new(AddressBase::ExternalArgument, AddressOffset::constant(0)),
        ProgramType::UInt8Pointer,
    );
    arguments[0] = ProgramExpression::value(pointer.clone());
    let state = state.with_local("bytes", pointer);
    let mut requirement = external_symbolic_element_requirement(memory, Variable(100_001));
    let Proposition::MemoryLoadable { base, .. } = &mut requirement else {
        unreachable!();
    };
    base.set_offset(AddressOffset::scaled_int32_node(
        OldMachineTerm::var(Variable(100_001)),
        1,
    ));
    let synthesized = synthesize_surface_proposition(
        &requirement,
        ParameterBinding::new(&parameters, &arguments),
        &state,
    )
    .expect("the canonical zero-based strlen element must be spellable");
    let SyntaxProposition::Loadable { segment } = &synthesized else {
        panic!("the requirement must remain one viewability: {synthesized:?}");
    };
    assert_eq!(segment.base, ProgramExpression::Variable("bytes".into()));
    assert_eq!(segment.start, ProgramExpression::Variable("index".into()));
    assert_eq!(
        segment.end,
        ProgramExpression::Add(
            Box::new(ProgramExpression::Variable("index".into())),
            Box::new(ProgramExpression::value(int32(1))),
        )
    );
    assert_eq!(
        relower_written_proposition(&synthesized, &state),
        Ok(requirement)
    );
}

#[test]
fn non_external_named_range_still_uses_general_synthesis() {
    let memory = SymbolicMemory::new().with_block("local:elements", 8);
    let pointer = ProgramValue::typed_pointer(
        Address::new(
            AddressBase::Concrete("local:elements".into()),
            AddressOffset::constant(0),
        ),
        ProgramType::UInt8Pointer,
    );
    let start = crate::kernel::test_terms::int32_variable_value(100_001);
    let state = ExecutionState::new()
        .with_memory(memory.clone())
        .with_local("elements", pointer)
        .with_local("start", start);
    let requirement = Proposition::MemoryLoadable {
        point: Default::default(),
        memory,
        base: Address::new(
            AddressBase::Concrete("local:elements".into()),
            AddressOffset::scaled_int32_node(OldMachineTerm::var(Variable(100_001)), 1),
        ),
        bytes: (binary_node!(
            Int32,
            Subtract,
            binary_node!(
                Int32,
                Add,
                OldMachineTerm::var(Variable(100_001)),
                OldMachineTerm::constant(1),
            ),
            OldMachineTerm::var(Variable(100_001)),
        ))
        .into(),
        wide: false,
    };
    let synthesized =
        synthesize_surface_proposition(&requirement, ParameterBinding::default(), &state)
            .expect("the general named-range path must remain available for local pointers");
    let SyntaxProposition::Loadable { segment } = &synthesized else {
        panic!("the requirement should remain one viewability: {synthesized:?}");
    };
    assert_eq!(segment.base, ProgramExpression::Variable("elements".into()));
    assert_eq!(segment.start, ProgramExpression::Variable("start".into()));
    assert_eq!(
        segment.end,
        ProgramExpression::Add(
            Box::new(ProgramExpression::Variable("start".into())),
            Box::new(ProgramExpression::value(int32(1))),
        )
    );
    let lowered = relower_written_proposition(&synthesized, &state)
        .expect("the local named range must lower through the existing path");
    assert_eq!(lowered, requirement);
}

#[test]
fn named_range_raises_a_retained_compound_constant_as_its_written_start() {
    let _session = crate::kernel::VerificationSession::enter();
    let origin = Address::new("shifted-range".into(), AddressOffset::constant(8));
    let pointer = ProgramValue::typed_pointer(origin.clone(), ProgramType::UInt8Pointer);
    let state = ExecutionState::new().with_local("p", pointer);
    let word = MachineIntegerType::Int32;
    let start = KernelTerm::machine_binary_shared(
        word,
        MachineBinaryOp::Add,
        [KernelTerm::int32_literal(1), KernelTerm::int32_literal(2)],
    );
    let index = MachineOperandView::Shared(&start).retain(word);
    let offset = AddressOffset::int32_scaled(index, 1);
    let base = origin.with_offset(AddressOffset::raw_add(origin.offset.clone(), offset));
    let width = OldMachineTerm::constant(2);
    let exports = crate::kernel::KernelTermExport::machine_export_count();
    let raised = synthesize_named_range_loadable_segment(
        &base,
        MachineOperandView::Old(&width),
        ParameterBinding::default(),
        &state,
        &BTreeMap::new(),
    )
    .expect("named range from a closed compound start");
    let SyntaxProposition::Loadable { segment } = &raised else {
        panic!("loadable range");
    };
    let literal = |bits| ProgramExpression::value(int32(bits));
    let add = |left, right| ProgramExpression::Add(Box::new(left), Box::new(right));
    let written_start = add(literal(1), literal(2));
    assert_eq!(segment.base, ProgramExpression::Variable("p".into()));
    assert_eq!(segment.start, written_start);
    assert_eq!(segment.end, add(written_start, literal(2)));
    assert_eq!(
        crate::kernel::KernelTermExport::machine_export_count(),
        exports
    );
    assert!(!start.has_cached_native_argument());
    assert!(!start.has_cached_machine_leaf());
    let lowered = relower_written_proposition(&raised, &state).expect("the raised range lowers");
    let Proposition::MemoryLoadable { base, bytes, .. } = lowered else {
        panic!("memory loadability");
    };
    assert_eq!(base.base, origin.base);
    assert_eq!(
        base.shared_element_index_from_base_with_width(&origin, 1)
            .and_then(|index| index.operand_view().word32_constant()),
        Some(3)
    );
    assert_eq!(bytes.operand_view().word32_constant(), Some(2));
}

#[test]
fn saved_footprint_index_raises_the_selected_read_without_export() {
    use crate::kernel::{KernelTermExport, StoredMachineTerm, VerificationSession};

    let _session = VerificationSession::enter();
    let cell = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(0));
    let pointer = ProgramValue::typed_pointer(cell.clone(), ProgramType::Int32Pointer);
    let entry = ExecutionState::new()
        .with_local("index_cell", pointer)
        .begin_function_entry_memory();
    let before = local_read_test_store(&entry, &cell, ProgramType::Int32, 7);
    let current = local_read_test_store(&before, &cell, ProgramType::Int32, 9);
    let mut points = RecordedStates::new();
    points.insert(
        ProgramPointSelector::test_entry("before_write".into()),
        before.clone(),
    );
    let _points = SynthesisRecordedPointsScope::enter(&points);

    let read = StoredMachineTerm::read_at(&before, &cell, MachineIntegerType::Int32);
    let base = Address::symbolic(Variable(1_090_001)).with_offset(AddressOffset::constant(12));
    let displacement =
        AddressOffset::int32_scaled(read.operand_view().retain(MachineIntegerType::Int32), 4);
    let write = base.with_offset(AddressOffset::raw_add(base.offset.clone(), displacement));
    let exports = KernelTermExport::machine_export_count();
    let index = write
        .shared_element_index_from_base_with_width(&base, 4)
        .unwrap();
    let binding = ParameterBinding::default();
    let raised =
        synthesize_surface_machine_operand_expression(index.operand_view(), binding, &current)
            .expect("a saved footprint's selected index");
    let text =
        crate::surface::diagnostics::describe_click_proposition(&SyntaxProposition::Comparison {
            left: raised.clone(),
            operator: ComparisonOperator::Equal,
            right: SyntaxTerm::IntegerLiteral("0".into()),
        });
    assert!(text.contains("before_write"), "{text}");
    assert_eq!(KernelTermExport::machine_export_count(), exports);
    assert!(!read.root().unwrap().has_cached_machine_leaf());
    assert!(
        write
            .shared_element_index_from_base_with_width(&base, 8)
            .is_none()
    );

    let written = write.element_index_from_base_with_width(&base, 4).unwrap();
    assert_eq!(
        synthesize_surface_machine_expression(&written, binding, &current),
        Some(raised)
    );
}

#[test]
fn strlen_quantified_element_range_requirement_round_trips() {
    let memory = SymbolicMemory::new().with_block("strlen:quantified-bytes", 16);
    let (parameters, arguments, state) = external_symbolic_element_context(memory.clone());
    let binder = Variable(100_002);
    let requirement = crate::kernel::quantifiers::test_forall(
        Default::default(),
        binder,
        Sort::ProgramInt32,
        Proposition::Implies(
            Box::new(Proposition::And(
                Box::new(Proposition::condition_is(
                    raw_machine_comparison(
                        MachineIntegerType::Int32,
                        CompareRelation::GreaterEqual,
                        &OldMachineTerm::var(binder),
                        &OldMachineTerm::constant(0),
                    ),
                    true,
                )),
                Box::new(Proposition::condition_is(
                    raw_machine_comparison(
                        MachineIntegerType::Int32,
                        CompareRelation::LessThan,
                        &OldMachineTerm::var(binder),
                        &OldMachineTerm::var(Variable(100_001)),
                    ),
                    true,
                )),
            )),
            Box::new(external_symbolic_element_requirement(memory, binder)),
        ),
    );
    let synthesized = {
        let _budget = SurfaceSynthesisScope::enter();
        synthesize_surface_proposition(
            &requirement,
            ParameterBinding::new(&parameters, &arguments),
            &state,
        )
        .expect("strlen's quantified one-element range must be spellable")
    };
    let lowered = relower_written_proposition(&synthesized, &state)
        .expect("the quantified range must lower through the have path");
    assert!(
        crate::kernel::proof::propositions_are_alpha_equal(&lowered, &requirement),
        "quantified strlen spelling changed its proposition:\n  lowered: {lowered:?}\n  requirement: {requirement:?}"
    );
}

fn external_element_range_context(
    parameter_type: crate::languages::interface::InterfaceType,
    pointer_type: ProgramType,
    width: u32,
) -> (
    Vec<crate::languages::interface::ImportedParameter>,
    Vec<ProgramExpression>,
    ExecutionState,
) {
    let pointer = Address::new(
        AddressBase::ExternalArgument,
        AddressOffset::scaled_int32_node(OldMachineTerm::var(Variable(100_000)), i64::from(width)),
    );
    let pointer = ProgramValue::typed_pointer(pointer, pointer_type);
    let parameters = vec![crate::languages::interface::ImportedParameter::new(
        parameter_type,
        "elements".to_string(),
        None,
    )]
    .into_iter()
    .chain([
        crate::languages::interface::ImportedParameter::new(
            InterfaceType::Int32,
            "start".to_string(),
            None,
        ),
        crate::languages::interface::ImportedParameter::new(
            InterfaceType::Int32,
            "end".to_string(),
            None,
        ),
    ])
    .collect();
    let arguments = vec![
        ProgramExpression::value(pointer.clone()),
        ProgramExpression::value(crate::kernel::test_terms::int32_variable_value(100_001)),
        ProgramExpression::value(crate::kernel::test_terms::int32_variable_value(100_002)),
    ];
    let state = ExecutionState::new()
        .with_local("elements", pointer)
        .with_local(
            "start",
            crate::kernel::test_terms::int32_variable_value(100_001),
        )
        .with_local(
            "end",
            crate::kernel::test_terms::int32_variable_value(100_002),
        );
    (parameters, arguments, state)
}

fn external_element_range_requirement(
    width: u32,
    start: OldMachineTerm,
    end: OldMachineTerm,
) -> Proposition {
    Proposition::MemoryLoadable {
        point: Default::default(),
        memory: SymbolicMemory::new(),
        base: Address::new(
            AddressBase::ExternalArgument,
            AddressOffset::raw_add(
                AddressOffset::scaled_int32_node(
                    OldMachineTerm::var(Variable(100_000)),
                    i64::from(width),
                ),
                AddressOffset::scaled_int32_node(start.clone(), i64::from(width)),
            ),
        ),
        bytes: (binary_node!(
            Int32,
            Multiply,
            binary_node!(Int32, Subtract, end, start),
            OldMachineTerm::constant(width),
        ))
        .into(),
        wide: false,
    }
}

/// A `loadable` range over an external argument is spelled as the
/// `loadable(p[a..b])` range form over the caller's own pointer name, and
/// that spelling lowers back to exactly the requirement.
///
/// The zero-based form cannot state this one: folding the start index into
/// the base loses the written ends, and the byte count `(k + 1) - k` the
/// requirement carries is not the `1` a zero-based range re-lowers to.
///
/// Re-lowering allocates its own quantifier variable, as any fresh `have`
/// does, so the goal is compared under the binder that lowering chose. Every
/// other part of the proposition, including the unfolded byte count, must be
/// identical.
#[test]
fn external_argument_range_loadability_round_trips_through_the_range_form() {
    let (parameters, arguments, state) = external_byte_range_caller();
    let length = OldMachineTerm::var(Variable(1));
    let requirement = external_byte_range_requirement(Variable(3_100_000), &length);
    let spelled = {
        let _budget = SurfaceSynthesisScope::enter();
        synthesize_surface_proposition(
            &requirement,
            ParameterBinding::new(&parameters, &arguments),
            &state,
        )
        .expect("a range over an external argument must be spellable")
    };

    // The spelling is the written range form over the parameter's own name,
    // not a zero-based range over a displaced base.
    let SyntaxProposition::ForAll { body, .. } = &spelled else {
        panic!("the requirement is one universal: {spelled:?}");
    };
    let SyntaxProposition::Implies(_, consequent) = body.as_ref() else {
        panic!("the universal's body is one implication: {spelled:?}");
    };
    let SyntaxProposition::Loadable { segment } = consequent.as_ref() else {
        panic!("the consequent is one viewability: {spelled:?}");
    };
    assert_eq!(segment.base, ProgramExpression::Variable("bytes".into()));
    assert_ne!(segment.start, ProgramExpression::value(int32(0)));

    let lowered = relower_written_proposition(&spelled, &state)
        .expect("the synthesized range lowers at the calling state");
    let Proposition::ForAll { var, .. } = &lowered else {
        panic!("re-lowering keeps the universal: {lowered:?}");
    };
    assert_eq!(lowered, external_byte_range_requirement(**var, &length));
}

#[test]
fn quantified_loadability_uses_saved_state() {
    let (parameters, arguments, retained_state) = external_byte_range_caller();
    let length = OldMachineTerm::var(Variable(1));
    let requirement = external_byte_range_requirement(Variable(3_100_000), &length);
    let post = retained_state.clone().with_memory(
        retained_state
            .memory()
            .clone()
            .with_block("later-unrelated-write", 1),
    );
    let selector = ProgramPointSelector::test_entry("quantified_viewability_head".into());
    let spelled = synthesize_surface_proposition_at_entry_post_and_state(
        &requirement,
        ParameterBinding::new(&parameters, &arguments),
        &post,
        &post,
        Some((&retained_state, &selector)),
    )
    .expect("the quantified loadability goal must retain its saved state");

    let SyntaxProposition::ForAll { body, .. } = &spelled else {
        panic!("the saved requirement is one universal: {spelled:?}");
    };
    let SyntaxProposition::Implies(_, consequent) = body.as_ref() else {
        panic!("the saved universal has one guarded body: {spelled:?}");
    };
    assert!(
        matches!(
            consequent.as_ref(),
            SyntaxProposition::At {
                selector: actual,
                proposition,
            } if actual == &selector
                && matches!(proposition.as_ref(), SyntaxProposition::Loadable { .. })
        ),
        "the loadability leaf must be read at the saved loop state: {spelled:?}"
    );

    let mut retained_states = RecordedStates::new();
    retained_states.insert(selector, retained_state);
    let lowered = relower_written_proposition_with_states(&spelled, &post, &post, &retained_states)
        .expect("the saved quantified spelling must lower at the later state");
    assert_eq!(
        crate::kernel::proof::proposition_identity_key(&lowered),
        crate::kernel::proof::proposition_identity_key(&requirement),
    );
}

#[test]
fn named_element_ranges_preserve_nonzero_starts_and_folded_byte_counts() {
    for (parameter_type, pointer_type, width, spelling) in [
        (
            crate::languages::interface::InterfaceType::UInt16Pointer,
            ProgramType::UInt16Pointer,
            2,
            "uint16",
        ),
        (
            crate::languages::interface::InterfaceType::Int32Pointer,
            ProgramType::Int32Pointer,
            4,
            "int32",
        ),
    ] {
        let (parameters, arguments, state) =
            external_element_range_context(parameter_type, pointer_type, width);
        let requirement = external_element_range_requirement(
            width,
            OldMachineTerm::var(Variable(100_001)),
            OldMachineTerm::var(Variable(100_002)),
        );
        let synthesized = {
            let _budget = SurfaceSynthesisScope::enter();
            synthesize_surface_proposition(
                &requirement,
                ParameterBinding::new(&parameters, &arguments),
                &state,
            )
            .expect("a named element range must be spellable")
        };
        // A rewritten byte count has the same endpoints, with no written
        // native expression available at the root.
        let mut rewritten = requirement.clone();
        let Proposition::MemoryLoadable { bytes, .. } = &mut rewritten else {
            unreachable!()
        };
        let format = MachineIntegerType::Int32;
        let variable = |id| {
            crate::kernel::KernelTerm::variable(
                crate::kernel::KernelType::Program(ProgramType::Int32),
                Variable(id),
            )
        };
        let difference = crate::kernel::KernelTerm::machine_binary_shared(
            format,
            MachineBinaryOp::Subtract,
            [variable(100_002), variable(100_001)],
        );
        let count = crate::kernel::KernelTerm::machine_binary_shared(
            format,
            MachineBinaryOp::Multiply,
            [difference, crate::kernel::KernelTerm::int32_literal(width)],
        );
        *bytes = crate::kernel::StoredMachineTerm::from_root(count.clone()).unwrap();
        let exports = crate::kernel::KernelTermExport::machine_export_count();
        let raised = synthesize_surface_proposition(
            &rewritten,
            ParameterBinding::new(&parameters, &arguments),
            &state,
        )
        .unwrap();
        assert_eq!(
            crate::kernel::KernelTermExport::machine_export_count(),
            exports
        );
        assert!(!count.has_cached_machine_leaf());
        assert_eq!(raised, synthesized);
        let SyntaxProposition::Loadable { segment } = &synthesized else {
            panic!("the requirement should synthesize as one viewable range: {synthesized:?}");
        };
        assert_eq!(segment.base, ProgramExpression::Variable("elements".into()));
        assert_eq!(segment.start, ProgramExpression::Variable("start".into()));
        assert_eq!(segment.end, ProgramExpression::Variable("end".into()));

        let source = format!(
            "int32 range_{width}({spelling}* elements, int32 start, int32 end) {{ requires viewable(elements[start..end]); ensures result == 0; }}"
        );
        let parsed = crate::surface::parse(&source).expect("the range spelling must parse");
        let Requirement::LoadableSegment { segment } = &parsed.function_blocks()[0].requires()[0]
        else {
            panic!("the parsed requirement should remain a viewable range");
        };
        assert_eq!(
            synthesized,
            SyntaxProposition::Loadable {
                segment: segment.clone(),
            }
        );
        let lowered = relower_written_proposition(&synthesized, &state)
            .expect("the parsed range spelling must re-lower");
        assert_eq!(lowered, requirement);
    }

    let (parameters, arguments, state) =
        external_element_range_context(InterfaceType::Int32Pointer, ProgramType::Int32Pointer, 4);
    let requirement = external_element_range_requirement(
        4,
        OldMachineTerm::constant(3),
        OldMachineTerm::constant(8),
    );
    let synthesized = {
        let _budget = SurfaceSynthesisScope::enter();
        synthesize_surface_proposition(
            &requirement,
            ParameterBinding::new(&parameters, &arguments),
            &state,
        )
        .expect("a folded byte count must retain its nonzero named range")
    };
    let SyntaxProposition::Loadable { segment } = &synthesized else {
        panic!("the folded requirement should synthesize as one range");
    };
    assert_eq!(segment.base, ProgramExpression::Variable("elements".into()));
    assert_eq!(segment.start, ProgramExpression::value(int32(3)));
    assert_eq!(segment.end, ProgramExpression::value(int32(8)));
    let Proposition::MemoryLoadable { base, bytes, .. } =
        relower_written_proposition(&synthesized, &state)
            .expect("the folded named range must re-lower")
    else {
        panic!("the folded range must remain a memory-viewability requirement");
    };
    assert_eq!(bytes.old_form(), &OldMachineTerm::constant(20));
    assert_eq!(
        base.offset,
        AddressOffset::raw_add(
            AddressOffset::scaled_int32_node(OldMachineTerm::var(Variable(100_000)), 4),
            AddressOffset::constant(12)
        )
    );
}

#[test]
fn named_element_range_does_not_infer_start_from_an_unrelated_index() {
    let (parameters, arguments, state) = external_element_range_context(
        crate::languages::interface::InterfaceType::Int32Pointer,
        ProgramType::Int32Pointer,
        4,
    );
    let mut requirement = external_element_range_requirement(
        4,
        OldMachineTerm::var(Variable(100_001)),
        OldMachineTerm::var(Variable(100_002)),
    );
    let Proposition::MemoryLoadable { base, .. } = &mut requirement else {
        unreachable!();
    };
    base.set_offset(AddressOffset::raw_add(
        AddressOffset::scaled_int32_node(OldMachineTerm::var(Variable(100_000)), 4),
        AddressOffset::scaled_int32_node(OldMachineTerm::var(Variable(100_003)), 4),
    ));
    let _budget = SurfaceSynthesisScope::enter();
    let synthesized = synthesize_surface_proposition(
        &requirement,
        ParameterBinding::new(&parameters, &arguments),
        &state,
    );
    assert!(
        synthesized.is_none(),
        "a range start must come from the named pointer's exact offset, not an unrelated index: {synthesized:?}"
    );
}

/// `forall_loadable_range` calls `need_cells`, whose precondition ranges
/// over every in-range byte of the caller's own external-argument pointer.
#[test]
fn forall_loadable_range_call_requirement_is_spellable() {
    let (parameters, arguments, state) = external_byte_range_caller();
    let length = OldMachineTerm::var(Variable(1));
    let requirement = external_byte_range_requirement(Variable(3_100_000), &length);
    let _budget = SurfaceSynthesisScope::enter();
    assert!(
        synthesize_surface_proposition(
            &requirement,
            ParameterBinding::new(&parameters, &arguments),
            &state
        )
        .is_some(),
        "the call requirement must be spellable"
    );
}

/// `exists_loadable_range` calls `need_cells`, whose precondition wraps the
/// same range in an existential over the length. The witness name and the
/// binder identities a fresh lowering allocates are its own, so only
/// raise-lower principle is asserted here; the range shape itself round-trips in the
/// universal test above.
#[test]
fn exists_loadable_range_call_requirement_is_spellable() {
    let (parameters, arguments, state) = external_byte_range_caller();
    let witness = Variable(3_100_000);
    let requirement = crate::kernel::quantifiers::test_exists(
        "len".to_string(),
        witness,
        Sort::ProgramInt32,
        external_byte_range_requirement(Variable(3_100_001), &OldMachineTerm::var(witness)),
    );
    let _budget = SurfaceSynthesisScope::enter();
    let spelled = synthesize_surface_proposition(
        &requirement,
        ParameterBinding::new(&parameters, &arguments),
        &state,
    )
    .expect("the call requirement must be spellable");
    assert!(
        matches!(spelled, SyntaxProposition::Exists { .. }),
        "the existential is spelled as one: {spelled:?}"
    );
}

#[test]
fn machine_call_observation_raises_its_mixed_arguments_without_native_output() {
    use crate::kernel::{IntegerTerm, KernelTerm, PureFunctionArgument, SharedMachineIntegerTerm};

    let _session = crate::kernel::VerificationSession::enter();
    let _scope = SurfaceSynthesisScope::enter();
    let format = MachineIntegerType::UInt32;
    let name = "observed_call";
    let state = ExecutionState::new();
    let bound = BTreeMap::new();
    let arguments = vec![
        PureFunctionArgument::Integer(IntegerTerm::constant_i64(17).into()),
        PureFunctionArgument::Value(ProgramValue::UInt32(
            crate::kernel::RetainedUInt32::from_written_word(OldMachineTerm::uint32_constant(8)),
        )),
        PureFunctionArgument::Value(int32(3)),
    ];
    let expected = synthesize_surface_call(
        name,
        &arguments,
        ParameterBinding::default(),
        &state,
        &bound,
    )
    .unwrap();
    let observation = SharedMachineIntegerTerm::intern(
        format,
        OldMachineTerm::ClickFunctionApplication {
            name: name.into(),
            arguments,
            declared: crate::kernel::DeclaredResultType::int32(),
        },
    );
    let application = observation.captured_machine_application().unwrap().clone();
    assert!(!application.has_native_call_output());
    let root = KernelTerm::machine_observation_leaf(format, observation);
    let raised = raise_kernel_term(&root, ParameterBinding::default(), &state, &bound).unwrap();
    assert_eq!(raised, expected);
    assert!(!application.has_native_call_output());

    let text = diagnostics::describe_contract_expression(&raised);
    let source = format!(
        "function observed_call(i: Integer, u: uint32, s: int32) -> uint32 {{ u }} \
         function probe() -> uint32 {{ {text} }}"
    );
    let parsed = parser::parse(&source).unwrap();
    let definitions = parsed.click_function_definitions();
    let expression = definitions.last().unwrap().body().unwrap();
    let spec = crate::surface::lowering::elaborate_fixed_state_expression(
        expression,
        BTreeMap::new(),
        &state,
        None,
        ProgramValueBindings::default(),
        ProgramValueBindings::default(),
        None,
        &RecordedStates::new(),
        SpecDefinitions::new(
            &PredicateEnvironment::new(&[]),
            &ClickFunctionEnvironment::new(definitions),
        ),
        BTreeSet::new(),
        BTreeMap::new(),
    )
    .unwrap();
    let (restored, _) = crate::kernel::evaluate_checked_resource_value(
        &state,
        &spec,
        Some(&state),
        &PureFactContext::new(),
    )
    .unwrap();
    assert_eq!(restored.program_type(), format.program_type());
    let restored = raise_kernel_term(
        restored.shared().expect("mixed call producer"),
        ParameterBinding::default(),
        &state,
        &bound,
    )
    .unwrap();
    // Lowering a program-valued call can carry the return conversion as a
    // separate node. The restored call within it is the written producer.
    let restored_call = match restored {
        SyntaxTerm::CUnary { operand, .. } => *operand,
        call => call,
    };
    assert_eq!(restored_call, raised);
    assert!(!application.has_native_call_output());
}

#[test]
fn mixed_calls_raise_boxed_word_arguments_without_export() {
    use crate::kernel::{
        IntegerTerm, KernelTerm, KernelTermExport, KernelTermImport, MachineOperandView,
        PureFunctionArgument, SharedMachineIntegerTerm,
    };

    let _session = crate::kernel::VerificationSession::enter();
    let _scope = SurfaceSynthesisScope::enter();
    let variable = Variable(1_017_201);
    let word = OldMachineTerm::PureFunctionApplication {
        name: "boxed_word".into(),
        arguments: vec![OldMachineTerm::PureFunctionApplication {
            name: "nested_word".into(),
            arguments: vec![OldMachineTerm::var(variable)],
        }],
    };
    let arguments = vec![
        PureFunctionArgument::Integer(IntegerTerm::constant_i64(17).into()),
        PureFunctionArgument::Value(crate::kernel::int32(word)),
    ];
    let format = MachineIntegerType::UInt32;
    let word = OldMachineTerm::ClickFunctionApplication {
        name: "observed_mixed".into(),
        arguments,
        declared: crate::kernel::DeclaredResultType::int32(),
    };
    let observation = SharedMachineIntegerTerm::intern(format, word.clone());
    let application = observation.captured_machine_application().unwrap().clone();
    let root = KernelTerm::machine_observation_leaf(format, observation);
    let state = ExecutionState::new();
    let bound = BTreeMap::from([(variable, SurfaceBinder::from("x"))]);
    let exports = KernelTermExport::machine_export_count();
    let raised = raise_kernel_term(&root, ParameterBinding::default(), &state, &bound).unwrap();
    let SyntaxTerm::Call { name, arguments } = &raised else {
        panic!("mixed application");
    };
    assert_eq!(name, "observed_mixed");
    let [
        SyntaxTerm::IntegerLiteral(integer),
        SyntaxTerm::Call { name, arguments },
    ] = arguments.as_slice()
    else {
        panic!("Integer and boxed word arguments");
    };
    assert_eq!(integer, "17");
    assert_eq!(name, "boxed_word");
    let [SyntaxTerm::Call { name, arguments }] = arguments.as_slice() else {
        panic!("nested unsized call");
    };
    assert_eq!(name, "nested_word");
    assert!(
        matches!(&arguments[..], [SyntaxTerm::ProgramExpression(ProgramExpression::Variable(variable))] if variable == &"x".into())
    );
    assert!(!application.has_native_call_output());
    let producer = application.retained_compound_machine_argument(1).unwrap();
    assert!(!producer.node().written_call_has_native_output());

    let wrapper = OldMachineTerm::PureFunctionApplication {
        name: "wrapper".into(),
        arguments: vec![word],
    };
    let wrapped = KernelTermImport::default().machine(format, &wrapper);
    let raised_wrapper =
        raise_kernel_term(&wrapped, ParameterBinding::default(), &state, &bound).unwrap();
    assert_eq!(
        raised_wrapper,
        SyntaxTerm::Call {
            name: "wrapper".into(),
            arguments: vec![raised]
        }
    );
    let (_, slots) = MachineOperandView::Shared(&wrapped).word_call().unwrap();
    let mixed = slots.retained_untyped_mixed_call(0).unwrap();
    let producer = mixed.argument(1, &mut KernelTermImport::default());
    assert!(!producer.node().written_call_has_native_output());
    assert!(!mixed.has_native_output());
    assert!(!wrapped.node().written_call_has_native_output());
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}

#[test]
fn function_call_synthesis_scales_with_named_arguments() {
    let state = ExecutionState::new();
    let mut previous = None;
    for size in [16, 32, 64, 128] {
        let values = vec![crate::kernel::PureFunctionArgument::Value(int32(7)); size];
        let _scope = SurfaceSynthesisScope::enter();
        let call = synthesize_surface_call(
            "selected",
            &values,
            ParameterBinding::default(),
            &state,
            &BTreeMap::new(),
        )
        .unwrap();
        assert!(matches!(call, SyntaxTerm::Call { arguments, .. } if arguments.len() == size));
        let work = SURFACE_SYNTHESIS_BUDGET.with(|budget| {
            SURFACE_SYNTHESIS_WORK_LIMIT - budget.borrow().as_ref().unwrap().remaining_work
        });
        assert!(work >= size);
        if let Some(previous) = previous {
            assert!(work <= previous * 3);
        }
        previous = Some(work);
    }
}

#[test]
fn function_array_synthesis_requires_the_exact_named_state() {
    let pointer = ProgramValue::pointer(Address::new(
        AddressBase::Concrete("array".into()),
        AddressOffset::constant(0),
    ));
    let entry = ExecutionState::new().with_local("p", pointer.clone());
    let post = entry
        .clone()
        .with_memory(SymbolicMemory::new().with_block("other", 4));
    let values = [crate::kernel::PureFunctionArgument::ArrayRef {
        point: Some(crate::kernel::ProgramPoint::detached(
            &crate::kernel::intern_memory(entry.memory().clone()),
        )),
        pointer,
        element_type: ProgramType::Int32,
    }];
    let bindings = BTreeMap::<Variable, SurfaceBinder>::new();
    // An unnamed historical memory cannot be silently printed as current.
    assert!(
        synthesize_surface_call(
            "selected",
            &values,
            ParameterBinding::default(),
            &post,
            &bindings
        )
        .is_none()
    );
    let _entry =
        SynthesisEntryScope(SYNTHESIS_ENTRY_STATE.with(|slot| slot.replace(Some(entry.clone()))));
    let call = synthesize_surface_call(
        "selected",
        &values,
        ParameterBinding::default(),
        &post,
        &bindings,
    )
    .unwrap();
    assert!(
        matches!(&call, SyntaxTerm::Call { arguments, .. } if matches!(arguments.as_slice(), [SyntaxTerm::Old(_)]))
    );
    // An unresolved historical pointer re-enters entry-state synthesis. The
    // entry slot must be free for that nested scope to clear and restore it.
    let unnamed = [crate::kernel::PureFunctionArgument::ArrayRef {
        point: Some(crate::kernel::ProgramPoint::of_memory(entry.memory())),
        pointer: ProgramValue::pointer(Address::symbolic(Variable(9_830_001))),
        element_type: ProgramType::Int32,
    }];
    assert!(
        synthesize_surface_call(
            "selected",
            &unnamed,
            ParameterBinding::default(),
            &post,
            &bindings,
        )
        .is_none()
    );
    assert_eq!(
        synthesize_surface_call(
            "selected",
            &values,
            ParameterBinding::default(),
            &post,
            &bindings,
        ),
        Some(call)
    );
}

#[test]
fn function_array_argument_keeps_its_recorded_memory_after_other_writes() {
    let _session = crate::kernel::VerificationSession::enter();
    let pointer = ProgramValue::pointer(Address::symbolic(Variable(981_300)));
    let historical = ExecutionState::new()
        .with_local("p", pointer.clone())
        .with_memory(SymbolicMemory::new().with_block("historical-array", 4));
    let current = historical
        .clone()
        .with_memory(historical.memory().clone().with_block("later-write", 4));
    let values = [crate::kernel::PureFunctionArgument::ArrayRef {
        point: Some(crate::kernel::ProgramPoint::of_memory(historical.memory())),
        pointer,
        element_type: ProgramType::Int32,
    }];
    let selector = ProgramPointSelector::from(ProgramPointRef {
        region: CodeRegionRef::Region(0),
        kind: ProgramPointKind::Exit,
    });
    let mut points = RecordedStates::new();
    points.insert(selector.clone(), historical);
    let _points = SynthesisRecordedPointsScope::enter(&points);
    let _entry =
        SynthesisEntryScope(SYNTHESIS_ENTRY_STATE.with(|slot| slot.replace(Some(current.clone()))));
    let call = synthesize_surface_call(
        "selected",
        &values,
        ParameterBinding::default(),
        &current,
        &BTreeMap::new(),
    )
    .expect("an explicitly recorded memory has a source selector");
    let SyntaxTerm::Call { arguments, .. } = call else {
        panic!("call")
    };
    assert!(
        matches!(&arguments[0], SyntaxTerm::At { selector: selected, expression }
        if *selected == selector && matches!(expression.as_ref(), SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name)) if name.is_named("p")))
    );
}

#[test]
fn nested_propositions_synthesize_with_small_frames_and_linear_work() {
    std::thread::Builder::new()
        .name("small-stack-proposition-synthesis".into())
        .stack_size(1024 * 1024)
        .spawn(|| {
            let state = ExecutionState::new();
            let atom = || {
                Proposition::condition_is(
                    raw_machine_comparison(
                        MachineIntegerType::Int32,
                        CompareRelation::Equal,
                        &OldMachineTerm::constant(7),
                        &OldMachineTerm::constant(7),
                    ),
                    true,
                )
            };
            let samples = [4, 8, 16, 32].map(|depth| {
                let mut proposition = atom();
                for level in 0..depth {
                    let left = Box::new(atom());
                    let right = Box::new(proposition);
                    proposition = match level % 3 {
                        0 => Proposition::And(left, right),
                        1 => Proposition::Or(left, right),
                        _ => Proposition::Implies(left, right),
                    };
                }
                let _scope = SurfaceSynthesisScope::enter();
                let surface = synthesize_surface_proposition_with_bound_variables(
                    &proposition,
                    ParameterBinding::default(),
                    &state,
                    &BTreeMap::new(),
                )
                .expect("connective synthesis must fit the small stack");
                let work = SURFACE_SYNTHESIS_BUDGET.with(|budget| {
                    let budget = budget.borrow();
                    let budget = budget.as_ref().unwrap();
                    assert_eq!(budget.depth, 0);
                    assert_eq!(budget.exhausted_category, None);
                    SURFACE_SYNTHESIS_WORK_LIMIT - budget.remaining_work
                });
                let mut pending = vec![&surface];
                let mut leaves = 0;
                while let Some(node) = pending.pop() {
                    match node {
                        SyntaxProposition::And(left, right)
                        | SyntaxProposition::Or(left, right)
                        | SyntaxProposition::Implies(left, right) => {
                            pending.push(left);
                            pending.push(right);
                        }
                        SyntaxProposition::Comparison {
                            operator: ComparisonOperator::Equal,
                            ..
                        } => leaves += 1,
                        _ => panic!("synthesis changed the proposition shape"),
                    }
                }
                assert_eq!(leaves, depth + 1);
                work
            });
            assert!(samples[0] > 0);
            for pair in samples.windows(2) {
                assert!(pair[1] > pair[0] && pair[1] <= 2 * pair[0], "{samples:?}");
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn load_defining_equation_round_trips() {
    let pointer = Address::new(
        AddressBase::Concrete("load-definition".into()),
        AddressOffset::constant(0),
    );
    let memory = SymbolicMemory::new().with_block("load-definition", 4);
    let state = ExecutionState::new().with_memory(memory).with_local(
        "p",
        ProgramValue::typed_pointer(pointer.clone(), ProgramType::Int32Pointer),
    );
    let load = OldMachineTerm::read_named(
        state.program_point(),
        Box::new(pointer),
        crate::kernel::LoadKind::Int32,
    );
    let OldMachineTerm::MemoryLoad(memory, address, kind) = load else {
        unreachable!()
    };
    let defining_load = crate::kernel::canonical_form_of_load(
        crate::kernel::ProgramPoint::from(memory).seen_memory(),
        address.into(),
        kind,
    );
    let requirement = Proposition::condition_is(
        raw_machine_comparison(
            MachineIntegerType::Int32,
            CompareRelation::Equal,
            &defining_load,
            &defining_load,
        ),
        true,
    );
    let spelled = synthesize_surface_proposition(&requirement, ParameterBinding::default(), &state)
        .expect("load-defining equation must be spellable");
    assert_eq!(
        relower_written_proposition(&spelled, &state)
            .map(|fact| crate::kernel::canonical_condition_fact(&fact)),
        Ok(crate::kernel::canonical_condition_fact(&requirement)),
    );
}

#[test]
fn load_defining_equation_uses_entry_state() {
    let pointer = Address::new(
        AddressBase::Concrete("load-definition-entry".into()),
        AddressOffset::constant(0),
    );
    let entry = ExecutionState::new()
        .with_memory(SymbolicMemory::new().with_block("load-definition-entry", 4))
        .with_local(
            "p",
            ProgramValue::typed_pointer(pointer.clone(), ProgramType::Int32Pointer),
        );
    let post = entry.clone().with_memory(
        SymbolicMemory::new()
            .with_block("load-definition-entry", 4)
            .store(pointer.clone(), int32(7)),
    );
    let load = OldMachineTerm::read_named(
        entry.program_point(),
        Box::new(pointer),
        crate::kernel::LoadKind::Int32,
    );
    let (variable, defining_load) = crate::kernel::load_variable_for_term(&load).unwrap();
    let entry = entry.with_local(
        "result",
        crate::kernel::int32(OldMachineTerm::var(variable)),
    );
    let requirement = Proposition::condition_is(
        raw_machine_comparison(
            MachineIntegerType::Int32,
            CompareRelation::Equal,
            &OldMachineTerm::var(variable),
            &defining_load,
        ),
        true,
    );
    let spelled = synthesize_surface_proposition_at_entry_and_post(
        &requirement,
        ParameterBinding::default(),
        &entry,
        &post,
    )
    .expect("entry load-defining equation must be spellable");
    let SyntaxProposition::At {
        selector: ProgramPointSelector::ProgramPoint(point),
        proposition,
    } = &spelled
    else {
        panic!("a changed post-state must retain the entry state: {spelled:?}");
    };
    assert_eq!(point.region, CodeRegionRef::Function);
    assert_eq!(point.kind, ProgramPointKind::Entry);
    let SyntaxProposition::Comparison { left, right, .. } = proposition.as_ref() else {
        panic!("the entry state must contain the defining equality: {spelled:?}");
    };
    assert_ne!(left, right, "the entry spelling must not be tautological");
    let lowered = relower_written_proposition(&spelled, &entry).unwrap();
    assert_eq!(
        crate::kernel::proof::proposition_identity_key(&lowered),
        crate::kernel::proof::proposition_identity_key(&requirement),
    );
}

#[test]
fn load_defining_equation_uses_saved_state() {
    let pointer = Address::new(
        AddressBase::Concrete("load-definition-saved".into()),
        AddressOffset::constant(0),
    );
    let base = ExecutionState::new()
        .with_memory(SymbolicMemory::new().with_block("load-definition-saved", 4))
        .with_local(
            "p",
            ProgramValue::typed_pointer(pointer.clone(), ProgramType::Int32Pointer),
        );
    let load = OldMachineTerm::read_named(
        base.program_point(),
        Box::new(pointer.clone()),
        crate::kernel::LoadKind::Int32,
    );
    let (variable, defining_load) = crate::kernel::load_variable_for_term(&load).unwrap();
    let retained_state = base.with_local(
        "result",
        crate::kernel::int32(OldMachineTerm::var(variable)),
    );
    let entry = retained_state.clone().with_memory(
        SymbolicMemory::new()
            .with_block("load-definition-saved", 4)
            .store(pointer.clone(), int32(1)),
    );
    let post = retained_state.clone().with_memory(
        SymbolicMemory::new()
            .with_block("load-definition-saved", 4)
            .store(pointer, int32(2)),
    );
    let requirement = Proposition::condition_is(
        raw_machine_comparison(
            MachineIntegerType::Int32,
            CompareRelation::Equal,
            &OldMachineTerm::var(variable),
            &defining_load,
        ),
        true,
    );
    let Proposition::ConditionIs(condition, true) = &requirement else {
        unreachable!("the stored defining equation");
    };
    let root = condition.operand_view().root();
    assert!(!root.has_cached_machine_leaf());
    let selector = ProgramPointSelector::test_entry("saved_load_epoch".into());
    let spelled = synthesize_surface_proposition_at_entry_post_and_state(
        &requirement,
        ParameterBinding::default(),
        &entry,
        &post,
        Some((&retained_state, &selector)),
    )
    .expect("the explicitly saved load state must be spellable");
    assert!(!root.has_cached_machine_leaf());
    let SyntaxProposition::At {
        selector: actual,
        proposition,
    } = &spelled
    else {
        panic!("a changed entry and post-state must use the saved state: {spelled:?}");
    };
    assert_eq!(actual, &selector);
    let SyntaxProposition::Comparison { left, right, .. } = proposition.as_ref() else {
        panic!("the saved state must contain the defining equality: {spelled:?}");
    };
    assert_ne!(left, right, "the saved spelling must not be tautological");
    let mut recorded_states = RecordedStates::new();
    recorded_states.insert(selector, retained_state);
    let lowered = relower_written_proposition_with_states(&spelled, &post, &post, &recorded_states)
        .expect("the saved mark must lower through its recorded state");
    assert_eq!(
        crate::kernel::proof::proposition_identity_key(&lowered),
        crate::kernel::proof::proposition_identity_key(&requirement),
        "the saved state spelling must retain the shared load identity"
    );
}

/// Build the load equation emitted by a call whose contract reads one
/// structure field.  The bounded-pool and owned-string examples exercise this
/// shape for `pool->capacity` and `owner->len`, respectively.
fn example_load_defining_requirement(
    block: &str,
    local: &str,
    offset: i64,
) -> (ExecutionState, Proposition, Variable) {
    let pointer = Address::new(
        AddressBase::Concrete(block.into()),
        AddressOffset::constant(offset),
    );
    let state = ExecutionState::new()
        .with_memory(SymbolicMemory::new().with_block(block, 16))
        .with_local(
            local,
            ProgramValue::typed_pointer(
                Address::new(
                    AddressBase::Concrete(block.into()),
                    AddressOffset::constant(0),
                ),
                ProgramType::Int32Pointer,
            ),
        );
    let load = OldMachineTerm::read_named(
        state.program_point(),
        Box::new(pointer),
        crate::kernel::LoadKind::Int32,
    );
    let (variable, defining_load) = crate::kernel::load_variable_for_term(&load).unwrap();
    (
        state,
        Proposition::condition_is(
            raw_machine_comparison(
                MachineIntegerType::Int32,
                CompareRelation::Equal,
                &OldMachineTerm::var(variable),
                &defining_load,
            ),
            true,
        ),
        variable,
    )
}

#[test]
fn bounded_pool_load_equation_round_trips_without_internal_names() {
    let (state, requirement, variable) =
        example_load_defining_requirement("bounded-pool:pool", "pool", 4);
    let state = state.with_local(
        "result",
        crate::kernel::int32(OldMachineTerm::var(variable)),
    );
    let spelled = synthesize_surface_proposition(&requirement, ParameterBinding::default(), &state)
        .expect("bounded-pool call load equation must be spellable");
    let SyntaxProposition::Comparison { left, right, .. } = &spelled else {
        panic!("load equation must remain an equality: {spelled:?}");
    };
    assert_ne!(left, right, "the source spelling must not be tautological");
    let lowered = relower_written_proposition(&spelled, &state).unwrap();
    assert_eq!(
        crate::kernel::canonical_condition_fact(&lowered),
        crate::kernel::canonical_condition_fact(&requirement)
    );
    assert!(!format!("{spelled:?}").contains(&variable.0.to_string()));
}

#[test]
fn owned_string_load_equation_round_trips_without_internal_names() {
    let (state, requirement, variable) =
        example_load_defining_requirement("owned-string:owner", "owner", 0);
    let state = state.with_local(
        "result",
        crate::kernel::int32(OldMachineTerm::var(variable)),
    );
    let spelled = synthesize_surface_proposition(&requirement, ParameterBinding::default(), &state)
        .expect("owned-string call load equation must be spellable");
    let SyntaxProposition::Comparison { left, right, .. } = &spelled else {
        panic!("load equation must remain an equality: {spelled:?}");
    };
    assert_ne!(left, right, "the source spelling must not be tautological");
    let lowered = relower_written_proposition(&spelled, &state).unwrap();
    assert_eq!(
        crate::kernel::canonical_condition_fact(&lowered),
        crate::kernel::canonical_condition_fact(&requirement)
    );
    assert!(!format!("{spelled:?}").contains(&variable.0.to_string()));
}

/// A pointer load no place names raises as `load<Pointer>(address)`, at
/// Click's untyped pointer type, whatever type the kernel decoded it at
/// (`design/loads.md`, "Raising"), and lowers back to the same comparison.
/// The read is named at the state's own point.
#[test]
fn an_unplaced_pointer_load_raises_untyped_and_round_trips() {
    let _session = crate::kernel::VerificationSession::enter();
    let owner = Address::new(
        AddressBase::Concrete("unplaced-pointer:owner".into()),
        AddressOffset::constant(0),
    );
    let data = Address::new(
        AddressBase::Concrete("unplaced-pointer:data".into()),
        AddressOffset::constant(0),
    );
    let state = ExecutionState::new()
        .with_memory(
            SymbolicMemory::new()
                .with_block("unplaced-pointer:owner", 8)
                .with_block("unplaced-pointer:data", 4),
        )
        .with_local(
            "owner",
            ProgramValue::typed_pointer(owner.clone(), ProgramType::UInt8Pointer),
        )
        .with_local(
            "data",
            ProgramValue::typed_pointer(data.clone(), ProgramType::Int32Pointer),
        );
    let read = Address::loaded_value_at(&state.program_point(), &owner);
    let requirement = Proposition::condition_is(
        StoredConditionTerm::reduced_pointer_equal(
            &crate::kernel::Pointer::new(read, ProgramType::Int32Pointer),
            &crate::kernel::Pointer::new(data, ProgramType::Int32Pointer),
        ),
        true,
    );
    let spelled = synthesize_surface_proposition(&requirement, ParameterBinding::default(), &state)
        .expect("the pointer comparison has a spelling");
    let SyntaxProposition::Comparison { left, .. } = &spelled else {
        panic!("a pointer comparison: {spelled:?}");
    };
    assert!(
        matches!(
            left,
            SyntaxTerm::MemoryLoad {
                value_type: ProgramType::Pointer,
                ..
            }
        ),
        "{spelled:?}"
    );
    let lowered = relower_written_proposition(&spelled, &state).unwrap();
    assert_eq!(
        crate::kernel::canonical_condition_fact(&lowered),
        crate::kernel::canonical_condition_fact(&requirement)
    );
}

#[test]
fn load_equation_rejects_wrong_state_and_unresolvable_variable() {
    let (state, requirement, variable) =
        example_load_defining_requirement("owned-string:wrong-retained_state", "owner", 0);
    let wrong_memory = SymbolicMemory::new().with_block("owned-string:other-epoch", 16);
    let wrong_pointer = Address::new(
        AddressBase::Concrete("owned-string:wrong-retained_state".into()),
        AddressOffset::constant(4),
    );
    let Some((MachineIntegerType::Int32, CompareRelation::Equal, [left, _], true)) =
        requirement.written_machine_comparison()
    else {
        unreachable!()
    };
    let wrong_pointer_requirement = Proposition::condition_is(
        raw_machine_comparison(
            MachineIntegerType::Int32,
            CompareRelation::Equal,
            left,
            &OldMachineTerm::read_named(
                state.program_point(),
                Box::new(wrong_pointer.clone()),
                crate::kernel::LoadKind::Int32,
            ),
        ),
        true,
    );
    assert!(
        synthesize_surface_proposition(
            &wrong_pointer_requirement,
            ParameterBinding::default(),
            &state
        )
        .is_none()
    );

    let wrong_epoch = Proposition::condition_is(
        raw_machine_comparison(
            MachineIntegerType::Int32,
            CompareRelation::Equal,
            left,
            &OldMachineTerm::read_named(
                ExecutionState::new()
                    .with_memory(wrong_memory.clone())
                    .program_point(),
                Box::new(Address::new(
                    AddressBase::Concrete("owned-string:wrong-retained_state".into()),
                    AddressOffset::constant(0),
                )),
                crate::kernel::LoadKind::Int32,
            ),
        ),
        true,
    );
    assert!(
        synthesize_surface_proposition(&wrong_epoch, ParameterBinding::default(), &state).is_none()
    );

    let unresolvable = Proposition::condition_is(
        raw_machine_comparison(
            MachineIntegerType::Int32,
            CompareRelation::Equal,
            &OldMachineTerm::var(Variable(variable.0 + 1)),
            left,
        ),
        true,
    );
    assert!(
        synthesize_surface_proposition(&unresolvable, ParameterBinding::default(), &state)
            .is_none()
    );
}

fn actual_struct_field_load_equation(
    c_source: &str,
    block: &str,
    field_name: &str,
    field_offset: i64,
) {
    let function = syntax::parse_function(c_source).expect("the example C must parse");
    let parameter = function
        .parameters()
        .first()
        .expect("the example function has a struct pointer parameter")
        .clone();
    let base = Address::new(
        AddressBase::Concrete(block.into()),
        AddressOffset::constant(0),
    );
    let pointer = base.offset_by_bytes(field_offset as u32);
    let memory = SymbolicMemory::new().with_block(block, 16);
    let state = ExecutionState::new().with_memory(memory);
    let load = OldMachineTerm::read_named(
        state.program_point(),
        Box::new(pointer.clone()),
        crate::kernel::LoadKind::Int32,
    );
    let (variable, defining_load) = crate::kernel::load_variable_for_term(&load).unwrap();
    let requirement = Proposition::condition_is(
        raw_machine_comparison(
            MachineIntegerType::Int32,
            CompareRelation::Equal,
            &OldMachineTerm::var(variable),
            &defining_load,
        ),
        true,
    );
    let state = state
        .with_local(
            parameter.name(),
            ProgramValue::typed_pointer(base.clone(), ProgramType::UInt8Pointer),
        )
        .with_local(
            "result",
            crate::kernel::int32(OldMachineTerm::var(variable)),
        );
    let parameters = [parameter];
    let arguments = [ProgramExpression::value(ProgramValue::typed_pointer(
        base,
        ProgramType::UInt8Pointer,
    ))];
    let spelled = synthesize_surface_proposition(
        &requirement,
        ParameterBinding::new(&parameters, &arguments),
        &state,
    )
    .expect("the example-shaped load equation must be spellable");
    let SyntaxProposition::Comparison { left, right, .. } = &spelled else {
        panic!("load equation must remain an equality: {spelled:?}");
    };
    assert_ne!(left, right, "the source spelling must not be tautological");
    assert!(matches!(left, SyntaxTerm::ProgramBinding(name) if name == "result"));
    assert!(matches!(right, SyntaxTerm::Field { field, .. } if field == field_name));
    let lowered = relower_written_proposition(&spelled, &state).unwrap();
    assert_eq!(
        crate::kernel::proof::proposition_identity_key(&lowered),
        crate::kernel::proof::proposition_identity_key(&requirement),
        "the field spelling must retain the shared load identity"
    );
}

#[test]
fn bounded_pool_actual_capacity_load_equation_round_trips() {
    actual_struct_field_load_equation(
        include_str!("../../../../examples/bounded-pool/pool_checkout.c"),
        "bounded-pool:actual-pool",
        "capacity",
        4,
    );
}

#[test]
fn owned_string_actual_len_load_equation_round_trips() {
    actual_struct_field_load_equation(
        include_str!("../../../../examples/owned-string/owned_string_len.c"),
        "owned-string:actual-owner",
        "len",
        0,
    );
}

#[test]
fn signed_division_domain_propositions_round_trip_at_both_widths() {
    for format in [MachineIntegerType::Int32, MachineIntegerType::Int64] {
        let left = OldMachineTerm::var(Variable(972_001));
        let right = OldMachineTerm::var(Variable(972_002));
        let wrap = |word| {
            if format == MachineIntegerType::Int32 {
                crate::kernel::int32(word)
            } else {
                ProgramValue::Int64(crate::kernel::RetainedInt64::from_test_word(word))
            }
        };
        let state = ExecutionState::new()
            .with_local("a", wrap(left.clone()))
            .with_local("b", wrap(right.clone()));
        let domain = Proposition::signed_division_defined(format, &left, &right);
        let surface = synthesize_surface_proposition(&domain, ParameterBinding::default(), &state)
            .expect("ordinary division domain spelling");
        assert_eq!(
            relower_written_proposition(&surface, &state).unwrap(),
            domain
        );
    }
}

#[test]
fn arithmetic_definedness_requirements_round_trip_at_both_machine_widths() {
    for format in [MachineIntegerType::Int32, MachineIntegerType::Int64] {
        for op in [
            OverflowOperation::Add,
            OverflowOperation::Subtract,
            OverflowOperation::Multiply,
        ] {
            let left = OldMachineTerm::var(Variable(1));
            let right = OldMachineTerm::var(Variable(2));
            let value = |term| match format {
                MachineIntegerType::Int32 => crate::kernel::int32(term),
                MachineIntegerType::Int64 => {
                    ProgramValue::Int64(crate::kernel::RetainedInt64::from_test_word(term))
                }
                _ => unreachable!(),
            };
            let state = ExecutionState::new()
                .with_local("left", value(left.clone()))
                .with_local("right", value(right.clone()))
                .with_local(
                    "result",
                    value(OldMachineTerm::machine_binary(
                        format,
                        match op {
                            OverflowOperation::Add => MachineBinaryOp::Add,
                            OverflowOperation::Subtract => MachineBinaryOp::Subtract,
                            OverflowOperation::Multiply => MachineBinaryOp::Multiply,
                            _ => unreachable!(),
                        },
                        left.clone(),
                        right.clone(),
                    )),
                );
            for truth in [false, true] {
                let domain = Proposition::signed_arithmetic_domain(
                    format,
                    match op {
                        OverflowOperation::Add => MachineBinaryOp::Add,
                        OverflowOperation::Subtract => MachineBinaryOp::Subtract,
                        OverflowOperation::Multiply => MachineBinaryOp::Multiply,
                        _ => unreachable!(),
                    },
                    &left,
                    &right,
                );
                let requirement = if truth {
                    Proposition::Not(Box::new(domain))
                } else {
                    domain
                };
                let surface = synthesize_surface_proposition(
                    &requirement,
                    ParameterBinding::default(),
                    &state,
                )
                .expect("arithmetic definedness must have a spelling");
                let lowered = relower_written_proposition(&surface, &state).unwrap();
                assert_eq!(
                    lowered, requirement,
                    "{format:?} {op:?} {truth}: {surface:?}"
                );
            }
        }
    }
}

#[test]
fn constant_integer_domain_requirements_round_trip() {
    for (condition, truth) in [(false, false), (false, true), (true, false), (true, true)] {
        let requirement = Proposition::condition_is(
            crate::kernel::StoredConditionTerm::constant(condition),
            truth,
        );
        let state = ExecutionState::new();
        let surface =
            synthesize_surface_proposition(&requirement, ParameterBinding::default(), &state)
                .expect("constant domain requirement must have a spelling");
        assert_eq!(
            relower_written_proposition(&surface, &state).unwrap(),
            requirement
        );
    }
}

/// The generated domain is raised as written beside the comparison, and the
/// lowered existential keeps it once: the raised spelling round-trips with no
/// duplicate guard and no candidate spelling to try.
#[test]
fn strlen_existential_guard_round_trips_without_duplicate_guard() {
    let variable = Variable(1);
    let increment = binary_node!(
        Int32,
        Add,
        OldMachineTerm::var(variable),
        OldMachineTerm::constant(1),
    );
    let requirement = crate::kernel::quantifiers::test_exists(
        "len".to_string(),
        variable,
        Sort::ProgramInt32,
        Proposition::And(
            Box::new(Proposition::signed_arithmetic_domain(
                MachineIntegerType::Int32,
                crate::kernel::MachineBinaryOp::Add,
                &OldMachineTerm::var(variable),
                &OldMachineTerm::constant(1),
            )),
            Box::new(Proposition::condition_is(
                raw_machine_comparison(
                    MachineIntegerType::Int32,
                    CompareRelation::LessEqual,
                    &OldMachineTerm::constant(0),
                    &increment,
                ),
                true,
            )),
        ),
    );
    let state = ExecutionState::new();
    let spelled = synthesize_surface_proposition(&requirement, ParameterBinding::default(), &state)
        .expect("strlen requirement should synthesize");
    assert!(matches!(
        &spelled,
        SyntaxProposition::Exists {
            body,
            ..
        } if matches!(body.as_ref(), SyntaxProposition::And(..))
    ));
    let lowered = relower_written_proposition(&spelled, &state)
        .expect("the written guard and comparison should lower");
    assert!(
        crate::kernel::proof::propositions_are_alpha_equal(&lowered, &requirement),
        "strlen spelling changed its proposition:\n  lowered: {lowered:?}\n  requirement: {requirement:?}"
    );
}

#[test]
fn strlen_guard_is_retained_when_the_sibling_does_not_regenerate_it() {
    let variable = Variable(1);
    let requirement = crate::kernel::quantifiers::test_exists(
        "len".to_string(),
        variable,
        Sort::ProgramInt32,
        Proposition::And(
            Box::new(Proposition::signed_arithmetic_domain(
                MachineIntegerType::Int32,
                crate::kernel::MachineBinaryOp::Add,
                &OldMachineTerm::var(variable),
                &OldMachineTerm::constant(1),
            )),
            Box::new(Proposition::condition_is(
                raw_machine_comparison(
                    MachineIntegerType::Int32,
                    CompareRelation::GreaterEqual,
                    &OldMachineTerm::var(variable),
                    &OldMachineTerm::constant(0),
                ),
                true,
            )),
        ),
    );
    let state = ExecutionState::new();
    let spelled = synthesize_surface_proposition(&requirement, ParameterBinding::default(), &state)
        .expect("the negative shape should remain spellable");
    assert!(matches!(
        &spelled,
        SyntaxProposition::Exists {
            body,
            ..
        } if matches!(body.as_ref(), SyntaxProposition::And(left, _) if matches!(left.as_ref(), SyntaxProposition::And(..)))
    ));
    let lowered = relower_written_proposition(&spelled, &state)
        .expect("the retained guard and comparison should lower");
    assert!(
        crate::kernel::proof::propositions_are_alpha_equal(&lowered, &requirement),
        "retained guard changed its proposition:\n  lowered: {lowered:?}\n  requirement: {requirement:?}"
    );
}

#[test]
fn strlen_guard_prefix_synthesis_scales_linearly_and_fails_closed() {
    fn requirement(guard_count: usize) -> Proposition {
        let variable = Variable(1);
        let guard = Proposition::condition_is(
            StoredConditionTerm::written_overflow(
                MachineIntegerType::Int32,
                OverflowOperation::Add,
                [&OldMachineTerm::var(variable), &OldMachineTerm::constant(1)]
                    .map(crate::kernel::MachineOperandView::Old),
            ),
            false,
        );
        let comparison = Proposition::condition_is(
            raw_machine_comparison(
                MachineIntegerType::Int32,
                CompareRelation::LessEqual,
                &OldMachineTerm::constant(0),
                &binary_node!(
                    Int32,
                    Add,
                    OldMachineTerm::var(variable),
                    OldMachineTerm::constant(1),
                ),
            ),
            true,
        );
        let mut body = comparison;
        for _ in 0..guard_count {
            body = Proposition::And(Box::new(guard.clone()), Box::new(body));
        }
        crate::kernel::quantifiers::test_exists(
            "len".to_string(),
            variable,
            Sort::ProgramInt32,
            body,
        )
    }

    let samples = [1, 2, 4, 8].map(|guard_count| {
        let proposition = requirement(guard_count);
        let _scope = SurfaceSynthesisScope::enter();
        let surface = synthesize_surface_proposition_with_bound_variables(
            &proposition,
            ParameterBinding::default(),
            &ExecutionState::new(),
            &BTreeMap::new(),
        )
        .expect("guard prefix should remain structurally spellable");
        if guard_count > 1 {
            assert!(matches!(
                surface,
                SyntaxProposition::Exists { body, .. }
                    if matches!(body.as_ref(), SyntaxProposition::And(left, _) if matches!(left.as_ref(), SyntaxProposition::Defined { .. }))
            ));
        }
        SURFACE_SYNTHESIS_BUDGET.with(|budget| {
            let budget = budget.borrow();
            let budget = budget.as_ref().expect("synthesis scope");
            assert_eq!(budget.depth, 0);
            SURFACE_SYNTHESIS_WORK_LIMIT - budget.remaining_work
        })
    });
    for pair in samples.windows(2) {
        assert!(
            pair[1] > pair[0] && pair[1] <= 3 * pair[0],
            "guard-prefix synthesis work is not linear: {samples:?}"
        );
    }
}

/// A borrowed pointer field can contain a fresh symbolic value, with no
/// registered load to recover its source spelling from. Both cast parameters
/// and locals must select its actual field, not a nearby pointer or old value.
#[test]
fn pointer_field_synthesis_through_cast_and_local_selects_current_value() {
    let function = syntax::parse_function(
        "struct job { int *decoy; int *selected; }; \
         void worker(void *argument) { struct job *job = argument; }",
    )
    .unwrap();
    let layout = function.structs().get("job").unwrap().clone();
    let base = Address::new(
        AddressBase::Concrete("job".into()),
        AddressOffset::constant(0),
    );
    let owner = ProgramValue::typed_pointer(base.clone(), ProgramType::VoidPointer);
    let field_pointer = base.offset_by_bytes(layout.fields()["selected"].offset_bytes());
    let selected = AddressOffset::scale_int32(OldMachineTerm::var(Variable(711)), 4);
    let decoy = AddressOffset::scale_int32(OldMachineTerm::var(Variable(712)), 4);
    let value = |offset| {
        ProgramValue::typed_pointer(
            Address::new(AddressBase::ExternalArgument, offset),
            ProgramType::Int32Pointer,
        )
    };
    let memory = SymbolicMemory::new()
        .with_block("job", 16)
        .store(base, value(decoy.clone()))
        .store(field_pointer.clone(), value(selected.clone()));
    let arguments = [ProgramExpression::value(owner.clone())];
    for cast in [true, false] {
        let mut owners = SynthesisStructOwners::default();
        let state = if cast {
            owners
                .cast_parameters
                .insert("argument".into(), ("job".into(), layout.clone()));
            ExecutionState::new()
                .with_memory(memory.clone())
                .with_local("argument", owner.clone())
        } else {
            owners.locals.insert("job".into(), layout.clone());
            ExecutionState::new()
                .with_memory(memory.clone())
                .with_local("job", owner.clone())
        };
        let _scope = LocalStructLayoutScope(
            SYNTHESIS_STRUCT_OWNERS.with(|slot| slot.replace(Some(std::sync::Arc::new(owners)))),
        );
        let spelled = synthesize_parameter_field_pointer_value(
            &selected.clone(),
            ParameterBinding::new(function.parameters(), &arguments),
            &state,
        )
        .expect("the actual pointer field must have a spelling");
        assert!(matches!(&spelled, SyntaxTerm::Field { field, .. } if field == "selected"));
        let equality = SyntaxProposition::Comparison {
            left: spelled,
            operator: ComparisonOperator::Equal,
            right: SyntaxTerm::ProgramExpression(ProgramExpression::value(value(selected.clone()))),
        };
        let lowered = relower_written_proposition(&equality, &state).unwrap();
        assert!(
            crate::kernel::search::ProofSearch::proves(&(PureFactContext::new()), &lowered),
            "{lowered:?}"
        );
        let changed = state.with_memory(
            memory
                .clone()
                .store(field_pointer.clone(), value(decoy.clone())),
        );
        assert!(
            synthesize_parameter_field_pointer_value(
                &selected.clone(),
                ParameterBinding::new(function.parameters(), &arguments),
                &changed,
            )
            .is_none(),
            "a previous field value must not be spelled as its current value"
        );
    }
}

/// A struct-pointer local and the array one of its fields points to are two
/// external pointers in one symbolic block. The array cell `occupied + k`
/// has a numeric element offset from the local, but `arena[occupied + k -
/// arena]` is not how the C names it: it reads the local as an `int32` array,
/// and it lowers to a different address term, so a bundle rendered that way
/// no longer lowers back to its goal. Reduced from the arena prefix free's
/// occupancy-clearing loop, whose invariant closer `both` refused.
#[test]
fn a_local_indexes_only_addresses_formed_from_it() {
    let scaled = |variable: u64| {
        AddressOffset::scaled_int32_node(OldMachineTerm::var(Variable(variable)), 4)
    };
    let external =
        |offset: crate::kernel::AddressOffset| Address::new(AddressBase::ExternalArgument, offset);
    let (arena, occupied, index) = (200_000, 200_001, 200_002);
    let state = ExecutionState::new().with_local(
        "arena",
        ProgramValue::typed_pointer(external(scaled(arena)), ProgramType::Int32Pointer),
    );
    let unrelated_cell = external(AddressOffset::raw_add(scaled(occupied), scaled(index)));
    assert_eq!(
        synthesize_local_indexed_load(
            &unrelated_cell,
            crate::kernel::LoadKind::Int32,
            None,
            ParameterBinding::default(),
            &state,
            &BTreeMap::new()
        ),
        None,
        "a cell addressed from another pointer is not an index of the local"
    );
    let own_cell = external(AddressOffset::raw_add(scaled(arena), scaled(index)));
    let bound = (BTreeMap::<_, String>::from([(Variable(index), "k".to_string())]))
        .into_iter()
        .map(|(var, name)| (var, SurfaceBinder::from(name)))
        .collect::<BTreeMap<_, _>>();
    let Some(SyntaxTerm::Index(base, _)) = synthesize_local_indexed_load(
        &own_cell,
        crate::kernel::LoadKind::Int32,
        None,
        ParameterBinding::default(),
        &state,
        &bound,
    ) else {
        panic!("a cell addressed from the local is its index");
    };
    assert_eq!(
        *base,
        SyntaxTerm::ProgramExpression(ProgramExpression::Variable(("arena".to_string()).into()))
    );
}

/// A `uint32` order is spelled as the unsigned comparison over the `uint32`
/// local, and it lowers back to the condition it was spelled from. A signed
/// local needs an explicit uint32 cast to preserve the unsigned
/// interpretation.
#[test]
fn unsigned_comparison_is_spelled_over_uint32_operands() {
    let x = OldMachineTerm::var(Variable(300_000));
    let state = ExecutionState::new().with_local(
        "x",
        ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(x.clone())),
    );
    for (condition, spelling) in [
        (
            StoredConditionTerm::unsigned_less_than(x.clone(), OldMachineTerm::constant(4)),
            "x < 4",
        ),
        (
            StoredConditionTerm::unsigned_greater_equal(x.clone(), OldMachineTerm::constant(4)),
            "x >= 4",
        ),
    ] {
        for value in [true, false] {
            let fact = Proposition::condition_is(condition.clone(), value);
            let synthesized =
                synthesize_surface_proposition(&fact, ParameterBinding::default(), &state)
                    .expect("an unsigned comparison over a uint32 local is spellable");
            let written = crate::surface::diagnostics::describe_click_proposition(&synthesized);
            assert!(
                written.contains(spelling) && !written.contains('^'),
                "{written}"
            );
            assert_eq!(
                relower_written_proposition(&synthesized, &state),
                Ok(fact.clone()),
                "{written}"
            );
        }
    }
    let signed = ExecutionState::new().with_local("y", crate::kernel::int32(x.clone()));
    // The signed local's unsigned reading is σ, a node of its own.
    let fact = Proposition::condition_is(
        StoredConditionTerm::unsigned_less_than(
            OldMachineTerm::sign_cast32(MachineIntegerType::Int32, MachineIntegerType::UInt32, x),
            OldMachineTerm::constant(4),
        ),
        true,
    );
    let synthesized = synthesize_surface_proposition(&fact, ParameterBinding::default(), &signed)
        .expect("a signed local can be explicitly cast");
    assert!(
        crate::surface::printing::source_click_proposition(&synthesized).contains("uint32"),
        "a signed local needs an explicit unsigned cast"
    );
    assert_eq!(relower_written_proposition(&synthesized, &signed), Ok(fact));
}

#[test]
fn synthesized_unsigned_operations_and_computed_orders_relower_exactly() {
    let [x, divisor, result] =
        [300_010, 300_011, 300_012].map(|id| OldMachineTerm::var(Variable(id)));
    let state = ExecutionState::new()
        .with_local("x", crate::kernel::int32(x.clone()))
        .with_local("divisor", crate::kernel::int32(divisor.clone()))
        .with_local("result", crate::kernel::int32(result.clone()));
    // The signed locals' unsigned readings are σ, a node of its own.
    let unsigned = |value| {
        OldMachineTerm::sign_cast32(MachineIntegerType::Int32, MachineIntegerType::UInt32, value)
    };
    let quotient = binary_node!(
        UInt32,
        Divide,
        OldMachineTerm::uint32_constant(u32::MAX),
        unsigned(divisor.clone()),
    );
    let remainder = binary_node!(UInt32, Remainder, unsigned(x.clone()), unsigned(divisor));
    for condition in [
        raw_machine_comparison(
            MachineIntegerType::UInt32,
            CompareRelation::Equal,
            &quotient,
            &unsigned(result.clone()),
        ),
        raw_machine_comparison(
            MachineIntegerType::UInt32,
            CompareRelation::Equal,
            &remainder,
            &unsigned(result),
        ),
        StoredConditionTerm::unsigned_less_equal(unsigned(x), quotient),
    ] {
        for polarity in [true, false] {
            let fact = Proposition::condition_is(condition.clone(), polarity);
            let surface =
                synthesize_surface_proposition(&fact, ParameterBinding::default(), &state).unwrap();
            let lowered = relower_written_proposition(&surface, &state).unwrap();
            let Proposition::ConditionIs(lowered, lowered_truth) = lowered else {
                panic!("comparison")
            };
            let expected = crate::kernel::machine_integer::comparison::comparison_field_view(
                condition.producer_view(),
                polarity,
            )
            .unwrap();
            let actual = crate::kernel::machine_integer::comparison::comparison_field_view(
                lowered.producer_view(),
                lowered_truth,
            )
            .unwrap();
            assert_eq!(actual.format, expected.format);
            assert_eq!(actual.relation, expected.relation);
            let format = expected.format;
            for (actual, expected) in actual.operands.iter().zip(&expected.operands) {
                assert_eq!(
                    actual
                        .operand_view()
                        .observe(format)
                        .map(|value| value.value_read().clone()),
                    expected
                        .operand_view()
                        .observe(format)
                        .map(|value| value.value_read().clone()),
                    "condition={condition:?} surface={surface:?} actual={:?} expected={:?}",
                    actual.operand_view().retain(format).structural_value(),
                    expected.operand_view().retain(format).structural_value(),
                );
            }
        }
    }
}

#[test]
fn pure_sequence_membership_round_trips_its_operands_and_negation() {
    let element = |value| SyntaxTerm::ProgramExpression(ProgramExpression::value(int32(value)));
    let literal = |value| SyntaxTerm::SequenceLiteral(vec![element(value)]);
    let empty = SyntaxTerm::SequenceLiteral(vec![]);
    let concat = |left, right| SyntaxTerm::SequenceConcat(Box::new(left), Box::new(right));
    let membership = SyntaxProposition::Comparison {
        left: element(2),
        operator: ComparisonOperator::In,
        right: concat(empty, concat(literal(1), literal(2))),
    };
    let state = ExecutionState::new();
    for written in [
        membership.clone(),
        SyntaxProposition::Not(Box::new(membership)),
    ] {
        let lowered = relower_written_proposition(&written, &state).unwrap();
        let atom = match &lowered {
            Proposition::Not(body) => body.as_ref(),
            atom => atom,
        };
        assert!(matches!(atom, Proposition::SequenceMembership { .. }));
        let raised =
            synthesize_surface_proposition(&lowered, ParameterBinding::default(), &state).unwrap();
        assert_eq!(raised, written);
        assert_eq!(
            relower_written_proposition(&raised, &state).unwrap(),
            lowered
        );
    }
}

#[test]
fn sequence_raising_and_diagnostics_keep_the_captured_word_in_each_slot() {
    use crate::kernel::{
        ExecutionValue, KernelTerm, KernelTermExport, SequenceTerm, SequenceTermNode,
        SequenceValues,
    };

    let _session = crate::kernel::VerificationSession::enter();
    let root = KernelTerm::machine_binary_shared(
        MachineIntegerType::Int32,
        MachineBinaryOp::Add,
        [KernelTerm::int32_literal(3), KernelTerm::int32_literal(4)],
    );
    let sequence = SequenceTerm {
        element_type: Some(ProgramType::Int32),
        node: std::sync::Arc::new(SequenceTermNode::Literal(SequenceValues::from_values([
            ExecutionValue::Shared(root.clone()),
            ExecutionValue::Native(int32(9)),
        ]))),
    };
    let proposition = Proposition::SequenceMembership {
        element: int32(9).into(),
        sequence,
    };
    let state = ExecutionState::new();
    let exports = KernelTermExport::machine_export_count();
    let raised = synthesize_surface_proposition(&proposition, ParameterBinding::default(), &state)
        .expect("captured sequence membership");
    let source = crate::surface::printing::source_click_proposition(&raised);
    assert_eq!(source, "9 in [(3 + 4), 9]");
    let diagnostic = crate::surface::proof_diagnostics::render::render_proposition(&proposition);
    assert_eq!(diagnostic, "9 in [3 + 4, 9]");
    assert_eq!(KernelTermExport::machine_export_count(), exports);
    assert!(!root.has_cached_native_argument());
}

#[test]
fn pure_sequence_equality_round_trips_empty_and_nested_concatenation() {
    let literal = |value| {
        SyntaxTerm::SequenceLiteral(vec![SyntaxTerm::ProgramExpression(
            ProgramExpression::value(int32(value)),
        )])
    };
    let empty = SyntaxTerm::SequenceLiteral(vec![]);
    let concat = |left, right| SyntaxTerm::SequenceConcat(Box::new(left), Box::new(right));
    let written = SyntaxProposition::Comparison {
        left: concat(empty.clone(), concat(literal(1), literal(2))),
        operator: ComparisonOperator::Equal,
        right: concat(concat(literal(1), literal(2)), empty),
    };
    let state = ExecutionState::new();
    let lowered = relower_written_proposition(&written, &state).unwrap();
    assert!(matches!(
        lowered,
        Proposition::Equal(Term::Sequence(_), Term::Sequence(_))
    ));
    let raised =
        synthesize_surface_proposition(&lowered, ParameterBinding::default(), &state).unwrap();
    assert_eq!(raised, written);
    assert_eq!(
        relower_written_proposition(&raised, &state).unwrap(),
        lowered
    );
    assert_eq!(
        crate::surface::printing::source_click_proposition(&raised),
        "[] ++ ([1] ++ [2]) == [1] ++ [2] ++ []",
    );
}

#[test]
fn synthesized_uint32_cast_preserves_its_state() {
    let selector = ProgramPointSelector::test_entry("before".into());
    let expression = synthesize_uint32_operand(SyntaxTerm::At {
        selector: selector.clone(),
        expression: Box::new(SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
            "x".into(),
        ))),
    })
    .unwrap();
    assert!(matches!(&expression, SyntaxTerm::At { selector: actual, .. } if actual == &selector));
    let surface = SyntaxProposition::Comparison {
        left: expression,
        operator: ComparisonOperator::Equal,
        right: SyntaxTerm::ProgramExpression(ProgramExpression::value(ProgramValue::UInt32(
            crate::kernel::RetainedUInt32::from_written_word(OldMachineTerm::constant(u32::MAX)),
        ))),
    };
    let before = ExecutionState::new().with_local("x", int32(u32::MAX));
    let after = ExecutionState::new().with_local("x", int32(0));
    let mut retained_states = RecordedStates::new();
    retained_states.insert(selector, before.clone());
    let lowered =
        relower_written_proposition_with_states(&surface, &before, &after, &retained_states)
            .unwrap();
    assert!(crate::kernel::planning_api::solve_builtin_prop(&lowered));
}

#[test]
fn wide_memory_selectors_preserve_width_and_signedness() {
    for (spelling, value_type, pointer_type, constant) in [
        (
            "int64",
            ProgramType::Int64,
            ProgramType::Int64Pointer,
            ProgramValue::int64_literal(8589934592),
        ),
        (
            "uint64",
            ProgramType::UInt64,
            ProgramType::UInt64Pointer,
            ProgramValue::uint64_literal(8589934592),
        ),
    ] {
        let function = syntax::parse_function(&format!("void read({spelling} *p) {{ }}")).unwrap();
        let base = Address::new(
            AddressBase::Concrete("wide".into()),
            AddressOffset::constant(0),
        );
        let argument = ProgramValue::typed_pointer(base.clone(), pointer_type);
        let state = ExecutionState::new()
            .with_memory(SymbolicMemory::new().with_block("wide", 32))
            .with_local("p", argument.clone());
        for offset in [0, 8, 24] {
            let address = ProgramExpression::value(ProgramValue::typed_pointer(
                base.offset_by_bytes(offset),
                pointer_type,
            ));
            let written = SyntaxProposition::Comparison {
                left: SyntaxTerm::ProgramExpression(ProgramExpression::TypedLoad {
                    pointer: Box::new(address),
                    value_type,
                    volatile: false,
                    pointee_constant: false,
                    access_class: None,
                    source: Default::default(),
                }),
                operator: ComparisonOperator::LessThan,
                right: SyntaxTerm::ProgramExpression(ProgramExpression::value(constant.clone())),
            };
            let fact = relower_written_proposition(&written, &state).unwrap();
            let Proposition::ConditionIs(condition, _) = fact else {
                panic!("native order")
            };
            for truth in [true, false] {
                let fact = Proposition::condition_is(condition.clone(), truth);
                let surface = synthesize_surface_proposition(
                    &fact,
                    ParameterBinding::new(
                        function.parameters(),
                        &[ProgramExpression::value(argument.clone())],
                    ),
                    &state,
                )
                .expect("a typed wide selector is spellable");
                assert_eq!(relower_written_proposition(&surface, &state), Ok(fact));
            }
        }
    }
}

#[test]
fn struct_loadable_spans_relower_without_widening_over_padding() {
    let _session = crate::kernel::VerificationSession::enter();
    let function = syntax::parse_function(
        "struct item { int32 first; int32 last; }; int32 read(struct item *p) { return p->last; }",
    )
    .unwrap();
    let parameter = function.parameters()[0].clone();
    let pointer = Address::new(
        AddressBase::Concrete("item".into()),
        AddressOffset::constant(0),
    );
    let value = ProgramValue::typed_pointer(pointer.clone(), ProgramType::Int32Pointer);
    let state = ExecutionState::at_point(&crate::kernel::ProgramPoint::starting_at(
        &SymbolicMemory::new(),
    ))
    .with_local("p", value.clone());
    let arguments = [ProgramExpression::value(value)];
    let cell = Address::symbolic(Variable(982882));
    let field = crate::kernel::StoredMachineTerm::read_at(&state, &cell, MachineIntegerType::Int32);
    let read = field.root().unwrap();
    let index = field.operand_view().retain(MachineIntegerType::Int32);
    let displaced = pointer.with_offset(AddressOffset::int32_scaled(index, 1));
    let exports = crate::kernel::KernelTermExport::machine_export_count();
    assert!(
        synthesize_struct_loadable_segment(
            &displaced,
            (&OldMachineTerm::constant(4)).into(),
            ParameterBinding::new(function.parameters(), &arguments),
            &state,
        )
        .is_none()
    );
    assert_eq!(
        crate::kernel::KernelTermExport::machine_export_count(),
        exports
    );
    let (point, address, kind) = field.operand_view().written_read_parts().unwrap();
    assert_eq!(
        point.read_version_id().unwrap(),
        state.program_point().id().unwrap()
    );
    assert_eq!(address, &cell);
    assert_eq!(kind, crate::kernel::LoadKind::Int32);
    assert!(!read.has_cached_machine_leaf());
    assert!(!read.has_cached_native_argument());
    let plain = synthesize_struct_loadable_segment(
        &pointer.offset_by_bytes(4),
        MachineOperandView::Old(&OldMachineTerm::constant(4)),
        ParameterBinding::new(&[parameter], &arguments),
        &state,
    )
    .unwrap();
    assert_eq!(
        crate::surface::diagnostics::describe_click_proposition(&plain),
        "viewable(p->last)"
    );
    let plain_fact = relower_written_proposition(&plain, &state).unwrap();
    let padded = crate::languages::interface::RecordLayout::from_explicit_fields(
        vec![
            ("first".into(), InterfaceType::Int32, 0, 4),
            ("last".into(), InterfaceType::Int32, 4, 4),
        ],
        16,
        8,
    )
    .unwrap();
    let parameter = crate::languages::interface::ImportedParameter::new(
        InterfaceType::Int32Pointer,
        "p".into(),
        None,
    )
    .with_pointee_struct_layout("item".into(), padded);
    let clipped = synthesize_struct_loadable_segment(
        &pointer.offset_by_bytes(4),
        MachineOperandView::Old(&OldMachineTerm::constant(4)),
        ParameterBinding::new(&[parameter], &arguments),
        &state,
    )
    .unwrap();
    assert!(matches!(
        &clipped,
        SyntaxProposition::Loadable {
            segment: ContractSegment {
                surface: ContractSegmentSurface::Range { .. },
                ..
            }
        }
    ));
    assert_eq!(
        relower_written_proposition(&clipped, &state).unwrap(),
        plain_fact,
        "the byte spelling must preserve the exact four bytes, excluding padding"
    );
}

#[cfg(test)]
mod scaling_tests {
    include!("../../../scaling_tests/surface/proof/surface_synthesis/tests.rs");
}

#[test]
fn a_pointer_a_local_no_longer_holds_is_spelled_where_it_was_introduced() {
    // `q = view(p); q = r;` leaves the value `view` returned in no local, so
    // the current state cannot name it; the point after the first call held
    // it in `q`, so `at(that point, q) != NULL` spells the fact `view`'s
    // contract gave about it.
    let returned = Address::new(
        AddressBase::Symbolic(Variable(910_001)),
        AddressOffset::constant(0),
    );
    let other = Address::new(
        AddressBase::Concrete("pointer-introduced-other".into()),
        AddressOffset::constant(0),
    );
    let memory = SymbolicMemory::new().with_block("pointer-introduced-other", 4);
    let entry = ExecutionState::new()
        .with_memory(memory.clone())
        .with_local(
            "r",
            ProgramValue::typed_pointer(other.clone(), ProgramType::Int32Pointer),
        );
    let introduced = entry.clone().with_local(
        "q",
        ProgramValue::typed_pointer(returned.clone(), ProgramType::Int32Pointer),
    );
    let now = introduced.clone().with_local(
        "q",
        ProgramValue::typed_pointer(other.clone(), ProgramType::Int32Pointer),
    );
    let exit = ProgramPointSelector::from(ProgramPointRef {
        region: CodeRegionRef::Region(0),
        kind: ProgramPointKind::Exit,
    });
    let mut recorded_states = RecordedStates::new();
    recorded_states.insert(
        ProgramPointRef {
            region: CodeRegionRef::Region(0),
            kind: ProgramPointKind::Entry,
        },
        entry,
    );
    recorded_states.insert(exit.clone(), introduced);
    recorded_states.insert(
        ProgramPointRef {
            region: CodeRegionRef::Region(1),
            kind: ProgramPointKind::Exit,
        },
        now.clone(),
    );
    let fact = Proposition::condition_is(
        StoredConditionTerm::written_address_equal(&returned, &Address::null()),
        false,
    );
    let spelled = {
        let _points = SynthesisRecordedPointsScope::enter(&recorded_states);
        synthesize_surface_proposition_at_entry_and_post(
            &fact,
            ParameterBinding::default(),
            &now,
            &now,
        )
    }
    .expect("the returned pointer must be spelled where `q` held it");
    assert!(
        format!("{spelled:?}").contains(&format!("{exit:?}")),
        "the pointer must be read at the point that introduced it: {spelled:?}"
    );
    let lowered = relower_written_proposition_with_states(&spelled, &now, &now, &recorded_states)
        .expect("the spelling must lower through its recorded state");
    assert_eq!(
        crate::kernel::proof::proposition_identity_key(&lowered),
        crate::kernel::proof::proposition_identity_key(&fact),
        "the spelling must name the pointer `q` held"
    );
}

#[test]
fn scalar_model_field_lookup_keeps_the_selected_integer_declaration() {
    use crate::kernel::{
        AlgebraicValue, ExecutionValue, KernelTermExport, KernelType, ResourceFieldValues,
        StoredResourceField,
    };

    let _session = crate::kernel::VerificationSession::enter();
    let [selected, sibling] = [930_021, 930_022].map(Variable);
    let format = MachineIntegerType::UInt64;
    let root = KernelTerm::variable(KernelType::Program(format.program_type()), selected);
    let boxed = |value| StoredResourceField::Input(AlgebraicValue::Program(value));
    let fields = ResourceFieldValues::from_stored([
        StoredResourceField::Program(ExecutionValue::Shared(root.clone()).into()),
        boxed(format.symbolic_value(sibling)),
        boxed(
            format
                .symbolic_value(selected)
                .complete_word(Address::symbolic(selected)),
        ),
        boxed(ProgramValue::from_written_bool(OldMachineTerm::var(
            selected,
        ))),
    ]);

    assert_eq!(fields.retained_program_slot(0).unwrap().root(), Some(&root));
    let exports = KernelTermExport::machine_export_count();
    assert_eq!(scalar_model_field_variable(&fields, 0), Some(selected));
    assert_eq!(scalar_model_field_variable(&fields, 1), Some(sibling));
    assert_eq!(scalar_model_field_variable(&fields, 2), None);
    assert_eq!(scalar_model_field_variable(&fields, 3), None);
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}

#[test]
fn entry_model_raising_uses_the_binder_that_minted_the_field() {
    use crate::kernel::{
        AlgebraicTerm, AlgebraicTermNode, AlgebraicValue, Resource, ResourceContext, ResourceFact,
        ResourceFieldSchema, ResourceFieldType, ResourceInstance, TypeParameterName,
        model_fields::{ModelFieldOrigin, ModelMint},
    };

    let _session = crate::kernel::VerificationSession::enter();
    let identity = crate::kernel::InstanceId::from_variable(Variable(930_011));
    let model_variable = Variable(930_012);
    let model = AlgebraicTerm {
        algebraic_type: TypeParameterName::intern("Tree").algebraic_type(),
        node: AlgebraicTermNode::Variable(model_variable),
    };
    let size = Variable(930_013);
    let schema = ResourceFieldSchema::new(vec![
        (
            "model".into(),
            ResourceFieldType::Algebraic(model.algebraic_type.clone()),
        ),
        (
            "size".into(),
            ResourceFieldType::Program(ProgramType::Int32),
        ),
    ])
    .unwrap();
    let instance = ResourceInstance::new(
        identity,
        "tree".into(),
        vec![].into(),
        schema,
        vec![
            AlgebraicValue::Algebraic(model.clone()),
            AlgebraicValue::Program(crate::kernel::int32(OldMachineTerm::var(size))),
        ]
        .into(),
    )
    .unwrap();
    let entry = ExecutionState::new().with_resource_context(
        ResourceContext::new().unchecked_with_fact(ResourceFact::own(Resource::Instance(instance))),
    );
    let _entry = SynthesisEntryScope(SYNTHESIS_ENTRY_STATE.with(|slot| slot.replace(Some(entry))));
    let mut current = ExecutionState::new();
    current.record_model_field_origins(
        [(model_variable, "model"), (size, "size")]
            .into_iter()
            .enumerate()
            .map(|(field_index, (variable, field))| {
                (
                    variable,
                    ModelFieldOrigin {
                        identity,
                        field: field.into(),
                        field_index,
                        minted_by: ModelMint::ContractEntry { owner: "t".into() },
                        minted_at: None,
                        mint_id: None,
                        holder: None,
                    },
                )
            }),
    );
    let model = synthesize_surface_algebraic(
        &model,
        ParameterBinding::default(),
        &current,
        &BTreeMap::new(),
    )
    .unwrap();
    let size = synthesize_scalar_model_field(size, &current).unwrap();
    for (raised, name) in [(model, "model"), (size, "size")] {
        let SyntaxTerm::Old(inner) = raised else {
            panic!("the entry field must raise through old: {raised:?}");
        };
        assert!(
            matches!(*inner, SyntaxTerm::ResourceField(ref access)
                if access.owner == "t" && access.field == name),
            "{inner:?}"
        );
    }
}

#[test]
fn a_mint_is_named_at_the_innermost_transition_that_made_it_in_any_recording_order() {
    // A statement (region 2) whose call (region 3) mints `call`; a loop
    // whose head mints `head`, whose body (region 4) mints `body`, and whose
    // exit joins `join`. Each mint is named by the narrowest recorded
    // transition whose span of the path's log holds it, so the recording
    // order does not matter.
    use crate::kernel::model_fields::MintId;
    let mint = |index: u64| MintId::for_test(931_000 + index);
    let (call, head, body, join) = (mint(1), mint(2), mint(3), mint(4));
    let after = |state: &ExecutionState, minted: MintId| {
        let mut state = state.clone();
        state.record_mint(Some(minted), []);
        state
    };
    let at = |region, kind| ProgramPointSelector::from(ProgramPointRef { region, kind });
    let entry = ExecutionState::new();
    let called = after(&entry, call);
    let headed = after(&called, head);
    let bodied = after(&headed, body);
    let exited = after(&headed, join);
    let points = [
        (
            at(CodeRegionRef::Region(2), ProgramPointKind::Entry),
            &entry,
        ),
        (
            at(CodeRegionRef::Region(3), ProgramPointKind::Entry),
            &entry,
        ),
        (
            at(CodeRegionRef::Region(3), ProgramPointKind::Exit),
            &called,
        ),
        (
            at(CodeRegionRef::Region(2), ProgramPointKind::Exit),
            &called,
        ),
        (at(CodeRegionRef::Loop(0), ProgramPointKind::Entry), &called),
        (at(CodeRegionRef::Loop(0), ProgramPointKind::Head), &headed),
        (
            at(CodeRegionRef::Region(4), ProgramPointKind::Entry),
            &headed,
        ),
        (
            at(CodeRegionRef::Region(4), ProgramPointKind::Exit),
            &bodied,
        ),
        (at(CodeRegionRef::Loop(0), ProgramPointKind::Exit), &exited),
    ];
    let expected = [
        (call, at(CodeRegionRef::Region(3), ProgramPointKind::Exit)),
        (head, at(CodeRegionRef::Loop(0), ProgramPointKind::Head)),
        (body, at(CodeRegionRef::Region(4), ProgramPointKind::Exit)),
        (join, at(CodeRegionRef::Loop(0), ProgramPointKind::Exit)),
    ];
    // Entries first, then the exits forwards and backwards.
    let (entries, exits): (Vec<_>, Vec<_>) = points.iter().partition(|(selector, _)| {
        matches!(
            selector,
            ProgramPointSelector::ProgramPoint(ProgramPointRef {
                kind: ProgramPointKind::Entry,
                ..
            })
        )
    });
    for exits in [exits.clone(), exits.into_iter().rev().collect()] {
        let mut recorded_states = RecordedStates::new();
        for (selector, state) in entries.iter().chain(&exits) {
            recorded_states.insert(selector.clone(), (*state).clone());
        }
        for (minted, selector) in &expected {
            assert_eq!(
                recorded_states
                    .minted_point(*minted)
                    .map(|(named, _)| named),
                Some(selector.clone()),
                "{minted:?}"
            );
        }
    }
    // A sibling path that made no mint names none of these.
    let mut sibling = RecordedStates::new();
    sibling.insert(
        at(CodeRegionRef::Region(3), ProgramPointKind::Entry),
        entry.clone(),
    );
    sibling.insert(at(CodeRegionRef::Region(3), ProgramPointKind::Exit), entry);
    assert!(sibling.minted_point(call).is_none());
}

#[test]
fn a_footprint_instance_raises_at_the_entry_that_holds_its_value() {
    use crate::kernel::{
        AlgebraicValue, InstanceId, Resource, ResourceContext, ResourceFact, ResourceFieldSchema,
        ResourceFieldType, ResourceInstance,
    };
    let identity = InstanceId::from_variable(Variable(930_151));
    let schema = ResourceFieldSchema::new(vec![(
        "size".into(),
        ResourceFieldType::Program(ProgramType::Int32),
    )])
    .unwrap();
    let instance = |size| {
        ResourceInstance::new(
            identity,
            "object".into(),
            vec![].into(),
            schema.clone(),
            vec![AlgebraicValue::Program(crate::kernel::int32(size))].into(),
        )
        .unwrap()
    };
    let held = instance(1);
    let remade = instance(1);
    assert_eq!(held, remade);
    assert!(!held.is_same_value(&remade));
    let state = ExecutionState::new().with_resource_context(
        ResourceContext::new().unchecked_with_fact(ResourceFact::own(Resource::Instance(held))),
    );
    let entry = ProgramPointSelector::from(ProgramPointRef {
        region: CodeRegionRef::Region(0),
        kind: ProgramPointKind::Entry,
    });
    let mut points = RecordedStates::new();
    points.bind_scope_name("o", identity, "object");
    points.insert(entry.clone(), state);
    let _points = SynthesisRecordedPointsScope::enter(&points);
    assert!(matches!(
        spell_instance_at_footprint_entry(&remade, entry.clone()),
        Some(ResourceSubject::At { selector, resource })
            if selector == entry
                && matches!(resource.as_ref(), ResourceSubject::Instance { name, .. } if name == "o")
    ));
    assert!(spell_instance_at_footprint_entry(&instance(2), entry).is_none());
}

#[test]
fn a_model_field_value_its_instance_no_longer_holds_is_spelled_where_it_was_introduced() {
    // A loop head replaces `o`'s model, so the earlier `o.size` value is
    // held by no current instance; it is spelled at the head that minted
    // it, by the point its mint recorded.
    use crate::kernel::{
        AlgebraicValue, Resource, ResourceContext, ResourceFact, ResourceFieldSchema,
        ResourceFieldType, ResourceInstance,
    };
    let identity = crate::kernel::InstanceId::from_variable(Variable(930_001));
    let (earlier, later) = (Variable(930_002), Variable(930_003));
    let schema = ResourceFieldSchema::new(vec![(
        "size".into(),
        ResourceFieldType::Program(ProgramType::Int32),
    )])
    .unwrap();
    let holding = |value: Variable| {
        let instance = ResourceInstance::new(
            identity,
            "object".into(),
            vec![].into(),
            schema.clone(),
            vec![AlgebraicValue::Program(crate::kernel::int32(
                OldMachineTerm::var(value),
            ))]
            .into(),
        )
        .unwrap();
        ExecutionState::new().with_resource_context(
            ResourceContext::new()
                .unchecked_with_fact(ResourceFact::own(Resource::Instance(instance))),
        )
    };
    // The loop's entry, and the head's state, which logs the head's mint.
    let mint = crate::kernel::model_fields::MintId::for_test(930_100);
    let entry = ExecutionState::new().with_memory(SymbolicMemory::new());
    let mut head = holding(earlier).with_memory(SymbolicMemory::new());
    let minted_at = head.observation_point_id();
    assert!(minted_at.is_some());
    let origin = |value, minted_at, mint_id| {
        (
            value,
            crate::kernel::model_fields::ModelFieldOrigin {
                identity,
                field: "size".into(),
                field_index: 0,
                minted_by: crate::kernel::model_fields::ModelMint::LoopHead,
                minted_at,
                mint_id,
                holder: None,
            },
        )
    };
    head.record_mint(Some(mint), [origin(earlier, minted_at, Some(mint))]);
    let point = |index| {
        ProgramPointSelector::from(ProgramPointRef {
            region: CodeRegionRef::Region(index),
            kind: ProgramPointKind::Exit,
        })
    };
    // The path goes on from the head, and mints `later` after it.
    let mut now = holding(later);
    now.record_model_field_origins([
        origin(earlier, minted_at, Some(mint)),
        origin(later, None, None),
    ]);
    let mut recorded_states = RecordedStates::new();
    // The proof names the instance `o` before the loop, so every point the
    // path records has it in scope.
    recorded_states.bind_scope_name("o", identity, "object");
    let head_point = ProgramPointSelector::from(ProgramPointRef {
        region: CodeRegionRef::Loop(0),
        kind: ProgramPointKind::Head,
    });
    recorded_states.insert(
        ProgramPointRef {
            region: CodeRegionRef::Loop(0),
            kind: ProgramPointKind::Entry,
        },
        entry,
    );
    recorded_states.insert(head_point.clone(), head.clone());
    // The body's first entry shares the head's point id and is recorded
    // after it; the mint stays named at the head.
    recorded_states.insert(point(0), head);
    recorded_states.insert(point(1), now.clone());
    let fact = Proposition::condition_is(
        raw_machine_comparison(
            MachineIntegerType::Int32,
            CompareRelation::Equal,
            &OldMachineTerm::var(earlier),
            &OldMachineTerm::constant(5),
        ),
        true,
    );
    let spelled = {
        let _points = SynthesisRecordedPointsScope::enter(&recorded_states);
        synthesize_surface_proposition_at_entry_and_post(
            &fact,
            ParameterBinding::default(),
            &now,
            &now,
        )
    }
    .expect("the earlier field value must be spelled where its instance held it");
    let SyntaxProposition::Comparison { left, .. } = &spelled else {
        panic!("the fact must be spelled as a comparison: {spelled:?}");
    };
    let SyntaxTerm::At {
        selector,
        expression,
    } = left
    else {
        panic!("the earlier field value must be read at a recorded point: {spelled:?}");
    };
    assert_eq!(selector, &head_point);
    assert!(
        matches!(expression.as_ref(), SyntaxTerm::ResourceField(field) if field.field == "size"),
        "the value must be spelled as the instance's field: {spelled:?}"
    );
}

#[test]
fn a_variable_a_later_mint_draws_again_is_spelled_by_the_instance_that_holds_it_now() {
    // An interface join in a loop body draws `value` for an instance the
    // body later consumes; the loop's exit join then draws the same, now
    // dead, variable for `c`. The path holds `value` in `c`, so it is
    // spelled `c.size`, not by the consumed instance's earlier mint.
    use crate::kernel::model_fields::{MintId, ModelFieldOrigin, ModelMint};
    use crate::kernel::{
        AlgebraicValue, Resource, ResourceContext, ResourceFact, ResourceFieldSchema,
        ResourceFieldType, ResourceInstance,
    };
    let held = crate::kernel::InstanceId::from_variable(Variable(930_201));
    let consumed = crate::kernel::InstanceId::from_variable(Variable(930_202));
    let value = Variable(930_203);
    let schema = ResourceFieldSchema::new(vec![(
        "size".into(),
        ResourceFieldType::Program(ProgramType::Int32),
    )])
    .unwrap();
    let instance = ResourceInstance::new(
        held,
        "object".into(),
        vec![].into(),
        schema,
        vec![AlgebraicValue::Program(crate::kernel::int32(
            OldMachineTerm::var(value),
        ))]
        .into(),
    )
    .unwrap();
    let mut now = ExecutionState::new().with_resource_context(
        ResourceContext::new().unchecked_with_fact(ResourceFact::own(Resource::Instance(instance))),
    );
    let origin = |identity, mint| {
        (
            value,
            ModelFieldOrigin {
                identity,
                field: "size".into(),
                field_index: 0,
                minted_by: ModelMint::Join,
                minted_at: None,
                mint_id: Some(mint),
                holder: None,
            },
        )
    };
    let (inner, exit) = (MintId::for_test(930_210), MintId::for_test(930_211));
    now.record_mint(Some(inner), [origin(consumed, inner)]);
    now.record_mint(Some(exit), [origin(held, exit)]);
    assert_eq!(
        now.model_field_origin(value).map(|origin| origin.identity),
        Some(held)
    );
    // A binding outside execution keeps the origin the path recorded.
    let mut bound = now.clone();
    bound.record_model_field_origins([origin(consumed, inner)]);
    assert_eq!(
        bound
            .model_field_origin(value)
            .map(|origin| origin.identity),
        Some(held)
    );
    let mut recorded_states = RecordedStates::new();
    recorded_states.bind_scope_name("c", held, "object");
    let fact = Proposition::condition_is(
        raw_machine_comparison(
            MachineIntegerType::Int32,
            CompareRelation::Equal,
            &OldMachineTerm::var(value),
            &OldMachineTerm::constant(5),
        ),
        true,
    );
    let spelled = {
        let _points = SynthesisRecordedPointsScope::enter(&recorded_states);
        synthesize_surface_proposition_at_entry_and_post(
            &fact,
            ParameterBinding::default(),
            &now,
            &now,
        )
    }
    .expect("the value the path holds in `c` must be spelled");
    let SyntaxProposition::Comparison { left, .. } = &spelled else {
        panic!("the fact must be spelled as a comparison: {spelled:?}");
    };
    assert!(
        matches!(left, SyntaxTerm::ResourceField(field) if field.owner == "c" && field.field == "size"),
        "the value must be spelled as `c.size`: {spelled:?}"
    );
}

#[test]
fn recorded_cells_name_a_value_at_the_newest_point_that_held_it() {
    // A value two stores put in a cell, between which a store overwrote
    // it, is named at the newer of the two points that recorded it there,
    // the one point the raise selects; a value no cell held has none.
    let cell = Address::new(
        AddressBase::Concrete("cell-introduced".into()),
        AddressOffset::constant(0),
    );
    let value = OldMachineTerm::var(Variable(940_001));
    let point = |index| {
        ProgramPointSelector::from(ProgramPointRef {
            region: CodeRegionRef::Region(index),
            kind: ProgramPointKind::Exit,
        })
    };
    let entry = SymbolicMemory::new()
        .with_block("cell-introduced", 4)
        .store(cell.clone(), int32(1));
    let first = entry
        .clone()
        .store(cell.clone(), crate::kernel::int32(value.clone()));
    let overwritten = first.clone().store(cell.clone(), int32(9));
    let again = overwritten
        .clone()
        .store(cell, crate::kernel::int32(value.clone()));
    let mut recorded_states = RecordedStates::new();
    for (index, memory) in [entry, first, overwritten, again].into_iter().enumerate() {
        recorded_states.insert(point(index), ExecutionState::new().with_memory(memory));
    }
    let selected = |term: &OldMachineTerm| {
        recorded_states
            .newest_point_holding_cell_integer(MachineOperandView::Old(term))
            .map(|(selector, _)| selector.clone())
    };
    assert_eq!(selected(&value), Some(point(3)));
    assert_eq!(selected(&OldMachineTerm::var(Variable(940_002))), None);
}

#[test]
fn allocation_result_names_survive_reassignment_and_follow_state_scope() {
    let function =
        crate::languages::c::syntax::parse_function("void f() { int32* p; p = malloc(4); p = 0; }")
            .unwrap();
    let layout = crate::surface::lowering::SourceExecutionLayout::for_function(&function).unwrap();
    let region = layout
        .source_path_region(&[SourcePathStep::Statement(1)], ProgramPointKind::Exit)
        .unwrap();
    let point = ProgramPointRef {
        region: CodeRegionRef::Region(region),
        kind: ProgramPointKind::Exit,
    };
    let first = Address::new(AddressBase::Heap(989_030), AddressOffset::constant(0));
    let second = Address::new(AddressBase::Heap(989_031), AddressOffset::constant(0));
    let state = |pointer: &Address| {
        ExecutionState::new().with_local(
            crate::kernel::BindingName::Local(crate::kernel::LocalBindingId::new(
                crate::kernel::LocalFunctionId::new(None, "f".into()),
                false,
                0,
                Some("p".into()),
            )),
            ProgramValue::typed_pointer(pointer.clone(), ProgramType::Int32Pointer),
        )
    };
    let mut retained_states = RecordedStates::new().with_source_layout(layout);
    assert!(retained_states.region_allocation(&point.region).is_err());
    retained_states.insert(point.clone(), state(&first));
    let sibling = retained_states.clone();
    assert_eq!(
        retained_states.allocation_result(&first),
        Some(point.region.clone())
    );
    let current = state(&Address::null());
    let raised = {
        let _points = SynthesisRecordedPointsScope::enter(&retained_states);
        synthesize_surface_pointer_expression(
            &first,
            ParameterBinding::default(),
            &current,
            &BTreeMap::new(),
        )
    };
    assert_eq!(
        raised,
        Some(SyntaxTerm::RegionAllocation(point.region.clone()))
    );
    let surface = SyntaxProposition::Comparison {
        left: SyntaxTerm::RegionAllocation(point.region.clone()),
        operator: ComparisonOperator::Equal,
        right: SyntaxTerm::QualifiedC {
            name: "allocation_under_test".to_owned(),
            lowered: ProgramExpression::value(ProgramValue::typed_pointer(
                first.clone(),
                ProgramType::Int32Pointer,
            )),
        },
    };
    let lowered =
        relower_written_proposition_with_states(&surface, &current, &current, &retained_states)
            .unwrap();
    // Lowering is structural: the two spellings of one allocation keep
    // their comparison, which checking decides.
    assert_eq!(
        lowered,
        Proposition::condition_is(
            StoredConditionTerm::written_address_equal(&first.clone(), &first.clone()),
            true
        )
    );
    retained_states.insert(point.clone(), state(&second));
    assert!(retained_states.allocation_result(&first).is_none());
    assert_eq!(
        retained_states.allocation_result(&second),
        Some(point.region.clone())
    );
    assert_eq!(
        sibling.allocation_result(&first),
        Some(point.region.clone())
    );
    retained_states.remove(&point);
    assert!(retained_states.allocation_result(&second).is_none());
}

#[test]
fn a_character_view_of_an_allocation_raises_through_void_pointer() {
    let function =
        crate::languages::c::syntax::parse_function("void f() { int32* p; p = malloc(4); }")
            .unwrap();
    let layout = crate::surface::lowering::SourceExecutionLayout::for_function(&function).unwrap();
    let region = layout
        .source_path_region(&[SourcePathStep::Statement(1)], ProgramPointKind::Exit)
        .unwrap();
    let point = ProgramPointRef {
        region: CodeRegionRef::Region(region),
        kind: ProgramPointKind::Exit,
    };
    let allocation = Address::new(AddressBase::Heap(989_040), AddressOffset::constant(0));
    let state = ExecutionState::new().with_local(
        crate::kernel::BindingName::Local(crate::kernel::LocalBindingId::new(
            crate::kernel::LocalFunctionId::new(None, "f".into()),
            false,
            0,
            Some("p".into()),
        )),
        ProgramValue::typed_pointer(allocation.clone(), ProgramType::Int32Pointer),
    );
    let mut retained_states = RecordedStates::new().with_source_layout(layout);
    retained_states.insert(point.clone(), state);
    let current = ExecutionState::new();
    let raise = |view: ProgramType| {
        let _points = SynthesisRecordedPointsScope::enter(&retained_states);
        let ProgramValue::Pointer(pointer) = ProgramValue::typed_pointer(allocation.clone(), view)
        else {
            unreachable!("a typed pointer")
        };
        raise_predicate_pointer_argument(
            &pointer,
            ParameterBinding::default(),
            &current,
            &BTreeMap::new(),
        )
        .unwrap()
    };
    // The allocation's own view keeps its region's name.
    assert_eq!(
        raise(ProgramType::Int32Pointer),
        SyntaxTerm::RegionAllocation(point.region.clone())
    );
    // A byte view is the C conversion through `void *`, which lowers at the
    // byte view; the region's name alone lowers at `int32 *`.
    let bytes = raise(ProgramType::UInt8Pointer);
    assert_ne!(bytes, SyntaxTerm::RegionAllocation(point.region.clone()));
    let comparison = |left: SyntaxTerm| SyntaxProposition::Comparison {
        left,
        operator: ComparisonOperator::Equal,
        right: SyntaxTerm::QualifiedC {
            name: "bytes_under_test".to_owned(),
            lowered: ProgramExpression::value(ProgramValue::typed_pointer(
                allocation.clone(),
                ProgramType::UInt8Pointer,
            )),
        },
    };
    relower_written_proposition_with_states(
        &comparison(bytes),
        &current,
        &current,
        &retained_states,
    )
    .unwrap();
    let error = relower_written_proposition_with_states(
        &comparison(SyntaxTerm::RegionAllocation(point.region.clone())),
        &current,
        &current,
        &retained_states,
    )
    .unwrap_err();
    assert!(error.contains("incompatible pointer comparison"), "{error}");
}

#[test]
fn boolean_calls_conditionals_and_equalities_round_trip_in_both_polarities() {
    let file = parser::parse("function positive(x: int32) -> Bool { x > 0 } function choose(flag: Bool, x: int32) -> Bool { if flag { positive(x) } else { false } }").unwrap();
    let flag = crate::kernel::StoredConditionTerm::variable(Variable(9001));
    let x = OldMachineTerm::var(Variable(9002));
    let state = ExecutionState::new()
        .with_local("flag", ProgramValue::of_stored_bool(flag.clone()))
        .with_local("x", crate::kernel::int32(x.clone()));
    use crate::kernel::{KernelTerm, KernelTermImport, KernelType, StoredConditionTerm};
    let x = KernelTermImport::default().machine(MachineIntegerType::Int32, &x);
    let flag = flag.kernel_operand();
    let positive = KernelTerm::fixture_call(KernelType::Bool, "positive".into(), vec![x.clone()]);
    let chosen = KernelTerm::fixture_call(KernelType::Bool, "choose".into(), vec![flag.clone(), x]);
    let yes = KernelTerm::boolean_literal(true);
    let no = KernelTerm::boolean_literal(false);
    let negated = KernelTerm::boolean_if_raw([positive.clone(), no.clone(), yes.clone()]);
    for root in [
        yes.clone(),
        no.clone(),
        flag.clone(),
        positive.clone(),
        chosen,
        KernelTerm::boolean_if([flag, positive.clone(), no.clone()]),
        KernelTerm::boolean_equal([positive, negated]),
        KernelTerm::boolean_equal_raw([yes, no]),
    ] {
        for truth in [false, true] {
            let retained = Proposition::condition_is(
                StoredConditionTerm::from_root(root.clone()).unwrap(),
                truth,
            );
            let surface =
                synthesize_surface_proposition(&retained, ParameterBinding::default(), &state)
                    .expect("retained Bool fact spelling");
            assert!(!root.has_cached_native_argument());
            let lowered = crate::surface::proof::fixed_state_proofs::lower_fixed_state_proposition_retaining_requirements(
                &surface, &PureFactContext::new(), ContractEnvironment::new(&ProgramValueBindings::new(), &BTreeMap::new()),
                FixedStateFrame::new(&state, &state, None, &RecordedStates::new()),
                SpecDefinitions::new(&PredicateEnvironment::new(&[]), &ClickFunctionEnvironment::new(file.click_function_definitions())),
                FixedStateLoweringOptions::default(),
            ).unwrap().0;
            if let Some((literal, expected)) = retained.literal_condition() {
                let (printed_literal, printed_truth) =
                    lowered.literal_condition().expect("Boolean literal");
                assert_eq!(
                    printed_literal == printed_truth,
                    literal == expected,
                    "{surface:?}"
                );
            } else {
                assert_eq!(lowered, retained, "{surface:?}");
            }
        }
    }
}

#[test]
fn wide_boolean_argument_raises_its_nested_call_without_exporting_the_condition() {
    use crate::kernel::{
        KernelTerm, KernelTermImport, KernelType, PureFunctionArgument, StoredConditionTerm,
        VerificationSession,
    };
    let _session = VerificationSession::enter();
    let inner = KernelTerm::fixture_call(KernelType::Bool, "ready".into(), vec![]);
    let word =
        PureFunctionArgument::Value(ProgramValue::from_written_bool(OldMachineTerm::BoolCast {
            to: MachineIntegerType::UInt32,
            value: StoredConditionTerm::from_root(inner.clone()).unwrap(),
        }));
    let outer = KernelTerm::fixture_call(
        KernelType::Bool,
        "accepts".into(),
        vec![KernelTermImport::default().argument(&word)],
    );
    let state = ExecutionState::new();
    let binding = ParameterBinding::default();
    let names = BTreeMap::new();
    let call = raise_kernel_term(&outer, binding, &state, &names).unwrap();
    assert_eq!(
        diagnostics::describe_contract_expression(&call),
        "accepts(ready())"
    );
    assert!(!inner.has_cached_native_argument());
    let argument = synthesize_legacy_call_argument(&word, binding, &state, &names).unwrap();
    assert_eq!(
        diagnostics::describe_contract_expression(&argument),
        "ready()"
    );
    assert!(!inner.has_cached_native_argument());
}

#[test]
fn generic_call_spelling_reparses_to_the_same_concrete_and_nested_instance() {
    let declarations = "spec enum Wrapped<T> { Value(T) } function holds<T>(wrapped: Wrapped<T>, value: T) -> Bool { true }";
    for arguments in [
        "Wrapped<int32>::Value(x), x",
        "Wrapped<Wrapped<int32>>::Value(Wrapped<int32>::Value(x)), Wrapped<int32>::Value(x)",
    ] {
        let source = format!(
            "{declarations} theorem probe(x: int32) {{ requires holds({arguments}); ensures true; }}"
        );
        let file = parser::parse(&source).unwrap();
        let state = ExecutionState::new()
            .with_local("x", crate::kernel::test_terms::int32_variable_value(99001));
        let values = ProgramValueBindings::from([(
            "x".to_string(),
            crate::kernel::test_terms::int32_variable_value(99001),
        )]);
        let lower = |proposition: &SyntaxProposition| {
            crate::surface::proof::fixed_state_proofs::lower_fixed_state_proposition_retaining_requirements(
                proposition, &PureFactContext::new(), ContractEnvironment::new(&values, &BTreeMap::new()),
                FixedStateFrame::new(&state, &state, None, &RecordedStates::new()),
                SpecDefinitions::new(&PredicateEnvironment::new(&[]), &ClickFunctionEnvironment::with_algebraic_types(file.click_function_definitions(), file.algebraic_type_definitions())),
                FixedStateLoweringOptions::default(),
            ).unwrap().0
        };
        let Requirement::Proposition(written) = &file.theorem_definitions()[0].requires()[0] else {
            panic!("requirement");
        };
        let original = lower(written);
        let spelled =
            synthesize_surface_proposition(&original, ParameterBinding::default(), &state)
                .expect("generic instance spelling");
        let text = crate::surface::printing::source_click_proposition(&spelled);
        assert!(!text.contains("::<"), "{text}");
        let reparsed = parser::parse(&format!(
            "{declarations} theorem probe(x: int32) {{ requires {text}; ensures true; }}"
        ))
        .unwrap();
        let Requirement::Proposition(written_again) =
            &reparsed.theorem_definitions()[0].requires()[0]
        else {
            panic!("requirement");
        };
        assert_eq!(lower(written_again), original, "{text}");
    }
}

#[test]
fn pointee_layout_spells_a_field_load_at_its_byte_offset() {
    // A C++ receiver uses a byte pointer internally, with its 16-byte
    // nominal object layout retained separately. `p + 8` is not its field.
    let layout = crate::languages::interface::RecordLayout::from_explicit_fields(
        vec![
            (
                "header".into(),
                InterfaceType::UInt64(crate::languages::c::target::LongRank::LongLong),
                0,
                8,
            ),
            ("side".into(), InterfaceType::Int32, 8, 4),
        ],
        16,
        8,
    )
    .unwrap();
    let parameter = crate::languages::interface::ImportedParameter::new(
        InterfaceType::UInt8Pointer,
        "p".into(),
        None,
    )
    .with_pointee_struct_layout("Square".into(), layout);
    assert!(parameter.struct_layout().is_none());
    let pointer = Address::new(
        AddressBase::Concrete("square".into()),
        AddressOffset::constant(0),
    );
    let value = ProgramValue::typed_pointer(pointer.clone(), ProgramType::UInt8Pointer);
    let state = ExecutionState::new().with_local("p", value.clone());
    let arguments = [ProgramExpression::value(value)];
    let parameters = [parameter];
    let load = synthesize_parameter_field_load(
        &pointer.offset_by_bytes(8),
        ProgramType::Int32,
        ParameterBinding::new(&parameters, &arguments),
        &state,
    )
    .expect("a pointer parameter's nominal layout names its field");
    let expected = SyntaxProposition::Defined {
        expression: SyntaxTerm::ProgramExpression(ProgramExpression::TypedLoad {
            pointer: Box::new(ProgramExpression::PointerOffsetBytes {
                pointer: Box::new(ProgramExpression::Variable("p".into())),
                bytes: 8.into(),
            }),
            value_type: ProgramType::Int32,
            volatile: false,
            pointee_constant: false,
            access_class: None,
            source: Default::default(),
        }),
    };
    let surface = SyntaxProposition::Defined { expression: load };
    assert_eq!(
        crate::surface::printing::source_click_proposition(&surface),
        "defined(p->side)"
    );
    assert_eq!(
        relower_written_proposition(&surface, &state),
        relower_written_proposition(&expected, &state)
    );
    assert!(relower_written_proposition(&surface, &state).is_ok());

    // Once the function reassigns `p`, `p->side` reads through the new
    // pointer, so the passed pointer's field is not spelled that way.
    let other = ProgramValue::typed_pointer(
        Address::new(
            AddressBase::Concrete("other".into()),
            AddressOffset::constant(0),
        ),
        ProgramType::UInt8Pointer,
    );
    let reassigned = ExecutionState::new().with_local("p", other);
    assert!(
        synthesize_parameter_field_load(
            &pointer.offset_by_bytes(8),
            ProgramType::Int32,
            ParameterBinding::new(&parameters, &arguments),
            &reassigned,
        )
        .is_none()
    );
}

/// The parameter naming index selects the same parameter the scan over
/// every parameter does: the first in order whose argument the read is a
/// constant distance from and whose name still holds that argument. Two
/// parameters passed one pointer spell its field by the first; once that
/// one is reassigned, by the second. Two integer parameters passed one word
/// name it by the first.
#[test]
fn parameter_naming_index_picks_the_scan_s_parameter() {
    let _session = crate::kernel::VerificationSession::enter();
    let layout = crate::languages::interface::RecordLayout::from_explicit_fields(
        vec![("side".into(), InterfaceType::Int32, 0, 4)],
        4,
        4,
    )
    .unwrap();
    let pointer_parameter = |name: &str| {
        crate::languages::interface::ImportedParameter::new(
            InterfaceType::UInt8Pointer,
            name.into(),
            None,
        )
        .with_pointee_struct_layout("Cell".into(), layout.clone())
    };
    let shared = Address::new(
        AddressBase::Concrete("shared".into()),
        AddressOffset::constant(0),
    );
    let unrelated = Address::new(
        AddressBase::Concrete("unrelated".into()),
        AddressOffset::constant(0),
    );
    let shared_value = ProgramValue::typed_pointer(shared.clone(), ProgramType::UInt8Pointer);
    let unrelated_value = ProgramValue::typed_pointer(unrelated, ProgramType::UInt8Pointer);
    let term = OldMachineTerm::var(Variable(1_204_771));
    let word = MachineIntegerType::Int32
        .value_from_term(term.clone())
        .expect("written test value");
    let parameters = [
        pointer_parameter("r"),
        pointer_parameter("p"),
        pointer_parameter("q"),
        crate::languages::interface::ImportedParameter::new(InterfaceType::Int32, "a".into(), None),
        crate::languages::interface::ImportedParameter::new(InterfaceType::Int32, "b".into(), None),
    ];
    let arguments = [
        ProgramExpression::value(unrelated_value.clone()),
        ProgramExpression::value(shared_value.clone()),
        ProgramExpression::value(shared_value.clone()),
        ProgramExpression::value(word.clone()),
        ProgramExpression::value(word.clone()),
    ];
    let naming = std::sync::Arc::new(crate::surface::ParameterNaming::new(
        &parameters,
        &arguments,
    ));
    let scan = ParameterBinding::new(&parameters, &arguments);
    let indexed = scan.with_naming(&naming);
    let entry = ExecutionState::new()
        .with_local("r", unrelated_value.clone())
        .with_local("p", shared_value.clone())
        .with_local("q", shared_value);
    let reassigned = entry.clone().with_local("p", unrelated_value);
    let spelled = |binding, state: &ExecutionState| {
        let load = synthesize_parameter_field_load(&shared, ProgramType::Int32, binding, state)
            .expect("a pointer parameter names its field");
        crate::surface::printing::source_click_proposition(&SyntaxProposition::Defined {
            expression: load,
        })
    };
    for binding in [scan, indexed] {
        assert_eq!(spelled(binding, &entry), "defined(p->side)");
        assert_eq!(spelled(binding, &reassigned), "defined(q->side)");
        assert_eq!(
            crate::surface::diagnostics::describe_parameter_bitvector(&term, binding).as_deref(),
            Some("a")
        );
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.7s in the parallel gate"]
fn mathematical_constant_goals_keep_structure_and_type() {
    use crate::kernel::IntegerTerm;
    let c = IntegerTerm::constant_i64;
    let pairs = [
        (c(1), c(1)),
        (IntegerTerm::Add(c(1).into(), c(1).into()), c(2)),
        (IntegerTerm::Add(c(1).into(), c(1).into()), c(3)),
        (
            IntegerTerm::Add(c(2147483647).into(), c(1).into()),
            c(2147483648),
        ),
        (IntegerTerm::Subtract(c(1).into(), c(1).into()), c(0)),
        (IntegerTerm::Multiply(c(3).into(), c(2).into()), c(6)),
        (IntegerTerm::Negate(c(1).into()), c(-1)),
        (
            IntegerTerm::Negate(IntegerTerm::Negate(c(1).into()).into()),
            c(1),
        ),
        (
            IntegerTerm::TruncatingQuotient(c(-7).into(), c(3).into()),
            c(-2),
        ),
        (
            IntegerTerm::TruncatingRemainder(c(-7).into(), c(3).into()),
            c(-1),
        ),
    ];
    for (left, right) in pairs {
        for operator in [
            crate::kernel::IntegerComparisonOperator::Equal,
            crate::kernel::IntegerComparisonOperator::NotEqual,
            crate::kernel::IntegerComparisonOperator::LessThan,
            crate::kernel::IntegerComparisonOperator::LessEqual,
            crate::kernel::IntegerComparisonOperator::GreaterThan,
            crate::kernel::IntegerComparisonOperator::GreaterEqual,
        ] {
            for truth in [false, true] {
                let goal = Proposition::condition_is(
                    operator.written(left.clone().into(), right.clone().into()),
                    truth,
                );
                let state = ExecutionState::new();
                let surface =
                    synthesize_surface_proposition(&goal, ParameterBinding::default(), &state)
                        .unwrap();
                let text = crate::surface::printing::source_click_proposition(&surface);
                assert_eq!(
                    relower_written_proposition(&surface, &state).unwrap(),
                    goal,
                    "{text}"
                );
                let file = parser::parse(&format!(
                    "theorem probe() {{ requires {text}; ensures true; }}"
                ))
                .unwrap();
                let Requirement::Proposition(parsed) = &file.theorem_definitions()[0].requires()[0]
                else {
                    panic!()
                };
                assert_eq!(
                    relower_written_proposition(parsed, &state).unwrap(),
                    goal,
                    "{text}"
                );
            }
        }
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.8s in the parallel gate"]
fn unified_terms_round_trip_nested_calls_and_mixed_integer_arguments() {
    let declarations = "function positive(x: int32) -> Bool { x > 0 } function foo(x: int32) -> Integer { to_integer(x) } function foo_wide(x: int64) -> Integer { to_integer(x) } function bar(x: Integer) -> Integer { x + 1 }";
    for expression in [
        "to_integer(x) + foo(x)",
        "foo(positive(x) as int32)",
        "foo((if foo(x) + 1 < foo(x) { true } else { false }) as int32)",
        "foo((if foo(x) + 1 <= foo(x) { true } else { false }) as int32)",
        "foo((if foo(x) + 1 > foo(x) { true } else { false }) as int32)",
        "foo((if foo(x) + 1 >= foo(x) { true } else { false }) as int32)",
        "foo((if foo(x) + 1 == foo(x) { true } else { false }) as int32)",
        "foo((if foo(x) + 1 != foo(x) { true } else { false }) as int32)",
        "foo_wide(positive(x) as int64)",
        "to_integer(positive(x) as uint64) + foo(x)",
        "foo((if x > 0 { true } else { false }) as int32)",
        "foo((if x > 0 { positive(x) } else { false }) as int32)",
        "to_integer(positive(x) as uint8) + foo(x)",
        "to_integer(positive(x) as int16) + foo(x)",
        "foo(to_int32(foo(x)))",
        "foo_wide(to_int64(foo(x) + 1))",
        "to_integer(to_uint64(foo(x))) + foo(x)",
        "to_integer(x as uint32) + foo(x)",
        "to_integer(x as int8) + foo(x)",
        "to_integer(x as uint8) + foo(x)",
        "to_integer(x as int64) + foo(x)",
        "to_integer(x as uint64) + foo(x)",
        "bar(foo(x) + 1) * (foo(x) - 2)",
        "-foo(x)",
        "foo(x + 1)",
        "foo(if x > 0 { x + 1 } else { x - 1 })",
        "foo(if positive(x) { x } else { 0 })",
        "foo_wide(if x > 0 { x as int64 } else { 0i64 })",
        "foo(x * 2)",
        "foo(x / 2)",
        "foo((x / 2) % 3)",
        "if foo(x) < 0 { foo(x) + 1 } else { foo(x) - 1 }",
        "foo(x ^ 1)",
        "foo(x << 1)",
        "foo(x >> 1)",
        "foo(x << (x as int64))",
        "foo(x >> (x as uint64))",
        "foo_wide((x as int64) << x)",
        "foo_wide((x as int64) >> (x as uint32))",
        "foo(~x)",
        "foo_wide(x as int64)",
        "foo_wide((x as uint32) as int64)",
        "foo_wide((x as int64) + 1i64)",
        "foo_wide((x as int128) as int64)",
    ] {
        let source = format!(
            "{declarations} theorem probe(x: int32) {{ requires {expression} == 0; ensures true; }}"
        );
        let file = parser::parse(&source).unwrap();
        let value = crate::kernel::test_terms::int32_variable_value(99002);
        let state = ExecutionState::new().with_local("x", value.clone());
        let values = ProgramValueBindings::from([("x".to_string(), value)]);
        let lower = |proposition: &SyntaxProposition| {
            crate::surface::proof::fixed_state_proofs::lower_fixed_state_proposition_retaining_requirements(
                proposition, &PureFactContext::new(), ContractEnvironment::new(&values, &BTreeMap::new()),
                FixedStateFrame::new(&state, &state, None, &RecordedStates::new()),
                SpecDefinitions::new(&PredicateEnvironment::new(&[]), &ClickFunctionEnvironment::new(file.click_function_definitions())),
                FixedStateLoweringOptions::default(),
            ).unwrap().0
        };
        let Requirement::Proposition(written) = &file.theorem_definitions()[0].requires()[0] else {
            panic!("requirement")
        };
        let original = lower(written);
        let raised = synthesize_surface_proposition(&original, ParameterBinding::default(), &state)
            .unwrap_or_else(|| panic!("shared term spelling: {expression}"));
        let text = crate::surface::printing::source_click_proposition(&raised);
        let call_name = if expression.contains("foo_wide(") {
            "foo_wide("
        } else {
            "foo("
        };
        assert!(text.contains(call_name), "opaque call must survive: {text}");
        let reparsed = parser::parse(&format!(
            "{declarations} theorem probe(x: int32) {{ requires {text}; ensures true; }}"
        ))
        .unwrap();
        let Requirement::Proposition(written) = &reparsed.theorem_definitions()[0].requires()[0]
        else {
            panic!("requirement")
        };
        let restored = lower(written);
        assert_eq!(restored, original, "{expression} => {text}");
    }
}

#[test]
fn unified_certificate_terms_raise_and_lower_by_identity() {
    use crate::kernel::{KernelIntegerOperator as Op, KernelTerm, KernelType};
    use crate::surface::lowering::lower_surface_integer_term;
    let variable = Variable(99003);
    let a = KernelTerm::variable(KernelType::Integer, variable);
    let names = (BTreeMap::<_, String>::from([(variable, "a".into())]))
        .into_iter()
        .map(|(var, name)| (var, SurfaceBinder::from(name)))
        .collect::<BTreeMap<_, _>>();
    let bindings = PersistentBinderMap::default().with_inserted(
        "a",
        crate::kernel::SpecIntegerExpression::Term(
            crate::kernel::IntegerTerm::Variable(variable).into(),
        ),
    );
    let one = KernelTerm::integer_literal(1.into());
    for op in [Op::Add, Op::Subtract, Op::Multiply, Op::Negate] {
        let children = if op == Op::Negate {
            vec![a.clone()]
        } else {
            vec![a.clone(), one.clone()]
        };
        let term = KernelTerm::integer_operation(op, children).unwrap();
        let surface = raise_kernel_term(
            &term,
            ParameterBinding::default(),
            &ExecutionState::new(),
            &names,
        )
        .unwrap();
        assert_eq!(
            lower_surface_integer_term(&surface, &bindings).unwrap(),
            term
        );
    }
}

fn local_read_test_address(name: &str) -> Address {
    Address::new(
        AddressBase::Concrete(format!("local:{name}")),
        AddressOffset::constant(0),
    )
}

fn local_test_read_operand(claim: &Proposition, value_type: ProgramType) -> OldMachineTerm {
    let term = if let Some((crate::kernel::IntegerComparisonOperator::LessEqual, [left, _], true)) =
        claim.written_integer_comparison()
    {
        let crate::kernel::IntegerTerm::Machine(observation) = left.as_ref() else {
            panic!("expected an exact Integer observation: {left:?}");
        };
        assert_eq!(observation.ty().program_type(), value_type);
        observation.value().clone()
    } else if let Some((_, _, [left, _], true)) = claim.written_machine_comparison() {
        left.clone()
    } else {
        panic!("read comparison: {claim:?}");
    };
    if let Some((source, operand)) = term.narrow_widening32_operand()
        && source.program_type() == value_type
    {
        return operand.clone();
    }
    term
}

fn local_read_test_store(
    state: &ExecutionState,
    pointer: &Address,
    value_type: ProgramType,
    bits: u32,
) -> ExecutionState {
    let value = match value_type {
        ProgramType::Int8 => crate::kernel::int8(OldMachineTerm::narrow_constant(
            MachineIntegerType::Int8,
            u128::from(bits & 0xff),
        )),
        ProgramType::UInt8 => crate::kernel::uint8(OldMachineTerm::narrow_constant(
            MachineIntegerType::UInt8,
            u128::from(bits & 0xff),
        )),
        ProgramType::Int16 => ProgramValue::from_bitvector_term(
            ProgramType::Int16,
            OldMachineTerm::narrow_constant(MachineIntegerType::Int16, u128::from(bits & 0xffff)),
        )
        .expect("typed halfword fixture"),
        ProgramType::UInt16 => ProgramValue::from_bitvector_term(
            ProgramType::UInt16,
            OldMachineTerm::narrow_constant(MachineIntegerType::UInt16, u128::from(bits & 0xffff)),
        )
        .expect("typed halfword fixture"),
        ProgramType::Int32 => crate::kernel::test_terms::int32_literal_value(bits),
        ProgramType::UInt32 => ProgramValue::UInt32(
            crate::kernel::RetainedUInt32::from_written_word(OldMachineTerm::uint32_constant(bits)),
        ),
        ProgramType::Int64 => ProgramValue::int64_literal(i64::from(bits)),
        ProgramType::UInt64 => ProgramValue::uint64_literal(u64::from(bits)),
        ProgramType::Int128 | ProgramType::UInt128 => {
            let format = MachineIntegerType::from_program_type(value_type).unwrap();
            format
                .constant_value(
                    crate::kernel::MachineIntegerConstant::from_bits(
                        format.format(),
                        u128::from(bits),
                    )
                    .unwrap(),
                )
                .unwrap()
        }
        _ => unreachable!("indexed local test type"),
    };
    state
        .clone()
        .with_memory(state.memory().clone().store(pointer.clone(), value))
}

fn local_read_test_claim(value_type: ProgramType) -> SyntaxProposition {
    let limit = match value_type {
        ProgramType::UInt32 => ProgramValue::UInt32(
            crate::kernel::RetainedUInt32::from_written_word(OldMachineTerm::uint32_constant(20)),
        ),
        ProgramType::Int64 => ProgramValue::int64_literal(20),
        ProgramType::UInt64 => ProgramValue::uint64_literal(20),
        _ => int32(20),
    };
    SyntaxProposition::Comparison {
        left: SyntaxTerm::CUnary {
            operand: Box::new(SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                "p".into(),
            ))),
            op: CUnaryOp::TypedLoad(TypedLoadShape {
                value_type,
                volatile: false,
                pointee_constant: false,
                access_class: None,
                source: Default::default(),
            }),
        },
        operator: ComparisonOperator::LessEqual,
        right: SyntaxTerm::ProgramExpression(ProgramExpression::value(limit)),
    }
}

#[test]
fn exact_read_raises_at_its_own_point_when_another_point_has_equal_memory() {
    let _session = crate::kernel::VerificationSession::enter();
    let slot = local_read_test_address("slot");
    let state = ExecutionState::new()
        .with_memory(SymbolicMemory::new().with_block("local:slot", 4))
        .with_local(
            "p",
            ProgramValue::typed_pointer(slot.clone(), ProgramType::Int32Pointer),
        );
    let first = local_read_test_store(&state, &slot, ProgramType::Int32, 7);
    let second = local_read_test_store(&first, &slot, ProgramType::Int32, 7);
    assert_eq!(first.memory(), second.memory());

    let mut claim = local_read_test_claim(ProgramType::Int32);
    let SyntaxProposition::Comparison { left, .. } = &mut claim else {
        unreachable!("test comparison");
    };
    *left = SyntaxTerm::Exact(Box::new(left.clone()));
    let exact = relower_written_proposition(&claim, &first).unwrap();
    let read = &local_test_read_operand(&exact, ProgramType::Int32);
    let OldMachineTerm::MemoryLoad(point, ..) = read else {
        panic!("expected exact read: {read:?}");
    };
    assert!(point.is_exact_read());
    assert_eq!(point.read_version_id(), first.program_point_id());
    assert_ne!(exact, relower_written_proposition(&claim, &second).unwrap());

    let selector = ProgramPointSelector::test_entry("first".into());
    let mut points = RecordedStates::new();
    points.insert(selector.clone(), first);
    let _points = SynthesisRecordedPointsScope::enter(&points);
    let root = crate::kernel::KernelTermImport::default().machine(MachineIntegerType::Int32, read);
    let raised = raise_kernel_term(
        &root,
        ParameterBinding::default(),
        &second,
        &BTreeMap::new(),
    )
    .expect("the exact read has a recorded point");
    // At `first` the place's ordinary read selects `first` itself, the same
    // read key as the exact read, so the read is spelled plainly there: the
    // spelling depends on the read's key, not on its selection kind.
    assert!(
        matches!(&raised, SyntaxTerm::At { selector: at, expression }
        if at == &selector && !matches!(expression.as_ref(), SyntaxTerm::Exact(_)))
    );
    let SyntaxProposition::Comparison { left, .. } = &mut claim else {
        unreachable!("test comparison");
    };
    *left = raised;
    assert_eq!(
        relower_written_proposition_with_states(&claim, &second, &second, &points),
        Ok(exact)
    );
}

#[test]
fn ordinary_indexed_integer_reads_select_the_write_on_their_own_path() {
    check_local_read_versions(ProgramType::Int8, ProgramType::UInt8);
    check_local_read_versions(ProgramType::UInt8, ProgramType::Int8);
    check_local_read_versions(ProgramType::Int16, ProgramType::UInt16);
    check_local_read_versions(ProgramType::UInt16, ProgramType::Int16);
    check_local_read_versions(ProgramType::UInt8, ProgramType::Int32);
    check_local_read_versions(ProgramType::Int32, ProgramType::UInt8);
    check_local_read_versions(ProgramType::Int32, ProgramType::UInt32);
    check_local_read_versions(ProgramType::UInt32, ProgramType::Int32);
    check_local_read_versions(ProgramType::Int64, ProgramType::Int32);
    check_local_read_versions(ProgramType::UInt64, ProgramType::UInt32);
    check_local_read_versions(ProgramType::Int128, ProgramType::UInt128);
    check_local_read_versions(ProgramType::UInt128, ProgramType::Int128);
}

fn check_local_read_versions(value_type: ProgramType, disjoint_type: ProgramType) {
    let _session = crate::kernel::VerificationSession::enter();
    let pointer_type = match value_type {
        ProgramType::Int8 => ProgramType::Int8Pointer,
        ProgramType::UInt8 => ProgramType::UInt8Pointer,
        ProgramType::Int16 => ProgramType::Int16Pointer,
        ProgramType::UInt16 => ProgramType::UInt16Pointer,
        ProgramType::Int32 => ProgramType::Int32Pointer,
        ProgramType::UInt32 => ProgramType::UInt32Pointer,
        ProgramType::Int64 => ProgramType::Int64Pointer,
        ProgramType::UInt64 => ProgramType::UInt64Pointer,
        ProgramType::Int128 => ProgramType::Int128Pointer,
        ProgramType::UInt128 => ProgramType::UInt128Pointer,
        _ => unreachable!("indexed local test type"),
    };
    let slot = local_read_test_address("slot");
    let other = local_read_test_address("other");
    let load_kind = crate::kernel::LoadKind::of_type(value_type).unwrap();
    let start = ExecutionState::new()
        .with_memory(
            SymbolicMemory::new()
                .with_block("local:slot", value_type.byte_width())
                .with_block("local:other", disjoint_type.byte_width()),
        )
        .with_local("p", ProgramValue::typed_pointer(slot.clone(), pointer_type));
    let left_write = local_read_test_store(&start, &slot, value_type, 7);
    let right_write = local_read_test_store(&start, &slot, value_type, 7);
    let left = local_read_test_store(&left_write, &other, disjoint_type, 1);
    let right = local_read_test_store(&right_write, &other, disjoint_type, 1);
    assert_eq!(left.memory(), right.memory());
    assert_ne!(
        left_write.program_point_id(),
        right_write.program_point_id()
    );

    let claim = local_read_test_claim(value_type);
    let selectors = [
        ProgramPointSelector::test_entry("left_write".into()),
        ProgramPointSelector::test_entry("right_write".into()),
    ];
    let mut points = RecordedStates::new();
    points.insert(selectors[0].clone(), left_write.clone());
    points.insert(selectors[1].clone(), right_write.clone());
    let _points = SynthesisRecordedPointsScope::enter(&points);

    let mut roots = Vec::new();
    for (reader, write, other_path, selector) in [
        (&left, &left_write, &right, &selectors[0]),
        (&right, &right_write, &left, &selectors[1]),
    ] {
        let lowered = relower_written_proposition(&claim, reader).unwrap();
        let read = &local_test_read_operand(&lowered, value_type);
        let OldMachineTerm::MemoryLoad(point, _, kind) = read else {
            panic!("ordinary {value_type:?} read: {read:?}");
        };
        assert_eq!(*kind, load_kind);
        assert_eq!(point.id(), write.program_point_id());
        let root = crate::kernel::KernelTermImport::default().machine(
            MachineIntegerType::from_program_type(value_type).unwrap(),
            read,
        );
        let (selected, address, kind) = crate::kernel::MachineOperandView::Shared(&root)
            .written_read_parts()
            .expect("the lowered operand retains its selected read");
        assert_eq!(selected.id(), write.program_point_id());
        assert_eq!(address, &slot);
        assert_eq!(kind, load_kind);
        let raised = raise_kernel_term(
            &root,
            ParameterBinding::default(),
            other_path,
            &BTreeMap::new(),
        )
        .expect("a named version has an ordinary read spelling");
        assert!(matches!(&raised, SyntaxTerm::At { selector: at, .. } if at == selector));
        let mut replay = claim.clone();
        let SyntaxProposition::Comparison { left, .. } = &mut replay else {
            unreachable!("test comparison")
        };
        *left = raised;
        assert_eq!(
            relower_written_proposition_with_states(&replay, other_path, other_path, &points),
            Ok(lowered)
        );
        roots.push(root);
    }
    assert_ne!(roots[0], roots[1]);

    let repeated = local_read_test_store(&left, &slot, value_type, 7);
    assert_eq!(left.memory(), repeated.memory());
    assert_eq!(
        repeated
            .program_point()
            .indexed_integer_version(&slot, load_kind)
            .unwrap()
            .id(),
        repeated.program_point_id()
    );
    let mismatched = local_read_test_store(&left, &slot, disjoint_type, 7);
    assert!(
        mismatched
            .program_point()
            .indexed_integer_version(&slot, load_kind)
            .is_none(),
        "a write with a different load kind ends the prior version"
    );

    let possibly_aliasing =
        local_read_test_store(&left, &Address::symbolic(Variable(981_640)), value_type, 9);
    assert!(
        possibly_aliasing
            .program_point()
            .indexed_integer_version(&slot, load_kind)
            .is_none(),
        "an unclassified store cannot keep an indexed version"
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.9s in the parallel gate"]
fn ordinary_indexed_integer_read_work_is_bounded_as_path_grows() {
    check_local_read_work(ProgramType::Int8, ProgramType::UInt8);
    check_local_read_work(ProgramType::Int16, ProgramType::UInt16);
    check_local_read_work(ProgramType::UInt16, ProgramType::Int16);
    check_local_read_work(ProgramType::UInt8, ProgramType::Int32);
    check_local_read_work(ProgramType::Int32, ProgramType::UInt32);
    check_local_read_work(ProgramType::UInt32, ProgramType::Int32);
    check_local_read_work(ProgramType::Int64, ProgramType::Int32);
    check_local_read_work(ProgramType::UInt64, ProgramType::UInt32);
    check_local_read_work(ProgramType::Int128, ProgramType::UInt128);
    check_local_read_work(ProgramType::UInt128, ProgramType::Int128);
}

#[test]
fn whole_static_read_selects_and_replays_its_recorded_store() {
    let _session = crate::kernel::VerificationSession::enter();
    let scalar = SymbolicMemory::global_pointer("counter");
    let other = SymbolicMemory::global_pointer("other_counter");
    let ty = ProgramType::Int32;
    let entry = ExecutionState::new()
        .with_memory(
            SymbolicMemory::new()
                .with_block(scalar.base.clone(), 4)
                .with_block(other.base.clone(), 4),
        )
        .with_local(
            "p",
            ProgramValue::typed_pointer(scalar.clone(), ProgramType::Int32Pointer),
        )
        .begin_function_entry_memory();
    let written = local_read_test_store(&entry, &scalar, ty, 7);
    let claim = local_read_test_claim(ty);
    let expected = relower_written_proposition(&claim, &written).unwrap();
    let read = &local_test_read_operand(&expected, ty);
    let OldMachineTerm::MemoryLoad(point, _, crate::kernel::LoadKind::Int32) = read else {
        panic!("whole static read: {read:?}");
    };
    assert_eq!(point.read_version_id(), written.program_point_id());

    let work = [1, 8, 64, 256].map(|count| {
        let mut reader = written.clone();
        for value in 0..count {
            reader = local_read_test_store(&reader, &other, ty, value);
        }
        let (lowered, work) = crate::instrumentation::measure_deterministic_work(|| {
            relower_written_proposition(&claim, &reader).unwrap()
        });
        assert_eq!(lowered, expected);
        work
    });
    assert!(work.iter().all(|units| *units <= work[0] + 8), "{work:?}");

    let replaced = local_read_test_store(&written, &scalar, ty, 7);
    assert_eq!(written.memory(), replaced.memory());
    assert_ne!(
        relower_written_proposition(&claim, &replaced).unwrap(),
        expected
    );
    let selector = ProgramPointSelector::test_entry("written".into());
    let mut points = RecordedStates::new();
    points.insert(selector.clone(), written.clone());
    let _points = SynthesisRecordedPointsScope::enter(&points);
    let root = crate::kernel::KernelTermImport::default().machine(MachineIntegerType::Int32, read);
    let raised = raise_kernel_term(
        &root,
        ParameterBinding::default(),
        &replaced,
        &BTreeMap::new(),
    )
    .expect("the earlier static read has a recorded spelling");
    assert!(matches!(&raised, SyntaxTerm::At { selector: at, .. } if at == &selector));
    let mut replay = claim;
    let SyntaxProposition::Comparison { left, .. } = &mut replay else {
        unreachable!("test comparison");
    };
    *left = raised;
    assert_eq!(
        relower_written_proposition_with_states(&replay, &replaced, &replaced, &points),
        Ok(expected)
    );

    let partial = local_read_test_store(&written, &scalar, ProgramType::UInt8, 7);
    assert!(
        partial
            .program_point()
            .ordinary_typed_version(&scalar, ty)
            .is_none()
    );

    let alias = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(0));
    let may_alias = local_read_test_store(&written, &alias, ty, 9);
    assert!(
        may_alias
            .program_point()
            .ordinary_typed_version(&scalar, ty)
            .is_none()
    );
}

#[test]
fn ordinary_fixed_offset_read_keeps_its_version_across_sibling_stores() {
    let _session = crate::kernel::VerificationSession::enter();
    let left = local_read_test_address("pair");
    let right = left.with_offset(AddressOffset::constant(4));
    let ty = ProgramType::Int32;
    let entry = ExecutionState::new()
        .with_memory(SymbolicMemory::new().with_block("local:pair", 8))
        .with_local(
            "p",
            ProgramValue::typed_pointer(right.clone(), ProgramType::Int32Pointer),
        );
    let written = local_read_test_store(&entry, &right, ty, 7);
    let selector = ProgramPointSelector::test_entry("written".into());
    let mut points = RecordedStates::new();
    points.insert(selector.clone(), written.clone());
    let _points = SynthesisRecordedPointsScope::enter(&points);
    let claim = local_read_test_claim(ty);

    let mut work = Vec::new();
    for count in [4, 64, 1024] {
        let mut reader = written.clone();
        for value in 0..count {
            reader = local_read_test_store(&reader, &left, ty, value);
        }
        let ((lowered, map_work), proof_work) =
            crate::instrumentation::measure_deterministic_work(|| {
                crate::persistent::measure_persistent_work(|| {
                    relower_written_proposition(&claim, &reader).unwrap()
                })
            });
        let read = &local_test_read_operand(&lowered, ty);
        let OldMachineTerm::MemoryLoad(point, address, crate::kernel::LoadKind::Int32) = read
        else {
            panic!("expected a typed read: {read:?}");
        };
        assert_eq!(address.as_ref(), &right);
        assert_eq!(point.read_version_id(), written.program_point_id());
        work.push((proof_work, map_work));

        let root =
            crate::kernel::KernelTermImport::default().machine(MachineIntegerType::Int32, read);
        let raised =
            raise_kernel_term(&root, ParameterBinding::default(), &entry, &BTreeMap::new())
                .expect("a recorded fixed-offset read has a spelling");
        assert!(matches!(&raised, SyntaxTerm::At { selector: at, .. } if at == &selector));
        let mut replay = claim.clone();
        let SyntaxProposition::Comparison { left, .. } = &mut replay else {
            unreachable!("test comparison")
        };
        *left = raised;
        assert_eq!(
            relower_written_proposition_with_states(&replay, &entry, &entry, &points),
            Ok(lowered)
        );
    }
    let (proof_work, map_work) = work[0];
    assert!(
        work.iter()
            .all(|&(proof, map)| proof <= proof_work + 64 && map <= map_work + 256),
        "read work grew with sibling stores: {work:?}"
    );
}

fn check_local_read_work(value_type: ProgramType, disjoint_type: ProgramType) {
    let _session = crate::kernel::VerificationSession::enter();
    let pointer_type = match value_type {
        ProgramType::Int8 => ProgramType::Int8Pointer,
        ProgramType::UInt8 => ProgramType::UInt8Pointer,
        ProgramType::Int16 => ProgramType::Int16Pointer,
        ProgramType::UInt16 => ProgramType::UInt16Pointer,
        ProgramType::Int32 => ProgramType::Int32Pointer,
        ProgramType::UInt32 => ProgramType::UInt32Pointer,
        ProgramType::Int64 => ProgramType::Int64Pointer,
        ProgramType::UInt64 => ProgramType::UInt64Pointer,
        ProgramType::Int128 => ProgramType::Int128Pointer,
        ProgramType::UInt128 => ProgramType::UInt128Pointer,
        _ => unreachable!("indexed local test type"),
    };
    let slot = local_read_test_address("slot");
    let other = local_read_test_address("other");
    let start = ExecutionState::new()
        .with_memory(
            SymbolicMemory::new()
                .with_block("local:slot", value_type.byte_width())
                .with_block("local:other", disjoint_type.byte_width()),
        )
        .with_local("p", ProgramValue::typed_pointer(slot.clone(), pointer_type));
    let claim = local_read_test_claim(value_type);
    let mut work = Vec::new();
    for (earlier, later) in [(4, 4), (64, 4), (1024, 4), (4, 64), (4, 1024)] {
        // Grow the history of overwritten values and the disjoint suffix
        // independently. Every sample names a new version on its own path.
        let mut before = start.clone();
        for i in 0..earlier {
            before = local_read_test_store(&before, &slot, value_type, i);
        }
        let write = local_read_test_store(&before, &slot, value_type, 0x80);
        let mut reader = write.clone();
        for i in 0..later {
            reader = local_read_test_store(&reader, &other, disjoint_type, i);
        }
        let ((lowered, map_work), proof_work) =
            crate::instrumentation::measure_deterministic_work(|| {
                crate::persistent::measure_persistent_work(|| {
                    relower_written_proposition(&claim, &reader).unwrap()
                })
            });
        assert!(
            matches!(local_test_read_operand(&lowered, value_type), OldMachineTerm::MemoryLoad(point, _, _)
            if point.id() == write.program_point_id())
        );
        work.push((proof_work, map_work));
    }
    let (first_proof_work, first_map_work) = work[0];
    // The terms and persistent-map keys for each version have fresh identities.
    // Allow a fixed amount of lookup variation as the history grows by 256x.
    assert!(
        work.iter()
            .all(|&(proof, map)| { proof <= first_proof_work + 64 && map <= first_map_work + 256 }),
        "lowering {value_type:?} grew with the execution history: {work:?}"
    );
}

#[test]
fn shared_scalar_load_raises_and_relowers_to_the_same_read_node() {
    let _session = crate::kernel::VerificationSession::enter();
    let pointer = Address::new(
        AddressBase::Concrete("shared-read-round-trip".into()),
        AddressOffset::constant(0),
    );
    let state = ExecutionState::new()
        .with_memory(SymbolicMemory::new().with_block("shared-read-round-trip", 4))
        .with_local(
            "p",
            ProgramValue::typed_pointer(pointer.clone(), ProgramType::Int32Pointer),
        );
    let raw = OldMachineTerm::read_named(
        state.program_point(),
        Box::new(pointer),
        crate::kernel::LoadKind::Int32,
    );
    let (_, descriptor) = crate::kernel::load_variable_for_term(&raw).unwrap();
    let root =
        crate::kernel::KernelTermImport::default().machine(MachineIntegerType::Int32, &descriptor);
    assert!(matches!(
        root.node(),
        crate::kernel::KernelTermNode::MemoryLoad { .. }
    ));
    let surface = raise_kernel_term(&root, ParameterBinding::default(), &state, &BTreeMap::new())
        .expect("read spelling");
    let claim = SyntaxProposition::Comparison {
        left: surface,
        operator: ComparisonOperator::LessEqual,
        right: SyntaxTerm::IntegerLiteral("20".into()),
    };
    let lowered = relower_written_proposition(&claim, &state).unwrap();
    let Some((_, _, [left, _], true)) = lowered.written_machine_comparison() else {
        panic!("read comparison")
    };
    // Both native lowering and checker observations enter the same structural
    // boundary; the test needs no special registered-name conversion.
    assert_eq!(
        crate::kernel::KernelTermImport::default().machine(MachineIntegerType::Int32, left),
        root
    );
    assert_eq!(
        crate::kernel::KernelTermImport::default()
            .machine_arithmetic(MachineIntegerType::Int32, left),
        Some(root)
    );
}

#[test]
fn equal_machine_reads_raise_and_replay_each_branches_local_declaration() {
    use crate::kernel::{
        LocalBindingId, LocalFunctionId, LocalStorageInstance, SharedMachineIntegerTerm,
    };
    let declarations = [
        ("left_cell", "left_pointer"),
        ("right_cell", "right_pointer"),
    ];
    for order in [[0, 1], [1, 0]] {
        let _session = crate::kernel::VerificationSession::enter();
        let state = ExecutionState::new().begin_function_entry_memory();
        let point = state.program_point();
        let branches = order.map(|i| {
            let (name, pointer_name) = declarations[i];
            let binding = LocalBindingId::new(
                LocalFunctionId::new(None, "machine_read".into()),
                false,
                0,
                Some(name.into()),
            );
            binding.initialize_program_type(ProgramType::Int32);
            let address = Address::new(
                AddressBase::AutomaticLocal {
                    binding,
                    instance: LocalStorageInstance::Implicit,
                },
                AddressOffset::constant(0),
            );
            let branch = state.clone().with_local(
                pointer_name,
                ProgramValue::typed_pointer(address.clone(), ProgramType::Int32Pointer),
            );
            let read =
                OldMachineTerm::read_named(point.clone(), address, crate::kernel::LoadKind::Int32);
            (
                SharedMachineIntegerTerm::intern(MachineIntegerType::Int32, read),
                branch,
                name,
            )
        });
        assert_eq!(branches[0].0, branches[1].0);
        // The diagnostic can relate branches by the common load identity while
        // each fact still raises with its own written declaration below.
        let [left, right] = branches
            .each_ref()
            .map(|(value, _, name)| Proposition::Predicate {
                name: (*name).into(),
                arguments: vec![crate::kernel::Term::Integer(
                    crate::kernel::IntegerTerm::Machine(value.clone()).into(),
                )],
            });
        assert_eq!(
            crate::surface::diagnostics::pure_facts_relevant_to(
                &left,
                std::slice::from_ref(&right)
            ),
            [right]
        );
        for (value, branch, name) in branches.into_iter().rev() {
            let base = Address::symbolic(Variable(1_008_521));
            let indexed = Address::new(
                base.base.clone(),
                AddressOffset::int32_scaled(value.clone(), 4),
            );
            let source_index = synthesis_element_index(&indexed, &base, 4).expect("source index");
            let (_, indexed_cell, indexed_kind) = source_index
                .operand_view()
                .written_read_point()
                .expect("written source index read");
            assert_eq!(indexed_kind, crate::kernel::LoadKind::Int32);
            let stored = crate::kernel::SharedIntegerTerm::intern(
                crate::kernel::IntegerTerm::Machine(value),
            );
            let crate::kernel::KernelTermNode::MachineObservation { operand: root, .. } =
                stored.root().node()
            else {
                panic!("stored Integer observation")
            };
            let assertion = |address: &Address, stage| {
                let AddressBase::AutomaticLocal { binding, .. } = &address.base else {
                    panic!("local declaration")
                };
                assert_eq!(binding.spelling(), Some(name), "{stage}");
            };
            assertion(&indexed_cell, "source pointer index");
            let (_, address, _) = crate::kernel::MachineOperandView::Shared(root)
                .written_read_point()
                .expect("selected read");
            assertion(&address, "original observation");
            let surface =
                raise_kernel_term(root, ParameterBinding::default(), &branch, &BTreeMap::new())
                    .expect("raise branch read");
            let claim = SyntaxProposition::Comparison {
                left: surface,
                operator: ComparisonOperator::LessEqual,
                right: SyntaxTerm::IntegerLiteral("20".into()),
            };
            let lowered = relower_written_proposition(&claim, &branch).expect("replay branch read");
            let Proposition::ConditionIs(condition, true) = &lowered else {
                panic!("lowered comparison")
            };
            let (_, _, [left, _]) = condition
                .producer_view()
                .comparison()
                .expect("retained comparison");
            let (_, address, _) = left.written_read_point().expect("retained branch read");
            assertion(&address, "retained replay operand");
            let Some((_, _, [left, _], true)) = lowered.written_machine_comparison() else {
                panic!("machine comparison")
            };
            let (_, address, _) = crate::kernel::MachineOperandView::Old(left)
                .written_read_point()
                .expect("lowered branch read");
            assertion(&address, "written replay operand");
        }
    }
}

#[test]
fn volatile_read_event_results_raise_and_lower_exactly() {
    let _session = crate::kernel::VerificationSession::enter();
    let state = ExecutionState::new();
    let values = [
        crate::kernel::test_terms::int32_variable_value(762001),
        ProgramValue::typed_pointer(
            Address::symbolic(Variable(762002)),
            ProgramType::Int32Pointer,
        ),
    ];
    let mut points = RecordedStates::new();
    points.record_read_event_values(3, values.iter());
    let _points = SynthesisRecordedPointsScope::enter(&points);
    for (event, value) in values.iter().enumerate() {
        let expression = synthesize_surface_value(value, ParameterBinding::default(), &state)
            .expect("event result spelling");
        let expected = SyntaxTerm::RegionResult(CodeRegionRef::Path(vec![
            SourcePathStep::Region(3),
            SourcePathStep::ReadEvent(event),
        ]));
        assert_eq!(expression, expected);
        let text = diagnostics::describe_contract_expression(&expression);
        assert_eq!(text, format!("region(3).read_event({event}).result"));
        let parsed = parser::parse(&format!(
            "theorem observed() {{ requires {text} == {text}; ensures true; }}"
        ))
        .unwrap();
        let Requirement::Proposition(claim) = &parsed.theorem_definitions()[0].requires()[0] else {
            panic!("parsed comparison");
        };
        assert_eq!(
            claim,
            &SyntaxProposition::Comparison {
                left: expected.clone(),
                operator: ComparisonOperator::Equal,
                right: expected,
            }
        );
        let lowered = relower_written_proposition_with_states(claim, &state, &state, &points)
            .expect("event result lowers");
        assert_eq!(
            points
                .region_result_value(&CodeRegionRef::Path(vec![
                    SourcePathStep::Region(3),
                    SourcePathStep::ReadEvent(event)
                ]))
                .unwrap(),
            value.clone().into()
        );
        let expected = match value {
            ProgramValue::Int32(term) => {
                let term = term.export_written_word().unwrap();
                Proposition::condition_is(
                    raw_machine_comparison(
                        crate::kernel::MachineIntegerType::Int32,
                        crate::kernel::CompareRelation::Equal,
                        &term,
                        &term,
                    ),
                    true,
                )
            }
            ProgramValue::Pointer(pointer) => Proposition::condition_is(
                StoredConditionTerm::written_address_equal(
                    &pointer.address().clone(),
                    &pointer.address().clone(),
                ),
                true,
            ),
            _ => unreachable!(),
        };
        assert_eq!(lowered, expected);
    }
}

#[test]
fn volatile_read_event_results_follow_state_branches() {
    let point = ProgramPointRef {
        region: CodeRegionRef::Region(3),
        kind: ProgramPointKind::Exit,
    };
    let old = crate::kernel::test_terms::int32_variable_value(762010);
    let next = crate::kernel::test_terms::int32_variable_value(762011);
    let mut ancestor = RecordedStates::new();
    ancestor.insert(point.clone(), ExecutionState::new());
    ancestor.record_read_event_values(3, std::iter::once(&old));
    let mut left = ancestor.clone();
    left.insert(point.clone(), ExecutionState::new());
    left.record_read_event_values(3, std::iter::once(&next));
    let mut right = ancestor.clone();
    right.insert(point, ExecutionState::new());
    right.record_read_event_values(3, std::iter::once(&next));
    let joined = left.common_descendant(&right, &ancestor).unwrap();
    assert_eq!(
        joined
            .region_result_value(&CodeRegionRef::Region(3))
            .unwrap(),
        next.clone().into()
    );
    assert!(joined.read_event_naming_value(&old).is_none());
    right.record_read_event_values(3, std::iter::once(&old));
    let disagreed = left.common_descendant(&right, &ancestor).unwrap();
    assert!(
        disagreed
            .region_result_value(&CodeRegionRef::Region(3))
            .is_err()
    );
    let interface = left.for_branch_interface(
        &joined,
        &ProgramPointRef {
            region: CodeRegionRef::Region(4),
            kind: ProgramPointKind::Entry,
        },
        &ExecutionState::new(),
    );
    assert!(
        interface
            .region_result_value(&CodeRegionRef::Region(3))
            .is_err()
    );
    assert_eq!(
        left.region_result_value(&CodeRegionRef::Region(3)).unwrap(),
        next.clone().into()
    );
    assert_eq!(
        ancestor
            .region_result_value(&CodeRegionRef::Region(3))
            .unwrap(),
        old.clone().into()
    );
}

#[test]
fn shared_arithmetic_raising_does_not_export_operand_trees() {
    use crate::kernel::{KernelTermExport, KernelTermImport};
    let _session = crate::kernel::VerificationSession::enter();
    let variable = Variable(993401);
    let native = OldMachineTerm::logical_machine_binary(
        MachineIntegerType::Int32,
        MachineBinaryOp::Add,
        OldMachineTerm::var(variable),
        OldMachineTerm::constant(1),
    );
    let root = KernelTermImport::default().machine(MachineIntegerType::Int32, &native);
    let state =
        ExecutionState::new().with_local("x", crate::kernel::int32(OldMachineTerm::var(variable)));
    let named_state = state
        .clone()
        .with_local("current", crate::kernel::int32(native.clone()));
    let named_exports = KernelTermExport::machine_export_count();
    assert_eq!(
        raise_kernel_term(
            &root,
            ParameterBinding::default(),
            &named_state,
            &BTreeMap::new()
        )
        .unwrap(),
        SyntaxTerm::ProgramExpression(ProgramExpression::Variable("current".into())),
        "a current local must be named before spelling its historical operands",
    );
    assert_eq!(KernelTermExport::machine_export_count(), named_exports);
    // Both roots and immediate child tags collide in the local-name index.
    // Exact matching must reject the earlier name before using the true holder.
    let outer = |value| {
        OldMachineTerm::logical_machine_binary(
            MachineIntegerType::Int32,
            MachineBinaryOp::Add,
            value,
            OldMachineTerm::constant(1),
        )
    };
    let nested = outer(native.clone());
    let nested_root = KernelTermImport::default().machine(MachineIntegerType::Int32, &nested);
    let collision_state = named_state
        .with_local(
            "a_collision",
            crate::kernel::int32(outer(outer(OldMachineTerm::var(Variable(993499))))),
        )
        .with_local("current_nested", crate::kernel::int32(nested));
    assert_eq!(
        raise_kernel_term(
            &nested_root,
            ParameterBinding::default(),
            &collision_state,
            &BTreeMap::new()
        )
        .unwrap(),
        SyntaxTerm::ProgramExpression(ProgramExpression::Variable("current_nested".into())),
    );
    assert_eq!(KernelTermExport::machine_export_count(), named_exports);
    let exports = KernelTermExport::machine_export_count();
    let surface =
        raise_kernel_term(&root, ParameterBinding::default(), &state, &BTreeMap::new()).unwrap();
    assert_eq!(KernelTermExport::machine_export_count(), exports);
    let written = SyntaxProposition::Comparison {
        left: surface,
        operator: ComparisonOperator::LessEqual,
        right: SyntaxTerm::ProgramExpression(ProgramExpression::value(int32(20))),
    };
    let lowered = relower_written_proposition(&written, &state).unwrap();
    let Proposition::ConditionIs(condition, true) = lowered else {
        panic!("comparison")
    };
    let view = crate::kernel::machine_integer::comparison::structural_boolean_comparison_view(
        condition.producer_view(),
    )
    .unwrap();
    assert_eq!(view.format, MachineIntegerType::Int32);
    assert_eq!(view.relation, crate::kernel::CompareRelation::LessEqual);
    assert_eq!(
        crate::kernel::KernelTerm::retained_machine_operand(
            view.format,
            view.operands[0].operand_view()
        ),
        root
    );
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.6s in the parallel gate"]
fn common_machine_calls_round_trip_source_with_nested_arguments_and_casts() {
    check_common_machine_call_formats(&[
        (MachineIntegerType::Int32, "int32"),
        (MachineIntegerType::UInt32, "uint32"),
        (MachineIntegerType::Int64, "int64"),
        (MachineIntegerType::UInt64, "uint64"),
    ]);
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: complete ten-format call reconstruction sweep"]
fn common_machine_calls_round_trip_source_with_all_native_formats() {
    check_common_machine_call_formats(&[
        (MachineIntegerType::Int8, "int8"),
        (MachineIntegerType::UInt8, "uint8"),
        (MachineIntegerType::Int16, "int16"),
        (MachineIntegerType::UInt16, "uint16"),
        (MachineIntegerType::Int32, "int32"),
        (MachineIntegerType::UInt32, "uint32"),
        (MachineIntegerType::Int64, "int64"),
        (MachineIntegerType::UInt64, "uint64"),
        (MachineIntegerType::Int128, "int128"),
        (MachineIntegerType::UInt128, "uint128"),
    ]);
}

fn check_common_machine_call_formats(formats: &[(MachineIntegerType, &str)]) {
    use crate::kernel::{KernelTermExport, KernelTermNode};
    for &(format, spelling) in formats {
        let _session = crate::kernel::VerificationSession::enter();
        let declarations = format!(
            "function inner(x: int32) -> int32 {{ x }} function outer(x: int32) -> {spelling} {{ x as {spelling} }}"
        );
        let file = parser::parse(&declarations).unwrap();
        let variable = crate::kernel::test_terms::int32_variable_value(995900);
        let state = ExecutionState::new().with_local("x", variable.clone());
        let values = ProgramValueBindings::from([("x".to_string(), variable)]);
        let parse_expression = |text: &str, result_type: &str| {
            let parsed = parser::parse(&format!(
                "{declarations} function probe(x: int32) -> {result_type} {{ {text} }}"
            ))
            .unwrap();
            parsed
                .click_function_definitions()
                .last()
                .unwrap()
                .body()
                .unwrap()
                .clone()
        };
        let lower = |expression: &SyntaxTerm| {
            let spec = crate::surface::lowering::elaborate_fixed_state_expression(
                expression,
                BTreeMap::new(),
                &state,
                None,
                values.clone(),
                values.clone(),
                None,
                &RecordedStates::new(),
                SpecDefinitions::new(
                    &PredicateEnvironment::new(&[]),
                    &ClickFunctionEnvironment::new(file.click_function_definitions()),
                ),
                BTreeSet::new(),
                BTreeMap::new(),
            )
            .unwrap_or_else(|error| {
                panic!(
                    "{spelling}: {}: {error}",
                    diagnostics::describe_contract_expression(expression)
                )
            });
            let (value, _) = crate::kernel::evaluate_checked_resource_value(
                &state,
                &spec,
                Some(&state),
                &PureFactContext::new(),
            )
            .unwrap();
            value.shared().expect("machine call producer").clone()
        };
        let mut expressions = vec![
            ("outer(x)", spelling),
            ("outer(inner(x))", spelling),
            ("outer(inner(x + 1))", spelling),
        ];
        if format.format().bits() <= 64 {
            expressions.push(("outer(x) as int64", "int64"));
            expressions.push(("(outer(inner(x)) as uint64) + 1u64", "uint64"));
        }
        for (expression, result_type) in expressions {
            let root = lower(&parse_expression(expression, result_type));
            let mut pending = vec![&root];
            let mut calls = 0;
            while let Some(node) = pending.pop() {
                if matches!(node.node(), KernelTermNode::Call { .. }) {
                    calls += 1;
                }
                pending.extend(node.children());
            }
            assert!(calls > 0, "{spelling}: {expression}");
            let exports = KernelTermExport::machine_export_count();
            let surface =
                raise_kernel_term(&root, ParameterBinding::default(), &state, &BTreeMap::new())
                    .unwrap();
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            let text = diagnostics::describe_contract_expression(&surface);
            let restored = lower(&parse_expression(&text, result_type));
            assert_eq!(restored, root, "{spelling}: {expression} => {text}");
            if format.format().bits() == 32 && expression.contains(" as ") {
                let legacy = KernelTermExport::machine(&root).unwrap();
                let surface = raise_old_word(
                    None,
                    &legacy,
                    ParameterBinding::default(),
                    &state,
                    &BTreeMap::new(),
                )
                .unwrap_or_else(|| panic!("legacy cast: {expression}"));
                let text = diagnostics::describe_contract_expression(&surface);
                let restored = lower(&parse_expression(&text, result_type));
                assert_eq!(restored, root, "legacy cast: {expression} => {text}");
            }
        }
    }
}

#[test]
fn range_fold_surface_preserves_scope_and_alpha_identity() {
    let _session = crate::kernel::VerificationSession::enter();
    let state = ExecutionState::new()
        .with_local("n", crate::kernel::test_terms::int32_variable_value(710003))
        .with_local(
            "__click_binder_0",
            crate::kernel::test_terms::int32_variable_value(710004),
        );
    for expression in [
        "(0..n).fold(0, |acc, item| { acc })",
        "(0..n).fold(__click_binder_0, |acc, item| { item })",
        "(0..n).fold(0, |acc, item| { (0..item).fold(acc, |a, i| { a }) })",
        "(0..n).fold(to_integer(0), |acc, item| { acc })",
        "(0u64..(n as uint64)).fold(to_integer(0), |acc, item| { acc })",
        "(let lo: Integer = 0; let hi: Integer = to_integer(n); (lo..hi).fold(to_integer(0), |acc, item| { acc }))",
    ] {
        let source = format!(
            "theorem probe(n: int32, __click_binder_0: int32) {{ requires {expression} == 0; ensures true; }}"
        );
        let parsed = parser::parse(&source).unwrap();
        let Requirement::Proposition(written) = &parsed.theorem_definitions()[0].requires()[0]
        else {
            panic!()
        };
        let lowered = relower_written_proposition(written, &state)
            .unwrap_or_else(|error| panic!("{expression}: {error}"));
        let spelled = synthesize_surface_proposition(&lowered, ParameterBinding::default(), &state)
            .unwrap_or_else(|| panic!("cannot spell {expression}"));
        let text = crate::surface::printing::source_click_proposition(&spelled);
        assert!(!text.contains('\0'));
        let reparsed = parser::parse(&format!(
            "theorem probe(n: int32, __click_binder_0: int32) {{ requires {text}; ensures true; }}"
        ))
        .unwrap();
        let Requirement::Proposition(spelled) = &reparsed.theorem_definitions()[0].requires()[0]
        else {
            panic!()
        };
        assert!(
            synthesized_surface_matches_proposition(
                spelled,
                &lowered,
                ParameterBinding::default(),
                &state
            ),
            "{expression}: {spelled:?}; restored: {:?}; original: {lowered:?}",
            relower_written_proposition(spelled, &state)
        );
    }
}

#[test]
fn range_fold_surface_keeps_written_binder_names() {
    let _session = crate::kernel::VerificationSession::enter();
    let state = ExecutionState::new()
        .with_local("n", crate::kernel::test_terms::int32_variable_value(710007))
        .with_local(
            "total",
            crate::kernel::test_terms::int32_variable_value(710008),
        );
    // The second fold's accumulator name is a local in scope, so it is
    // spelled fresh; its item keeps its name.
    for (expression, binders) in [
        ("(0..n).fold(0, |acc, item| { acc })", "|acc, item|"),
        ("(0..n).fold(to_integer(0), |sum, k| { sum })", "|sum, k|"),
        ("(0..n).fold(0, |total, k| { total })", ", k|"),
    ] {
        let source = format!(
            "theorem probe(n: int32, total: int32) {{ requires {expression} == 0; ensures true; }}"
        );
        let parsed = parser::parse(&source).unwrap();
        let Requirement::Proposition(written) = &parsed.theorem_definitions()[0].requires()[0]
        else {
            panic!()
        };
        let lowered = relower_written_proposition(written, &state)
            .unwrap_or_else(|error| panic!("{expression}: {error}"));
        let spelled = synthesize_surface_proposition(&lowered, ParameterBinding::default(), &state)
            .unwrap_or_else(|| panic!("cannot spell {expression}"));
        let text = crate::surface::printing::source_click_proposition(&spelled);
        assert!(text.contains(binders), "{expression}: {text}");
        assert!(!text.contains("|total"), "{expression}: {text}");
    }
}

#[test]
fn range_fold_surface_separates_integer_and_machine_binder_ids() {
    use crate::kernel::{IntegerRangeFoldIndex, IntegerTerm, SharedIntegerRangeEndpoint};
    let _session = crate::kernel::VerificationSession::enter();
    let id = Variable(710005);
    let n = OldMachineTerm::var(Variable(710006));
    let state = ExecutionState::new().with_local("n", crate::kernel::int32(n.clone()));
    let fold = IntegerTerm::RangeFold {
        index: IntegerRangeFoldIndex::Int32 {
            start: SharedIntegerRangeEndpoint::intern(OldMachineTerm::constant(0)),
            end: SharedIntegerRangeEndpoint::intern(n),
        },
        initial: IntegerTerm::constant_i64(0).into(),
        accumulator: id,
        item: id,
        body: IntegerTerm::Add(
            IntegerTerm::Variable(id).into(),
            IntegerTerm::from_machine(MachineIntegerType::Int32, OldMachineTerm::var(id))
                .unwrap()
                .into(),
        )
        .into(),
    };
    let proposition = Proposition::condition_is(
        crate::kernel::IntegerComparisonOperator::Equal
            .condition(fold, IntegerTerm::constant_i64(0)),
        true,
    );
    let spelled =
        synthesize_surface_proposition(&proposition, ParameterBinding::default(), &state).unwrap();
    assert!(
        synthesized_surface_matches_proposition(
            &spelled,
            &proposition,
            ParameterBinding::default(),
            &state
        ),
        "{spelled:?}"
    );
    assert!(folds::binder_name(true, id).is_none());
    assert!(folds::binder_name(false, id).is_none());
}

#[test]
fn common_match_surface_preserves_typed_binders_and_relowers_nested_results() {
    use crate::kernel::{AlgebraicValueType, KernelMatch};
    let _session = crate::kernel::VerificationSession::enter();
    let scrutinee =
        KernelMatch::test_scrutinee(vec![AlgebraicValueType::Program(ProgramType::Int32)]);
    let algebraic_values = PersistentBinderMap::from([(
        "payload".to_string(),
        crate::kernel::SpecAlgebraicExpression {
            algebraic_type: scrutinee.algebraic_type.clone(),
            node: crate::kernel::SpecAlgebraicExpressionNode::Variable(Variable(991900)),
        },
    )]);
    let values = ProgramValueBindings::from([
        (
            "payload".to_string(),
            ProgramValue::Parameter(Box::new(scrutinee.clone())),
        ),
        (
            "n".to_string(),
            crate::kernel::test_terms::int32_variable_value(991951),
        ),
    ]);
    let state = ExecutionState::new()
        .with_local("payload", ProgramValue::Parameter(Box::new(scrutinee)))
        .with_local("n", crate::kernel::test_terms::int32_variable_value(991951));
    let declarations = "spec enum MatchScope { Arm(int32) }
        function wrapped(x: int32) -> int32 { x }
        function keep(x: MatchScope) -> MatchScope { x }";
    for requirement in [
        "(match payload { MatchScope::Arm(item) => item }) == 0",
        "(match payload { MatchScope::Arm(item) => to_integer(item) }) == to_integer(0)",
        "(match payload { MatchScope::Arm(item) => MatchScope::Arm(item ^ 1) }) == payload",
        "(match payload { MatchScope::Arm(item) => MatchScope::Arm(item) }) == payload",
        "(match payload { MatchScope::Arm(item) => (0..n).fold(item, |acc, index| { acc }) }) == 0",
        "(0..n).fold(0, |acc, index| { match payload { MatchScope::Arm(item) => acc } }) == 0",
        "(match payload { MatchScope::Arm(item) => wrapped((0..n).fold(item, |acc, index| { wrapped(acc) })) }) == 0",
        "(0..n).fold(0, |acc, index| { wrapped(match payload { MatchScope::Arm(item) => acc ^ item }) }) == 0",
        "(match (match payload { MatchScope::Arm(item) => MatchScope::Arm(item ^ 1) }) { MatchScope::Arm(item) => MatchScope::Arm(item ^ 2) }) == payload",
        "keep(match payload { MatchScope::Arm(item) => MatchScope::Arm(wrapped(item)) }) == payload",
    ] {
        let source = format!(
            "{declarations} theorem probe(payload: MatchScope, n: int32) {{ requires {requirement}; ensures true; }}"
        );
        let file = parser::parse(&source).unwrap();
        let lower = |proposition: &SyntaxProposition| {
            crate::surface::proof::fixed_state_proofs::lower_fixed_state_proposition_retaining_requirements(
            proposition, &PureFactContext::new(), ContractEnvironment::new(&values, &BTreeMap::new()),
            FixedStateFrame::new(&state, &state, None, &RecordedStates::new()),
            SpecDefinitions::new(&PredicateEnvironment::new(&[]), &ClickFunctionEnvironment::with_algebraic_types(file.click_function_definitions(), file.algebraic_type_definitions())),
            FixedStateLoweringOptions { algebraic_values: Some(&algebraic_values), ..Default::default() },
        ).unwrap_or_else(|error| panic!("{requirement}: {proposition:?}: {error}")).0
        };
        let Requirement::Proposition(written) = &file.theorem_definitions()[0].requires()[0] else {
            panic!()
        };
        let original = lower(written);
        let spelled =
            synthesize_surface_proposition(&original, ParameterBinding::default(), &state)
                .unwrap_or_else(|| panic!("match spelling: {original:?}"));
        let text = crate::surface::printing::source_click_proposition(&spelled);
        assert!(!text.contains("binder("), "{requirement}: {text}");
        assert!(!text.contains('\0'));
        let parsed = parser::parse(&format!(
        "{declarations} theorem probe(payload: MatchScope, n: int32) {{ requires {text}; ensures true; }}"
    ))
    .unwrap();
        let Requirement::Proposition(written) = &parsed.theorem_definitions()[0].requires()[0]
        else {
            panic!()
        };
        let repeated = lower(written);
        assert!(
            crate::kernel::proof::propositions_are_alpha_equal(&original, &repeated),
            "{original:?} vs {repeated:?}"
        );
    }
}

#[test]
fn common_pointer_calls_round_trip_nested_source_calls() {
    use crate::kernel::{AddressBase, KernelTerm, KernelTermImport, Pointer, PureFunctionArgument};
    let _session = crate::kernel::VerificationSession::enter();
    let declarations = "function select(p: int32*) -> int32* { p }";
    let file = parser::parse(declarations).unwrap();
    let input = ProgramValue::Pointer(Pointer::new(
        Address::symbolic(Variable(1025900)),
        ProgramType::Int32Pointer,
    ));
    let state = ExecutionState::new().with_local("p", input.clone());
    let values = ProgramValueBindings::from([("p".to_string(), input)]);
    let lower = |expression: &SyntaxTerm| {
        let spec = crate::surface::lowering::elaborate_fixed_state_expression(
            expression,
            BTreeMap::new(),
            &state,
            None,
            values.clone(),
            values.clone(),
            None,
            &RecordedStates::new(),
            SpecDefinitions::new(
                &PredicateEnvironment::new(&[]),
                &ClickFunctionEnvironment::new(file.click_function_definitions()),
            ),
            BTreeSet::new(),
            BTreeMap::new(),
        )
        .unwrap();
        crate::kernel::evaluate_checked_resource_value(
            &state,
            &spec,
            Some(&state),
            &PureFactContext::new(),
        )
        .unwrap()
        .0
    };
    for text in ["select(p)", "select(select(p))"] {
        let source = parser::parse(&format!(
            "{declarations} function probe(p: int32*) -> int32* {{ {text} }}"
        ))
        .unwrap();
        let expression = source
            .click_function_definitions()
            .last()
            .unwrap()
            .body()
            .unwrap();
        let expected = lower(expression);
        let Some(pointer) = expected.pointer() else {
            panic!("pointer")
        };
        // Reconstruct the same nested common roots that the producer test
        // checks, keeping inner calls as children rather than exporting them.
        fn common(pointer: &Pointer) -> KernelTerm {
            let value = pointer.shared().clone();
            let AddressBase::PureFunctionApplication(application) = &pointer.base else {
                return KernelTerm::shared_pointer_value(value);
            };
            let arguments = application
                .arguments()
                .iter()
                .map(|argument| match argument {
                    PureFunctionArgument::Value(ProgramValue::Pointer(pointer)) => {
                        Some(common(pointer))
                    }
                    PureFunctionArgument::ArrayRef {
                        point: memory,
                        pointer: ProgramValue::Pointer(pointer),
                        element_type,
                    } => Some(KernelTerm::shared_array_reference(
                        memory.clone(),
                        common(pointer),
                        *element_type,
                    )),
                    _ => None,
                })
                .collect();
            KernelTermImport::default().pointer_call(application, arguments, value)
        }
        let root = common(pointer);
        let names = values
            .iter()
            .map(|(name, value)| (value.clone(), SurfaceBinder::from(name)))
            .collect();
        let raised = with_proof_local_value_names(names, || {
            raise_kernel_term(&root, ParameterBinding::default(), &state, &BTreeMap::new())
        })
        .unwrap_or_else(|| panic!("could not raise {text}"));
        assert_eq!(lower(&raised), expected, "{raised:?}");
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: literal raising round trips through a verified C function"]
fn string_literal_pointer_raising_names_the_exact_source_occurrence() {
    let identity = crate::kernel::StringLiteralId::new("text", 1).with_source("literal_raising.c");
    let pointer = SymbolicMemory::string_literal_pointer(&identity, b"same\0");
    let value = ProgramValue::typed_pointer(pointer, ProgramType::UInt8Pointer);
    let raised =
        synthesize_surface_value(&value, ParameterBinding::default(), &ExecutionState::new())
            .expect("a literal needs no local or recorded alias to have a name");
    let name = diagnostics::describe_contract_expression(&raised);
    assert!(name.contains("text.string_literal(1)"), "{name}");
    let c = "const uint8* text() { const uint8* discarded = \"same\"; return \"same\"; }";
    let click = format!(
        "target \"x86_64-unknown-linux-gnu\"; mode \"kernel\"; verifying \"literal_raising.c\"; const uint8* text() {{ ensures result == {name}; }}"
    );
    crate::surface::verify_c_sources(&click, &[("literal_raising.c", c)])
        .expect("raised literal reference");
    assert!(
        crate::surface::verify_c_sources(
            &click.replace("string_literal(1)", "string_literal(0)"),
            &[("literal_raising.c", c)]
        )
        .is_err()
    );
}

#[test]
fn typed_word_reads_round_trip_their_observation_without_a_sign_cast() {
    use crate::kernel::{IntegerTerm, Pointer};
    for (format, name) in [
        (MachineIntegerType::Int64, "load<int64>"),
        (MachineIntegerType::UInt64, "load<uint64>"),
    ] {
        let _session = crate::kernel::VerificationSession::enter();
        let pointer = Address::symbolic(Variable(981_200));
        let memory = SymbolicMemory::new().with_block("word-read-source", 8);
        let state = ExecutionState::new()
            .with_memory(memory.clone())
            .with_local(
                "p",
                ProgramValue::Pointer(Pointer::new(pointer.clone(), ProgramType::UInt64Pointer)),
            );
        let read = crate::kernel::canonical_form_of_load(
            crate::kernel::intern_memory(memory),
            pointer,
            crate::kernel::LoadKind::Bits64,
        );
        let value = IntegerTerm::from_machine(format, read).unwrap();
        let goal = Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::LessThan
                .written(value.into(), IntegerTerm::constant_i64(1).into()),
            true,
        );
        let spelled =
            synthesize_surface_proposition(&goal, ParameterBinding::default(), &state).unwrap();
        let source = crate::surface::printing::source_click_proposition(&spelled);
        assert!(source.contains(name), "{source}");
        let lowered = relower_written_proposition(&spelled, &state).unwrap();
        assert!(
            crate::surface::proof::smart_closures::propositions_match_after_canonical_loads(
                &lowered, &goal
            ),
            "{source}\n{lowered:?}\n{goal:?}"
        );
    }
}

#[test]
fn raising_captured_word_and_float_literals_keeps_the_selected_root() {
    use crate::kernel::{
        ExecutionValue, KernelFloatType, KernelTerm, KernelTermExport, KernelTermImport,
    };
    let _session = crate::kernel::VerificationSession::enter();
    let state = ExecutionState::new();
    let float = KernelTermImport::default().float(
        KernelFloatType::Float64,
        &OldMachineTerm::uint64_constant(0x7ff8_0000_0000_0107),
    );
    let word = KernelTerm::written_machine_literal(MachineIntegerType::UInt8, 17);
    for (root, expected) in [
        (word, "17u8"),
        (float, "float64_from_bits(0x7ff8000000000107u64)"),
    ] {
        let exports = (
            KernelTermExport::machine_export_count(),
            KernelTermExport::float_export_count(),
        );
        let value = crate::kernel::StoredProgramValue::from(ExecutionValue::Shared(root.clone()));
        let surface = synthesize_stored_surface_value(&value, ParameterBinding::default(), &state)
            .expect("captured literal");
        let SyntaxTerm::ProgramExpression(ProgramExpression::Value(selected)) = &surface else {
            panic!("a program literal")
        };
        assert_eq!(selected.value().shared(), Some(&root));
        assert_eq!(
            diagnostics::describe_contract_expression(&surface),
            expected
        );
        assert_eq!(
            (
                KernelTermExport::machine_export_count(),
                KernelTermExport::float_export_count()
            ),
            exports
        );
        assert!(!root.has_cached_native_argument());
    }
}

#[test]
fn float_bit_literals_round_trip_exact_native_values() {
    let _session = crate::kernel::VerificationSession::enter();
    let mut values = Vec::new();
    for bits in [
        0, 0x80000000, 0x3f800000, 1, 0x007fffff, 0x7f800000, 0xff800000, 0x7fc00001, 0x7f800123,
        0xffc12345,
    ] {
        values.push(crate::kernel::float32(OldMachineTerm::constant(bits)));
    }
    for bits in [
        0,
        0x8000000000000000,
        0x3ff0000000000000,
        1,
        0x000fffffffffffff,
        0x7ff0000000000000,
        0xfff0000000000000,
        0x7ff8000000000001,
        0x7ff0000000000123,
        0xfff8123456789abc,
    ] {
        values.push(crate::kernel::float64(OldMachineTerm::uint64_constant(
            bits,
        )));
    }
    for value in values {
        let state = ExecutionState::new();
        let surface =
            synthesize_surface_value(&value, ParameterBinding::default(), &state).unwrap();
        let text = diagnostics::describe_contract_expression(&surface);
        assert!(text.starts_with("float32_from_bits(") || text.starts_with("float64_from_bits("));
        for rust in [false, true] {
            let prefix = if rust { "verifying \"bits.rs\";" } else { "" };
            let ty = match (&value, rust) {
                (ProgramValue::Float32(_), false) => "float",
                (ProgramValue::Float32(_), true) => "f32",
                (_, false) => "double",
                (_, true) => "f64",
            };
            let file =
                parser::parse(&format!("{prefix} function probe() -> {ty} {{ {text} }}")).unwrap();
            let expression = file.click_function_definitions()[0].body().unwrap();
            if let ProgramValue::Float32(_) = &value {
                let bits = text.strip_suffix(')').unwrap();
                let suffixed = parser::parse(&format!(
                    "{prefix} function probe() -> {ty} {{ {bits}u32) }}"
                ))
                .unwrap();
                assert_eq!(
                    suffixed.click_function_definitions()[0].body(),
                    Some(expression),
                    "{text}, rust={rust}"
                );
            }
            let spec = crate::surface::lowering::elaborate_fixed_state_expression(
                expression,
                BTreeMap::new(),
                &state,
                None,
                ProgramValueBindings::new(),
                ProgramValueBindings::new(),
                None,
                &RecordedStates::new(),
                SpecDefinitions::new(
                    &PredicateEnvironment::new(&[]),
                    &ClickFunctionEnvironment::new(&[]),
                ),
                BTreeSet::new(),
                BTreeMap::new(),
            )
            .unwrap();
            let (restored, obligations) = crate::kernel::evaluate_checked_resource_value(
                &state,
                &spec,
                Some(&state),
                &PureFactContext::new(),
            )
            .unwrap();
            let restored = restored.into_native();
            assert_eq!(restored, value, "{text}, rust={rust}");
            assert!(obligations.is_empty());
        }
    }
}

#[test]
fn float_bit_literals_refuse_wrong_widths_expressions_and_arity() {
    for expression in [
        "float32_from_bits()",
        "float32_from_bits(1, 2)",
        "float32_from_bits(x)",
        "float32_from_bits(1 + 2)",
        "float32_from_bits(-1)",
        "float32_from_bits(4294967296)",
        "float32_from_bits(1u64)",
        "float32_from_bits(1u8)",
        "float64_from_bits(1u32)",
        "float64_from_bits(18446744073709551616)",
    ] {
        let error = parser::parse(&format!("function probe() -> float {{ {expression} }}"))
            .expect_err(expression);
        assert!(
            error.message().contains("from_bits"),
            "{expression}: {error:?}"
        );
    }
    // The local allowance for hexadecimal bit patterns must not change the
    // ordinary literal grammar of a C/default Click file.
    assert!(parser::parse("function probe() -> uint32 { 0xffu32 }").is_err());
}

#[test]
fn common_float_atoms_round_trip_printed_surface_bits() {
    let _session = crate::kernel::VerificationSession::enter();
    let values = [
        crate::kernel::float32(OldMachineTerm::var(Variable(999804))),
        crate::kernel::float64(OldMachineTerm::var(Variable(999805))),
        crate::kernel::float32(OldMachineTerm::constant(0x80000000)),
        crate::kernel::float32(OldMachineTerm::constant(0x7f800123)),
        crate::kernel::float64(OldMachineTerm::uint64_constant(0x8000000000000000)),
        crate::kernel::float64(OldMachineTerm::uint64_constant(0x7ff8000000000123)),
    ];
    for value in values {
        let variable = match &value {
            ProgramValue::Float32(word) => word.old_form().written_variable(),
            ProgramValue::Float64(word) => word.old_form().written_variable(),
            _ => None,
        };
        let values = if variable.is_some() {
            BTreeMap::from([("value".to_string(), value.clone())])
        } else {
            BTreeMap::new()
        };
        let state = ExecutionState::new();
        // Scoped float binders already have their source names. Execution-local
        // name/storage handoffs are the later 8aa boundary.
        let bindings = variable
            .map(|var| (*var, SurfaceBinder::from("value".to_string())))
            .into_iter()
            .collect::<BTreeMap<_, _>>();
        let root = crate::kernel::KernelTermImport::default()
            .argument(&crate::kernel::PureFunctionArgument::Value(value.clone()));
        let surface =
            raise_kernel_term(&root, ParameterBinding::default(), &state, &bindings).unwrap();
        let text = diagnostics::describe_contract_expression(&surface);
        assert!(
            text == "value"
                || text.starts_with("float32_from_bits(")
                || text.starts_with("float64_from_bits(")
        );
        for rust in [false, true] {
            let prefix = if rust { "verifying \"bits.rs\";" } else { "" };
            let ty = match (&value, rust) {
                (ProgramValue::Float32(_), false) => "float",
                (ProgramValue::Float32(_), true) => "f32",
                (_, false) => "double",
                (_, true) => "f64",
            };
            let file = parser::parse(&format!(
                "{prefix} function probe(value: {ty}) -> {ty} {{ {text} }}"
            ))
            .unwrap();
            let expression = file.click_function_definitions()[0].body().unwrap();
            let spec = crate::surface::lowering::elaborate_fixed_state_expression(
                expression,
                BTreeMap::new(),
                &state,
                None,
                values.clone().into(),
                values.clone().into(),
                None,
                &RecordedStates::new(),
                SpecDefinitions::new(
                    &PredicateEnvironment::new(&[]),
                    &ClickFunctionEnvironment::new(&[]),
                ),
                BTreeSet::new(),
                BTreeMap::new(),
            )
            .unwrap();
            let (restored, obligations) = crate::kernel::evaluate_checked_resource_value(
                &state,
                &spec,
                Some(&state),
                &PureFactContext::new(),
            )
            .unwrap();
            let restored = restored.into_native();
            assert_eq!(restored, value, "{text}, rust={rust}");
            assert_eq!(
                crate::kernel::KernelTermImport::default()
                    .argument(&crate::kernel::PureFunctionArgument::Value(restored)),
                root
            );
            assert!(obligations.is_empty());
        }
    }
}

#[test]
fn float_pointer_casts_round_trip_native_load_spelling() {
    for (value_type, pointer_type, spelling, kind) in [
        (
            ProgramType::Float32,
            ProgramType::Float32Pointer,
            "float",
            crate::kernel::LoadKind::Float32,
        ),
        (
            ProgramType::Float64,
            ProgramType::Float64Pointer,
            "double",
            crate::kernel::LoadKind::Float64,
        ),
    ] {
        let _session = crate::kernel::VerificationSession::enter();
        let pointer = Address::new(
            AddressBase::Concrete("float-cast-read".into()),
            AddressOffset::constant(0),
        );
        let state = ExecutionState::new()
            .with_memory(SymbolicMemory::new().with_block("float-cast-read", 8))
            .with_local(
                "p",
                ProgramValue::typed_pointer(pointer.clone(), ProgramType::UInt8Pointer),
            );
        let cast = ProgramExpression::Cast {
            expression: Box::new(ProgramExpression::Cast {
                expression: Box::new(ProgramExpression::Variable("p".into())),
                target_type: ProgramType::VoidPointer,
                integer_mode: crate::kernel::IntegerCastMode::Standard,
                pointee_struct: None,
                pointee_struct_size: None,
                pointee_volatile: false,
                pointee_constant: false,
                explicit_qualification: false,
            }),
            target_type: pointer_type,
            integer_mode: crate::kernel::IntegerCastMode::Standard,
            pointee_struct: None,
            pointee_struct_size: None,
            pointee_volatile: false,
            pointee_constant: false,
            explicit_qualification: false,
        };
        for expression in [
            ProgramExpression::Load(Box::new(cast.clone())),
            ProgramExpression::Index(Box::new(cast), Box::new(ProgramExpression::value(int32(0)))),
        ] {
            let text = diagnostics::describe_program_expression(&expression);
            let parsed = parser::parse(&format!(
                "function probe(p: uint8*) -> {spelling} {{ {text} }}"
            ))
            .unwrap_or_else(|error| panic!("{text}: {error}"));
            let spec = crate::surface::lowering::elaborate_fixed_state_expression(
                parsed.click_function_definitions()[0].body().unwrap(),
                BTreeMap::new(),
                &state,
                None,
                ProgramValueBindings::new(),
                ProgramValueBindings::new(),
                None,
                &RecordedStates::new(),
                SpecDefinitions::new(
                    &PredicateEnvironment::new(&[]),
                    &ClickFunctionEnvironment::new(&[]),
                ),
                BTreeSet::new(),
                BTreeMap::new(),
            )
            .unwrap();
            let (value, _) = crate::kernel::evaluate_checked_resource_value(
                &state,
                &spec,
                Some(&state),
                &PureFactContext::new(),
            )
            .unwrap();
            let value = value.into_native();
            assert_eq!(value.program_type(), value_type, "{text}");
            let operand = crate::kernel::FloatOperandView::from_value(&value).unwrap();
            let Some(OldMachineTerm::MemoryLoad(point, address, actual_kind)) =
                operand.written_operand()
            else {
                panic!("{text}: expected a float load");
            };
            assert_eq!(*actual_kind, kind, "{text}");
            assert_eq!(**address, pointer, "{text}");
            assert_eq!(
                point.read_version_id(),
                state.observation_point_id(),
                "{text}"
            );
        }
    }
    for text in ["p as (float)", "p as (double)"] {
        assert!(
            parser::parse(&format!("function probe(p: uint8*) -> float {{ {text} }}")).is_err()
        );
    }
}

#[test]
fn a_boolean_cell_read_round_trips_as_a_typed_load() {
    use crate::kernel::effective_type::{CAccessClass, CScalarClass};
    let _session = crate::kernel::VerificationSession::enter();
    let pointer = Address::new(
        AddressBase::Concrete("boolean-source-read".into()),
        AddressOffset::constant(0),
    );
    let state = ExecutionState::new()
        .with_memory(SymbolicMemory::new().with_classed_block(
            pointer.base.clone(),
            Some(CAccessClass::Scalar(CScalarClass::Bool)),
            1,
        ))
        .with_local(
            "p",
            ProgramValue::typed_pointer(pointer.clone(), ProgramType::UInt8Pointer),
        );
    let detached = crate::kernel::StoredConditionTerm::boolean_cell_read(
        ExecutionState::new().program_point(),
        pointer.clone(),
    );
    assert!(
        synthesize_boolean_cell_read(
            detached.operand_view().conditional().unwrap()[0],
            ParameterBinding::default(),
            &state,
            &BTreeMap::new(),
        )
        .is_none()
    );

    let read = crate::kernel::SpecExpression::MemoryLoad {
        point: crate::kernel::SpecPoint::Current,
        pointer: Box::new(crate::kernel::SpecExpression::value(
            ProgramValue::typed_pointer(pointer.clone(), ProgramType::UInt8Pointer),
        )),
        value_type: ProgramType::Bool,
        exact: false,
    };
    let (value, _) = crate::kernel::evaluate_checked_resource_value(
        &state,
        &read,
        Some(&state),
        &PureFactContext::new(),
    )
    .unwrap();
    let value = value.into_native();
    let ProgramValue::Bool(word) = value else {
        panic!("the typed source read is a Boolean");
    };
    let condition = crate::kernel::StoredConditionTerm::truth_of_bool_word(word.old_form());
    let root = condition.kernel_operand();
    let captured = crate::kernel::StoredProgramValue::from(crate::kernel::ExecutionValue::Shared(
        root.clone(),
    ));
    let surface = synthesize_stored_surface_value(&captured, ParameterBinding::default(), &state)
        .expect("name of the captured Boolean cell read");
    assert!(!root.has_cached_native_argument());
    let text = diagnostics::describe_contract_expression(&surface);
    assert_eq!(text, "exact(load<Bool>(p))");
    let parsed = parser::parse(&format!("function probe(p: uint8[]) -> Bool {{ {text} }}"))
        .expect("typed Boolean load parses");
    let expression = parsed.click_function_definitions()[0].body().unwrap();
    let spec = crate::surface::lowering::elaborate_fixed_state_expression(
        expression,
        BTreeMap::new(),
        &state,
        None,
        ProgramValueBindings::new(),
        ProgramValueBindings::new(),
        None,
        &RecordedStates::new(),
        SpecDefinitions::new(
            &PredicateEnvironment::new(&[]),
            &ClickFunctionEnvironment::new(&[]),
        ),
        BTreeSet::new(),
        BTreeMap::new(),
    )
    .unwrap();
    let (value, _) = crate::kernel::evaluate_checked_resource_value(
        &state,
        &spec,
        Some(&state),
        &PureFactContext::new(),
    )
    .unwrap();
    let value = value.into_native();
    assert_eq!(value, ProgramValue::of_stored_bool(condition.clone()));
    for truth in [false, true] {
        let goal = condition.operand_view().truth_claim(truth);
        let spelled =
            synthesize_surface_proposition(&goal, ParameterBinding::default(), &state).unwrap();
        let text = crate::surface::printing::source_click_proposition(&spelled);
        assert!(text.contains("load<Bool>(p)"), "{text}");
        let lowered = relower_written_proposition(&spelled, &state).unwrap();
        assert_eq!(lowered, goal, "{text}");
    }

    let later = state
        .clone()
        .with_memory(state.memory().clone().with_block("later-boolean-read", 1));
    let _entry =
        SynthesisEntryScope(SYNTHESIS_ENTRY_STATE.with(|slot| slot.replace(Some(state.clone()))));
    let old = synthesize_stored_surface_value(&captured, ParameterBinding::default(), &later)
        .expect("name of the Boolean read at entry");
    assert!(!root.has_cached_native_argument());
    assert_eq!(
        diagnostics::describe_contract_expression(&old),
        "old(exact(load<Bool>(p)))"
    );
    assert_eq!(
        relower_written_proposition_with_states(
            &bool_truth(old),
            &state,
            &later,
            &RecordedStates::new(),
        )
        .unwrap(),
        condition.operand_view().truth_claim(true),
    );

    let byte_memory = crate::kernel::intern_memory(SymbolicMemory::new().with_classed_block(
        pointer.base.clone(),
        Some(CAccessClass::Scalar(CScalarClass::Char)),
        1,
    ));
    let byte_test = crate::kernel::StoredConditionTerm::boolean_cell_read(
        crate::kernel::ProgramPoint::at(&byte_memory),
        pointer,
    );
    assert!(
        synthesize_boolean_cell_read(
            byte_test.operand_view().conditional().unwrap()[0],
            ParameterBinding::default(),
            &state,
            &BTreeMap::new(),
        )
        .is_none()
    );
}

fn evaluate_float_cell_read(
    state: &ExecutionState,
    pointer: &Address,
    format: crate::kernel::KernelFloatType,
    exact: bool,
) -> OldMachineTerm {
    use crate::kernel::{SpecExpression, SpecPoint};
    let ty = format.program_type();
    let expression = SpecExpression::MemoryLoad {
        point: SpecPoint::Current,
        pointer: Box::new(SpecExpression::value(ProgramValue::typed_pointer(
            pointer.clone(),
            ty.pointer_to().unwrap(),
        ))),
        value_type: ty,
        exact,
    };
    let (value, _) = crate::kernel::evaluate_checked_resource_value(
        state,
        &expression,
        None,
        &PureFactContext::new(),
    )
    .unwrap();
    let value = value.into_native();
    assert_eq!(value.program_type(), ty);
    let operand = crate::kernel::FloatOperandView::from_value(&value).unwrap();
    let read = operand.written_operand().unwrap();
    let OldMachineTerm::MemoryLoad(point, address, kind) = read else {
        panic!("expected a float load");
    };
    assert_eq!(point.read_version_id(), state.observation_point_id());
    assert_eq!(address.as_ref(), pointer);
    assert_eq!(*kind, format.load_kind());
    read.clone()
}

#[test]
fn common_float_reads_round_trip_existing_cast_dereference_syntax() {
    for (format, spelling) in [
        (crate::kernel::KernelFloatType::Float32, "float"),
        (crate::kernel::KernelFloatType::Float64, "double"),
    ] {
        let _session = crate::kernel::VerificationSession::enter();
        let pointer = Address::new(
            AddressBase::Concrete("float-source-read".into()),
            AddressOffset::constant(0),
        );
        let state = ExecutionState::new()
            .with_memory(SymbolicMemory::new().with_block("float-source-read", 8))
            .with_local(
                "p",
                ProgramValue::typed_pointer(pointer.clone(), ProgramType::UInt8Pointer),
            );
        let read = evaluate_float_cell_read(&state, &pointer, format, false);
        let root = crate::kernel::KernelTermImport::default().float(format, &read);
        assert!(matches!(
            root.node(),
            crate::kernel::KernelTermNode::FloatRead(_)
        ));
        let surface =
            raise_kernel_term(&root, ParameterBinding::default(), &state, &BTreeMap::new())
                .unwrap();
        assert!(!root.has_cached_native_argument());
        let text = diagnostics::describe_contract_expression(&surface);
        let parsed = parser::parse(&format!(
            "function probe(p: uint8*) -> {spelling} {{ {text} }}"
        ))
        .unwrap();
        let expression = parsed.click_function_definitions()[0].body().unwrap();
        let spec = crate::surface::lowering::elaborate_fixed_state_expression(
            expression,
            BTreeMap::new(),
            &state,
            None,
            ProgramValueBindings::new(),
            ProgramValueBindings::new(),
            None,
            &RecordedStates::new(),
            SpecDefinitions::new(
                &PredicateEnvironment::new(&[]),
                &ClickFunctionEnvironment::new(&[]),
            ),
            BTreeSet::new(),
            BTreeMap::new(),
        )
        .unwrap();
        let (value, _) = crate::kernel::evaluate_checked_resource_value(
            &state,
            &spec,
            Some(&state),
            &PureFactContext::new(),
        )
        .unwrap();
        let value = value.into_native();
        assert_eq!(value, format.value(read), "{text}");
    }
}

#[test]
fn exact_float_reads_name_distinct_points_with_equal_memory() {
    check_float_reads_at_old_and_recorded_states(true);
}

fn check_float_reads_at_old_and_recorded_states(exact: bool) {
    for format in [
        crate::kernel::KernelFloatType::Float32,
        crate::kernel::KernelFloatType::Float64,
    ] {
        let _session = crate::kernel::VerificationSession::enter();
        let pointer = Address::new(
            AddressBase::Concrete("float-retained_state".into()),
            AddressOffset::constant(0),
        );
        let selected = ExecutionState::new()
            .with_memory(SymbolicMemory::new().with_block("float-retained_state", 8))
            .with_local(
                "p",
                ProgramValue::typed_pointer(pointer.clone(), ProgramType::UInt8Pointer),
            );
        let (now, read) = if exact {
            let now = selected.clone().begin_function_entry_memory();
            assert_eq!(selected.memory(), now.memory());
            assert_ne!(selected.program_point_id(), now.program_point_id());
            let read = evaluate_float_cell_read(&selected, &pointer, format, true);
            assert_ne!(read, evaluate_float_cell_read(&now, &pointer, format, true));
            (now, read)
        } else {
            let now = selected
                .clone()
                .with_memory(selected.memory().clone().with_block("later-block", 8));
            let read = OldMachineTerm::read_named(
                crate::kernel::ProgramPoint::of_memory(selected.memory()),
                Box::new(pointer),
                format.load_kind(),
            );
            (now, read)
        };
        let root = crate::kernel::KernelTermImport::default().float(format, &read);
        let current = raise_kernel_term(
            &root,
            ParameterBinding::default(),
            &selected,
            &BTreeMap::new(),
        )
        .unwrap();
        let comparison = |left| SyntaxProposition::Comparison {
            left,
            operator: ComparisonOperator::Equal,
            right: SyntaxTerm::ProgramExpression(ProgramExpression::value(format.value(
                match format {
                    crate::kernel::KernelFloatType::Float32 => OldMachineTerm::constant(0),
                    crate::kernel::KernelFloatType::Float64 => OldMachineTerm::uint64_constant(0),
                },
            ))),
        };
        let expected = relower_written_proposition(&comparison(current), &selected).unwrap();
        for old in [true, false] {
            let selector = ProgramPointSelector::from(ProgramPointRef {
                region: CodeRegionRef::Region(0),
                kind: ProgramPointKind::Entry,
            });
            let mut points = RecordedStates::new();
            points.insert(selector.clone(), selected.clone());
            let _points = SynthesisRecordedPointsScope::enter(&points);
            let entry = if old { &selected } else { &now };
            let _entry = SynthesisEntryScope(
                SYNTHESIS_ENTRY_STATE.with(|slot| slot.replace(Some(entry.clone()))),
            );
            let surface =
                raise_kernel_term(&root, ParameterBinding::default(), &now, &BTreeMap::new())
                    .unwrap();
            if old {
                assert!(matches!(&surface, SyntaxTerm::Old(_)));
            } else {
                assert!(
                    matches!(&surface, SyntaxTerm::At { selector: actual, .. } if actual == &selector)
                );
            }
            let text = diagnostics::describe_contract_expression(&surface);
            assert_eq!(text.contains("exact("), exact, "{text}");
            let zero = if format == crate::kernel::KernelFloatType::Float32 {
                "float32_from_bits(0)"
            } else {
                "float64_from_bits(0)"
            };
            let parsed = parser::parse(&format!(
                "theorem probe() {{ requires {text} == {zero}; ensures true; }}"
            ))
            .unwrap();
            let Requirement::Proposition(claim) = &parsed.theorem_definitions()[0].requires()[0]
            else {
                panic!("comparison")
            };
            assert_eq!(
                relower_written_proposition_with_states(claim, entry, &now, &points).unwrap(),
                expected,
                "{text}"
            );
        }
    }
}
#[test]
fn click_float_unary_negation_preserves_positive_zero_sign() {
    let _session = crate::kernel::VerificationSession::enter();
    let mut actual = Vec::new();
    for (ty, bits) in [
        ("float", "float32_from_bits"),
        ("double", "float64_from_bits"),
    ] {
        let parsed =
            parser::parse(&format!("function negate_zero() -> {ty} {{ -{bits}(0) }}")).unwrap();
        let state = ExecutionState::new();
        let spec = crate::surface::lowering::elaborate_fixed_state_expression(
            parsed.click_function_definitions()[0].body().unwrap(),
            BTreeMap::new(),
            &state,
            None,
            ProgramValueBindings::new(),
            ProgramValueBindings::new(),
            None,
            &RecordedStates::new(),
            SpecDefinitions::new(
                &PredicateEnvironment::new(&[]),
                &ClickFunctionEnvironment::new(&[]),
            ),
            BTreeSet::new(),
            BTreeMap::new(),
        )
        .unwrap();
        let (value, _) = crate::kernel::evaluate_checked_resource_value(
            &state,
            &spec,
            Some(&state),
            &PureFactContext::new(),
        )
        .unwrap();
        let value = value.into_native();
        actual.push(value);
    }
    assert_eq!(
        actual,
        vec![
            crate::kernel::float32(OldMachineTerm::constant(0x80000000)),
            crate::kernel::float64(OldMachineTerm::uint64_constant(0x8000000000000000))
        ]
    );
}

#[test]
fn click_float_unary_negation_preserves_bits_and_symbolic_operands() {
    let _session = crate::kernel::VerificationSession::enter();
    for wide in [false, true] {
        let ty = if wide { "double" } else { "float" };
        let parsed = parser::parse(&format!("function negate(x: {ty}) -> {ty} {{ -x }}")).unwrap();
        let body = parsed.click_function_definitions()[0].body().unwrap();
        let program =
            crate::surface::lowering::resource_argument_to_program_expression(body).unwrap();
        let patterns: &[u64] = if wide {
            &[
                0,
                0x8000000000000000,
                0x3ff0000000000000,
                0x7ff0000000000000,
                0x7ff8000000000123,
                0xfff0000000000123,
                1,
            ]
        } else {
            &[
                0, 0x80000000, 0x3f800000, 0x7f800000, 0x7fc00123, 0xff800123, 1,
            ]
        };
        for term in patterns
            .iter()
            .map(|&bits| {
                if wide {
                    OldMachineTerm::uint64_constant(bits)
                } else {
                    OldMachineTerm::constant(bits as u32)
                }
            })
            .chain(std::iter::once(OldMachineTerm::var(Variable(981001))))
        {
            let (value, expected) = if wide {
                (
                    crate::kernel::float64(term.clone()),
                    crate::kernel::float64(
                        crate::kernel::KernelFloatType::Float64.evaluated_machine_negate(term),
                    ),
                )
            } else {
                (
                    crate::kernel::float32(term.clone()),
                    crate::kernel::float32(
                        crate::kernel::KernelFloatType::Float32.evaluated_machine_negate(term),
                    ),
                )
            };
            let state = ExecutionState::new().with_local("x", value);
            let spec = crate::surface::lowering::elaborate_fixed_state_expression(
                body,
                BTreeMap::new(),
                &state,
                None,
                ProgramValueBindings::new(),
                ProgramValueBindings::new(),
                None,
                &RecordedStates::new(),
                SpecDefinitions::new(
                    &PredicateEnvironment::new(&[]),
                    &ClickFunctionEnvironment::new(&[]),
                ),
                BTreeSet::new(),
                BTreeMap::new(),
            )
            .unwrap();
            for expression in [spec, SpecExpression::ProgramExpression(program.clone())] {
                let (actual, obligations) = crate::kernel::evaluate_checked_resource_value(
                    &state,
                    &expression,
                    Some(&state),
                    &PureFactContext::new(),
                )
                .unwrap();
                let actual = actual.into_native();
                assert_eq!(actual, expected);
                assert!(obligations.is_empty());
            }
        }
    }
}

#[test]
fn click_integer_unary_negation_keeps_subtraction_semantics() {
    let _session = crate::kernel::VerificationSession::enter();
    let state = ExecutionState::new();
    for value in [
        crate::kernel::test_terms::int32_literal_value(0),
        crate::kernel::test_terms::int32_literal_value(0x80000000),
        crate::kernel::test_terms::int32_variable_value(981002),
        ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
            OldMachineTerm::constant(1),
        )),
        ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
            OldMachineTerm::var(Variable(981003)),
        )),
        crate::kernel::test_terms::uint64_variable_value(981004),
        ProgramValue::int64_literal(i64::MIN),
        ProgramValue::uint64_literal(1),
    ] {
        let zero = SpecExpression::value(crate::kernel::test_terms::int32_literal_value(0));
        let operand = SpecExpression::value(value.clone());
        let expressions = [
            SpecExpression::Negate(Box::new(operand.clone())),
            SpecExpression::ProgramExpression(ProgramExpression::Negate(Box::new(
                ProgramExpression::value(value.clone()),
            ))),
        ];
        let previous = [
            SpecExpression::Subtract(Box::new(zero), Box::new(operand)),
            SpecExpression::ProgramExpression(ProgramExpression::Subtract(
                Box::new(ProgramExpression::value(
                    crate::kernel::test_terms::int32_literal_value(0),
                )),
                Box::new(ProgramExpression::value(value)),
            )),
        ];
        let evaluate = |expression: &SpecExpression| {
            crate::kernel::evaluate_checked_resource_value(
                &state,
                expression,
                Some(&state),
                &PureFactContext::new(),
            )
        };
        for (expression, previous) in expressions.into_iter().zip(previous) {
            assert_eq!(evaluate(&expression), evaluate(&previous));
        }
    }
}

#[test]
fn common_float_arithmetic_round_trips_existing_operators() {
    use crate::kernel::{FloatBinaryOperator, KernelFloatType};
    let _session = crate::kernel::VerificationSession::enter();
    for (format, spelling) in [
        (KernelFloatType::Float32, "float"),
        (KernelFloatType::Float64, "double"),
    ] {
        let variable = OldMachineTerm::var(Variable(999936));
        let state = ExecutionState::new().with_local("x", format.value(variable.clone()));
        let names = (BTreeMap::<_, String>::from([(Variable(999936), "x".to_string())]))
            .into_iter()
            .map(|(var, name)| (var, SurfaceBinder::from(name)))
            .collect::<BTreeMap<_, _>>();
        let literal = match format {
            KernelFloatType::Float32 => OldMachineTerm::constant(0x80000000),
            KernelFloatType::Float64 => OldMachineTerm::uint64_constant(0x8000000000000000),
        };
        let literal_root = crate::kernel::KernelTermImport::default().float(format, &literal);
        let literal_surface =
            raise_kernel_term(&literal_root, ParameterBinding::default(), &state, &names).unwrap();
        let bits = diagnostics::describe_contract_expression(&literal_surface);
        let mut sources = vec![(format.written_negate(&variable), "-x".to_string())];
        for (operator, symbol) in [
            (FloatBinaryOperator::Add, "+"),
            (FloatBinaryOperator::Subtract, "-"),
            (FloatBinaryOperator::Multiply, "*"),
            (FloatBinaryOperator::Divide, "/"),
        ] {
            sources.push((
                format.written_binary(operator, [&variable, &literal]),
                format!("(x {symbol} {bits})"),
            ));
        }
        for (source, expected) in sources {
            let root = crate::kernel::KernelTermImport::default().float(format, &source);
            let surface =
                raise_kernel_term(&root, ParameterBinding::default(), &state, &names).unwrap();
            let text = diagnostics::describe_contract_expression(&surface);
            assert_eq!(text, expected);
            let parsed = parser::parse(&format!(
                "function probe(x: {spelling}) -> {spelling} {{ {text} }}"
            ))
            .unwrap_or_else(|error| panic!("{text}: {error}"));
            let spec = crate::surface::lowering::elaborate_fixed_state_expression(
                parsed.click_function_definitions()[0].body().unwrap(),
                BTreeMap::new(),
                &state,
                None,
                ProgramValueBindings::new(),
                ProgramValueBindings::new(),
                None,
                &RecordedStates::new(),
                SpecDefinitions::new(
                    &PredicateEnvironment::new(&[]),
                    &ClickFunctionEnvironment::new(&[]),
                ),
                BTreeSet::new(),
                BTreeMap::new(),
            )
            .unwrap();
            let (value, _) = crate::kernel::evaluate_checked_resource_value(
                &state,
                &spec,
                Some(&state),
                &PureFactContext::new(),
            )
            .unwrap();
            let value = value.into_native();
            assert_eq!(value, format.value(source), "{text}");
        }
    }
}

#[test]
fn retained_unsized_word_calls_raise_without_building_the_native_call() {
    let _session = crate::kernel::VerificationSession::enter();
    let x = Variable(997610);
    let y = Variable(997611);
    let call = |name: &str, arguments| OldMachineTerm::PureFunctionApplication {
        name: name.into(),
        arguments,
    };
    let written = call(
        "f",
        vec![call(
            "g",
            vec![OldMachineTerm::var(x), OldMachineTerm::var(y)],
        )],
    );
    let format = MachineIntegerType::Int32;
    let imported = crate::kernel::KernelTermImport::default().machine(format, &written);
    let bindings = BTreeMap::from([(x, SurfaceBinder::from("x")), (y, SurfaceBinder::from("y"))]);
    let state = ExecutionState::new();
    let exports = crate::kernel::KernelTermExport::machine_export_count();
    assert!(!imported.node().written_call_has_native_output());
    let raised =
        raise_kernel_term(&imported, ParameterBinding::default(), &state, &bindings).unwrap();
    let SyntaxTerm::Call { name, arguments } = raised else {
        panic!("outer call")
    };
    assert_eq!(name, "f");
    let [SyntaxTerm::Call { name, arguments }] = arguments.as_slice() else {
        panic!("nested call")
    };
    assert_eq!(name, "g");
    let [
        SyntaxTerm::ProgramExpression(ProgramExpression::Variable(a)),
        SyntaxTerm::ProgramExpression(ProgramExpression::Variable(b)),
    ] = arguments.as_slice()
    else {
        panic!("ordered arguments")
    };
    assert_eq!(a, &"x".into());
    assert_eq!(b, &"y".into());
    assert!(!imported.node().written_call_has_native_output());
    assert_eq!(
        crate::kernel::KernelTermExport::machine_export_count(),
        exports
    );
}

#[test]
fn retained_pure_call_observations_raise_the_written_slots() {
    use crate::kernel::{KernelTermExport, SharedMachineIntegerTerm};

    let _session = crate::kernel::VerificationSession::enter();
    let x = Variable(997_622);
    let y = Variable(997_623);
    let written = OldMachineTerm::PureFunctionApplication {
        name: "f".into(),
        arguments: vec![OldMachineTerm::PureFunctionApplication {
            name: "g".into(),
            arguments: vec![OldMachineTerm::var(x), OldMachineTerm::var(y)],
        }],
    };
    let format = MachineIntegerType::Int32;
    let observation = SharedMachineIntegerTerm::intern(format, written.clone());
    assert!(observation.value_reading().is_none());
    let root = crate::kernel::KernelTerm::machine_observation_leaf(format, observation);
    let exports = KernelTermExport::machine_export_count();
    let (name, words) = MachineOperandView::Shared(&root).word_call().unwrap();
    assert_eq!(name, "f");
    let (nested, children) = words.retained_untyped_call(0).unwrap();
    assert_eq!((nested, children.len()), ("g", 2));
    let selected = children.get(0).unwrap();
    assert_eq!(selected.variable(), Some(&x));
    assert!(!root.node().written_call_has_native_output());

    let raised = raise_kernel_term(
        &root,
        ParameterBinding::default(),
        &ExecutionState::new(),
        &BTreeMap::from([(x, SurfaceBinder::from("x")), (y, SurfaceBinder::from("y"))]),
    )
    .unwrap();
    assert_eq!(
        diagnostics::describe_contract_expression(&raised),
        "f(g(x, y))"
    );
    assert!(!root.node().written_call_has_native_output());
    assert_eq!(KernelTermExport::machine_export_count(), exports);
    assert_eq!(KernelTermExport::machine(&root).unwrap(), written);
}

#[test]
fn mixed_observations_raise_retained_match_slots_without_exporting_their_arms() {
    use crate::kernel::{
        IntegerTerm, KernelMatch, KernelTerm, KernelTermExport, PureFunctionArgument,
        SharedMachineIntegerTerm,
    };

    let _session = crate::kernel::VerificationSession::enter();
    for format in [MachineIntegerType::Int128, MachineIntegerType::UInt128] {
        let scrutinee = KernelMatch::test_scrutinee(vec![]);
        let crate::kernel::AlgebraicTermNode::Variable(selector) = scrutinee.node else {
            unreachable!();
        };
        let x = Variable(996_111);
        let word = OldMachineTerm::AlgebraicMatch {
            scrutinee: Box::new(scrutinee),
            arms: vec![crate::kernel::AlgebraicBitvectorMatchArm {
                variant: "Arm".into(),
                bindings: vec![],
                binding_names: Default::default(),
                body: OldMachineTerm::var(x),
            }],
        };
        let result = MachineIntegerType::Int32;
        let observation = SharedMachineIntegerTerm::intern(
            result,
            OldMachineTerm::ClickFunctionApplication {
                name: "inspect".into(),
                arguments: vec![
                    PureFunctionArgument::Value(
                        format
                            .value_from_term(word)
                            .expect("test value admits its written operand"),
                    ),
                    PureFunctionArgument::Integer(IntegerTerm::constant_i64(7).into()),
                ],
                declared: crate::kernel::DeclaredResultType::int32(),
            },
        );
        let application = observation.captured_machine_application().unwrap().clone();
        let root = KernelTerm::machine_observation_leaf(result, observation);
        let exports = KernelTermExport::machine_export_count();
        let syntax = raise_kernel_term(
            &root,
            ParameterBinding::default(),
            &ExecutionState::new(),
            &BTreeMap::from([
                (selector, SurfaceBinder::from("selector")),
                (x, SurfaceBinder::from("x")),
            ]),
        )
        .unwrap();
        let SyntaxTerm::Call { name, arguments } = syntax else {
            panic!("mixed call")
        };
        assert_eq!(name, "inspect");
        let [SyntaxTerm::AlgebraicMatch { arms, .. }, sibling] = arguments.as_slice() else {
            panic!("typed match and Integer argument")
        };
        assert_eq!(arms.len(), 1);
        assert_eq!(arms[0].variant, "Arm");
        assert_eq!(diagnostics::describe_contract_expression(sibling), "7");
        assert!(!application.has_native_call_output());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}

#[test]
fn unsized_mixed_arguments_raise_without_building_the_nested_call() {
    use crate::kernel::{IntegerTerm, KernelMatch, KernelTermExport, KernelTermImport};

    let _session = crate::kernel::VerificationSession::enter();
    let scrutinee = KernelMatch::test_scrutinee(vec![]);
    let crate::kernel::AlgebraicTermNode::Variable(selector) = scrutinee.node else {
        unreachable!();
    };
    let argument = OldMachineTerm::AlgebraicMatch {
        scrutinee: Box::new(scrutinee),
        arms: vec![crate::kernel::AlgebraicBitvectorMatchArm {
            variant: "Arm".into(),
            bindings: vec![],
            binding_names: Default::default(),
            body: OldMachineTerm::var(Variable(996_112)),
        }],
    };
    let written = OldMachineTerm::PureFunctionApplication {
        name: "outer".into(),
        arguments: vec![OldMachineTerm::ClickFunctionApplication {
            name: "inner".into(),
            arguments: vec![
                crate::kernel::PureFunctionArgument::Integer(IntegerTerm::constant_i64(7).into()),
                crate::kernel::PureFunctionArgument::Value(
                    MachineIntegerType::Int128
                        .value_from_term(argument)
                        .unwrap(),
                ),
            ],
            declared: crate::kernel::DeclaredResultType::int32(),
        }],
    };
    let mut import = KernelTermImport::default();
    let root = import.machine(MachineIntegerType::Int32, &written);
    let (_, words) = MachineOperandView::Shared(&root).word_call().unwrap();
    let mixed = words.retained_untyped_mixed_call(0).unwrap();
    let exports = KernelTermExport::machine_export_count();
    assert_eq!(
        mixed.argument(0, &mut import).ty(),
        &crate::kernel::KernelType::Integer
    );
    assert!(!mixed.has_native_output());
    assert!(!root.node().written_call_has_native_output());
    assert_eq!(KernelTermExport::machine_export_count(), exports);

    let syntax = raise_kernel_term(
        &root,
        ParameterBinding::default(),
        &ExecutionState::new(),
        &BTreeMap::from([
            (selector, SurfaceBinder::from("selector")),
            (Variable(996_112), SurfaceBinder::from("x")),
        ]),
    )
    .unwrap();
    let SyntaxTerm::Call { name, arguments } = syntax else {
        panic!("outer call");
    };
    assert_eq!(name, "outer");
    let [SyntaxTerm::Call { name, arguments }] = arguments.as_slice() else {
        panic!("nested mixed call");
    };
    assert_eq!(name, "inner");
    let [integer, SyntaxTerm::AlgebraicMatch { arms, .. }] = arguments.as_slice() else {
        panic!("ordered Integer and match arguments");
    };
    assert_eq!(diagnostics::describe_contract_expression(integer), "7");
    assert_eq!(arms[0].variant, "Arm");
    assert!(!mixed.has_native_output());
    assert!(!root.node().written_call_has_native_output());
    assert_eq!(KernelTermExport::machine_export_count(), exports);
    assert_eq!(KernelTermExport::machine(&root).unwrap(), written);
}

#[test]
fn pure_machine_layout_calls_raise_to_the_written_query() {
    let _session = crate::kernel::VerificationSession::enter();
    let parameter = crate::kernel::TypeParameterName::intern("T");
    let layout = crate::kernel::SymbolicLayoutName::intern(
        "FrontendQueryLayout",
        vec![("field".into(), ProgramType::Int32)],
    );
    let ProgramExpression::Value(size) = parameter.size_expression() else {
        unreachable!()
    };
    let ProgramExpression::Value(alignment) = parameter.alignment_expression() else {
        unreachable!()
    };
    let SpecExpression::Value(offset) = layout.offset_spec_expression(0) else {
        unreachable!()
    };
    for (value, producer, source) in [
        (size, "sizeof<T>", "sizeof(T)"),
        (alignment, "alignof<T>", "alignof(T)"),
        (
            offset,
            match layout.offset_term(0) {
                OldMachineTerm::PureFunctionApplication { name, .. } => name.leak(),
                _ => unreachable!(),
            },
            "offsetof(FrontendQueryLayout, field)",
        ),
    ] {
        let word = OldMachineTerm::PureFunctionApplication {
            name: producer.into(),
            arguments: vec![],
        };
        let root = value.root().expect("typed layout query").clone();
        let exports = crate::kernel::KernelTermExport::machine_export_count();
        assert_eq!(
            crate::kernel::TypeParameterName::of_size_operand(MachineOperandView::Shared(&root))
                .is_some(),
            producer == "sizeof<T>"
        );
        let raised = raise_kernel_term(
            &root,
            ParameterBinding::default(),
            &ExecutionState::new(),
            &BTreeMap::new(),
        )
        .unwrap();
        assert_eq!(
            crate::kernel::KernelTermExport::machine_export_count(),
            exports
        );
        assert_eq!(diagnostics::describe_contract_expression(&raised), source);
        let SyntaxTerm::ProgramExpression(ProgramExpression::Value(value)) = raised else {
            panic!("layout query program value");
        };
        assert_eq!(value.root(), Some(&root));
        assert_eq!(
            crate::kernel::KernelTermExport::machine_export_count(),
            exports
        );
        assert_eq!(
            value.old_form(),
            &ProgramValue::UInt64(crate::kernel::RetainedUInt64::from_test_word(word))
        );
    }
}

#[test]
fn numeric_float_cast_spellings_match_native_conversions_and_round_trip() {
    let _session = crate::kernel::VerificationSession::enter();
    let sources = [
        (
            "uint8*",
            ProgramValue::typed_pointer(Address::null(), ProgramType::UInt8Pointer),
        ),
        (
            "int128",
            crate::kernel::MachineIntegerType::Int128.symbolic_value(Variable(999943)),
        ),
        (
            "int32",
            crate::kernel::test_terms::int32_literal_value(16_777_217),
        ),
        (
            "int32",
            crate::kernel::test_terms::int32_variable_value(999940),
        ),
        (
            "uint32",
            ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
                OldMachineTerm::uint32_constant(u32::MAX),
            )),
        ),
        ("int64", ProgramValue::int64_literal(i64::MIN)),
        ("uint64", ProgramValue::uint64_literal(u64::MAX)),
        (
            "float",
            crate::kernel::float32(OldMachineTerm::constant(0x80000000)),
        ),
        (
            "float",
            crate::kernel::float32(OldMachineTerm::constant(0x7f800123)),
        ),
        (
            "float",
            crate::kernel::float32(OldMachineTerm::var(Variable(999941))),
        ),
        (
            "double",
            crate::kernel::float64(OldMachineTerm::uint64_constant(0x8000000000000000)),
        ),
        (
            "double",
            crate::kernel::float64(OldMachineTerm::uint64_constant(0xfff8000000000123)),
        ),
        (
            "double",
            crate::kernel::float64(OldMachineTerm::uint64_constant(0x3ff0000010000000)),
        ),
        (
            "double",
            crate::kernel::float64(OldMachineTerm::var(Variable(999942))),
        ),
    ];
    for (source_name, value) in sources {
        let state = ExecutionState::new().with_local("x", value.clone());
        for (target_name, target_type) in [
            ("float", ProgramType::Float32),
            ("double", ProgramType::Float64),
        ] {
            let native = ProgramExpression::Cast {
                expression: Box::new(ProgramExpression::value(value.clone())),
                target_type,
                integer_mode: crate::kernel::IntegerCastMode::CConversion,
                pointee_struct: None,
                pointee_struct_size: None,
                pointee_volatile: false,
                pointee_constant: false,
                explicit_qualification: false,
            };
            let expected = crate::kernel::evaluate_checked_resource_value(
                &state,
                &SpecExpression::ProgramExpression(native),
                Some(&state),
                &PureFactContext::new(),
            );
            let mut text = format!("x as {target_name}");
            for _ in 0..2 {
                let parsed = parser::parse(&format!(
                    "function probe(x: {source_name}) -> {target_name} {{ {text} }}"
                ))
                .unwrap();
                let expression = parsed.click_function_definitions()[0].body().unwrap();
                let spec = crate::surface::lowering::elaborate_fixed_state_expression(
                    expression,
                    BTreeMap::new(),
                    &state,
                    None,
                    ProgramValueBindings::new(),
                    ProgramValueBindings::new(),
                    None,
                    &RecordedStates::new(),
                    SpecDefinitions::new(
                        &PredicateEnvironment::new(&[]),
                        &ClickFunctionEnvironment::new(&[]),
                    ),
                    BTreeSet::new(),
                    BTreeMap::new(),
                )
                .unwrap();
                let actual = crate::kernel::evaluate_checked_resource_value(
                    &state,
                    &spec,
                    Some(&state),
                    &PureFactContext::new(),
                );
                match (&actual, &expected) {
                    (Ok(actual), Ok(expected)) => {
                        assert_eq!(actual, expected, "{source_name}: {text}")
                    }
                    (Err(_), Err(_)) => {}
                    _ => panic!("{source_name}: {text}: {actual:?} vs {expected:?}"),
                }
                text = diagnostics::describe_contract_expression(expression);
                assert!(text.contains(&format!("as {target_name}")), "{text}");
            }
        }
    }
}

#[test]
fn numeric_float_casts_read_historical_and_current_operands() {
    let _session = crate::kernel::VerificationSession::enter();
    let parsed =
        parser::parse("double probe(int32 x) { ensures result == (old(x) + x) as double; }")
            .unwrap();
    let Ensure::Proposition(SyntaxProposition::Comparison {
        right: expression, ..
    }) = parsed.function_blocks()[0].ensures()[0].ensure()
    else {
        panic!("cast postcondition")
    };
    let entry = crate::kernel::test_terms::int32_literal_value(1);
    let current = crate::kernel::test_terms::int32_literal_value(3);
    let state = ExecutionState::new().with_local("x", entry.clone());
    let spec = crate::surface::lowering::elaborate_fixed_state_expression(
        expression,
        BTreeMap::new(),
        &state,
        None,
        ProgramValueBindings::from([("x".into(), entry)]),
        ProgramValueBindings::from([("x".into(), current)]),
        None,
        &RecordedStates::new(),
        SpecDefinitions::new(
            &PredicateEnvironment::new(&[]),
            &ClickFunctionEnvironment::new(&[]),
        ),
        BTreeSet::new(),
        BTreeMap::new(),
    )
    .unwrap();
    let (value, obligations) = crate::kernel::evaluate_checked_resource_value(
        &state,
        &spec,
        Some(&state),
        &PureFactContext::new(),
    )
    .unwrap();
    let value = value.into_native();
    assert_eq!(
        value,
        crate::kernel::float64(OldMachineTerm::uint64_constant(0x4010000000000000))
    );
    assert!(obligations.is_empty());
}

#[test]
fn numeric_float_cast_syntax_keeps_pointer_targets_and_c_style_refusals() {
    for text in [
        "function probe(x: int32) -> float { x as (float) }",
        "function probe(x: int32) -> double { (double)x }",
        "function probe(p: void*) -> void* { p as (float **) }",
    ] {
        let error = parser::parse(text).expect_err("unsupported cast spelling");
        assert_eq!(error.kind, ClickErrorKind::Syntax, "{error:?}");
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.5s in the parallel gate"]
fn common_float_conversions_round_trip_existing_casts() {
    use crate::kernel::KernelFloatType;
    let _session = crate::kernel::VerificationSession::enter();
    let variable = OldMachineTerm::var(Variable(999963));
    let names = (BTreeMap::<_, String>::from([(Variable(999963), "x".to_string())]))
        .into_iter()
        .map(|(var, name)| (var, SurfaceBinder::from(name)))
        .collect::<BTreeMap<_, _>>();
    for (source_spelling, source_type) in [
        ("int8", ProgramType::Int8),
        ("uint8", ProgramType::UInt8),
        ("int16", ProgramType::Int16),
        ("uint16", ProgramType::UInt16),
        ("int32", ProgramType::Int32),
        ("uint32", ProgramType::UInt32),
        ("int64", ProgramType::Int64),
        ("uint64", ProgramType::UInt64),
        ("float", ProgramType::Float32),
        ("double", ProgramType::Float64),
    ] {
        let source_value = match source_type {
            ProgramType::Float32 => crate::kernel::float32(variable.clone()),
            ProgramType::Float64 => crate::kernel::float64(variable.clone()),
            _ => MachineIntegerType::from_program_type(source_type)
                .unwrap()
                .value_from_term(variable.clone())
                .expect("test value admits its written operand"),
        };
        let state = ExecutionState::new().with_local("x", source_value);
        for (format, target_spelling) in [
            (KernelFloatType::Float32, "float"),
            (KernelFloatType::Float64, "double"),
        ] {
            if source_type == format.program_type() {
                continue;
            }
            let source = OldMachineTerm::opaque_conversion(
                format!(
                    "c_{}_to_{}",
                    crate::kernel::program_type_spelling(source_type),
                    crate::kernel::program_type_spelling(format.program_type())
                ),
                variable.clone(),
            );
            let (widen, narrow) = if format == KernelFloatType::Float32 {
                ("c_float32_to_float64", "c_float64_to_float32")
            } else {
                ("c_float64_to_float32", "c_float32_to_float64")
            };
            let nested = OldMachineTerm::opaque_conversion(
                narrow,
                OldMachineTerm::opaque_conversion(widen, source.clone()),
            );
            for source in [source, nested] {
                let expected = format.value(source.clone());
                let root = crate::kernel::KernelTermImport::default().float(format, &source);
                let surface =
                    raise_kernel_term(&root, ParameterBinding::default(), &state, &names).unwrap();
                let text = diagnostics::describe_contract_expression(&surface);
                let parsed = parser::parse(&format!(
                    "function probe(x: {source_spelling}) -> {target_spelling} {{ {text} }}"
                ))
                .unwrap_or_else(|error| panic!("{text}: {error}"));
                let spec = crate::surface::lowering::elaborate_fixed_state_expression(
                    parsed.click_function_definitions()[0].body().unwrap(),
                    BTreeMap::new(),
                    &state,
                    None,
                    ProgramValueBindings::new(),
                    ProgramValueBindings::new(),
                    None,
                    &RecordedStates::new(),
                    SpecDefinitions::new(
                        &PredicateEnvironment::new(&[]),
                        &ClickFunctionEnvironment::new(&[]),
                    ),
                    BTreeSet::new(),
                    BTreeMap::new(),
                )
                .unwrap();
                let (value, _) = crate::kernel::evaluate_checked_resource_value(
                    &state,
                    &spec,
                    Some(&state),
                    &PureFactContext::new(),
                )
                .unwrap();
                let value = value.into_native();
                assert_eq!(value, expected, "{text}");
            }
        }
    }
}

#[test]
fn common_float_to_integer_conversions_round_trip_with_definedness() {
    let _session = crate::kernel::VerificationSession::enter();
    let variable = OldMachineTerm::var(Variable(999963));
    let names = (BTreeMap::<_, String>::from([(Variable(999963), "x".to_string())]))
        .into_iter()
        .map(|(var, name)| (var, SurfaceBinder::from(name)))
        .collect::<BTreeMap<_, _>>();
    for (source_spelling, source_type) in [
        ("float", ProgramType::Float32),
        ("double", ProgramType::Float64),
    ] {
        let source_value = match source_type {
            ProgramType::Float32 => crate::kernel::float32(variable.clone()),
            ProgramType::Float64 => crate::kernel::float64(variable.clone()),
            _ => MachineIntegerType::from_program_type(source_type)
                .unwrap()
                .value_from_term(variable.clone())
                .expect("test value admits its written operand"),
        };
        let state = ExecutionState::new().with_local("x", source_value);
        for (format, target_spelling) in [
            (MachineIntegerType::Int8, "int8"),
            (MachineIntegerType::UInt8, "uint8"),
            (MachineIntegerType::Int16, "int16"),
            (MachineIntegerType::UInt16, "uint16"),
            (MachineIntegerType::Int32, "int32"),
            (MachineIntegerType::UInt32, "uint32"),
            (MachineIntegerType::Int64, "int64"),
            (MachineIntegerType::UInt64, "uint64"),
        ] {
            if source_type == format.program_type() {
                continue;
            }
            let source = OldMachineTerm::opaque_conversion(
                format!(
                    "c_{}_to_{}",
                    crate::kernel::program_type_spelling(source_type),
                    crate::kernel::program_type_spelling(format.program_type())
                ),
                variable.clone(),
            );
            {
                let expected = format
                    .value_from_term(source.clone())
                    .expect("written test value");
                let root = crate::kernel::KernelTermImport::default().machine(format, &source);
                let surface =
                    raise_kernel_term(&root, ParameterBinding::default(), &state, &names).unwrap();
                let text = diagnostics::describe_contract_expression(&surface);
                let parsed = parser::parse(&format!(
                    "function probe(x: {source_spelling}) -> {target_spelling} {{ {text} }}"
                ))
                .unwrap_or_else(|error| panic!("{text}: {error}"));
                let spec = crate::surface::lowering::elaborate_fixed_state_expression(
                    parsed.click_function_definitions()[0].body().unwrap(),
                    BTreeMap::new(),
                    &state,
                    None,
                    ProgramValueBindings::new(),
                    ProgramValueBindings::new(),
                    None,
                    &RecordedStates::new(),
                    SpecDefinitions::new(
                        &PredicateEnvironment::new(&[]),
                        &ClickFunctionEnvironment::new(&[]),
                    ),
                    BTreeSet::new(),
                    BTreeMap::new(),
                )
                .unwrap();
                let (value, obligations) = crate::kernel::evaluate_checked_resource_value(
                    &state,
                    &spec,
                    Some(&state),
                    &PureFactContext::new(),
                )
                .unwrap();
                let value = value.into_native();
                assert_eq!(value, expected, "{text}");
                assert!(
                    !obligations.is_empty(),
                    "symbolic conversion must retain its definedness obligations: {text}"
                );
            }
        }
    }
}

#[test]
fn common_float_predicates_round_trip_existing_spelling() {
    let _session = crate::kernel::VerificationSession::enter();
    let variable = OldMachineTerm::var(Variable(999977));
    let names = (BTreeMap::<_, String>::from([(Variable(999977), "x".to_string())]))
        .into_iter()
        .map(|(var, name)| (var, SurfaceBinder::from(name)))
        .collect::<BTreeMap<_, _>>();
    for (spelling, value) in [
        ("float", crate::kernel::float32(variable.clone())),
        ("double", crate::kernel::float64(variable.clone())),
    ] {
        let state = ExecutionState::new().with_local("x", value);
        let mut conditions = vec![];
        for operator in [
            crate::kernel::ComparisonOperator::Equal,
            crate::kernel::ComparisonOperator::NotEqual,
            crate::kernel::ComparisonOperator::LessThan,
            crate::kernel::ComparisonOperator::LessEqual,
            crate::kernel::ComparisonOperator::GreaterThan,
            crate::kernel::ComparisonOperator::GreaterEqual,
        ] {
            conditions.push(crate::kernel::FloatCondition::Comparison {
                operator,
                left: Box::new(variable.clone()),
                right: Box::new(variable.clone()),
            });
        }
        for classification in [
            crate::kernel::FloatClassification::Finite,
            crate::kernel::FloatClassification::Infinite,
            crate::kernel::FloatClassification::Zero,
            crate::kernel::FloatClassification::Subnormal,
            crate::kernel::FloatClassification::Nan,
        ] {
            conditions.push(crate::kernel::FloatCondition::Classification {
                classification,
                value: Box::new(variable.clone()),
            });
        }
        for condition in conditions {
            let condition = if spelling == "float" {
                crate::kernel::KernelFloatType::Float32.written_predicate(&condition)
            } else {
                crate::kernel::KernelFloatType::Float64.written_predicate(&condition)
            };
            let root = condition.kernel_operand();

            let surface =
                raise_kernel_term(&root, ParameterBinding::default(), &state, &names).unwrap();
            let text = diagnostics::describe_contract_expression(&surface);
            let parsed = parser::parse(&format!(
                "function probe(x: {spelling}) -> Bool {{ {text} }}"
            ))
            .unwrap();
            // The clause reads `x` in the state it is evaluated in.
            let spec = crate::surface::lowering::elaborate_fixed_state_expression(
                parsed.click_function_definitions()[0].body().unwrap(),
                BTreeMap::new(),
                &state,
                Some(&state),
                ProgramValueBindings::new(),
                ProgramValueBindings::new(),
                None,
                &RecordedStates::new(),
                SpecDefinitions::new(
                    &PredicateEnvironment::new(&[]),
                    &ClickFunctionEnvironment::new(&[]),
                ),
                BTreeSet::new(),
                BTreeMap::new(),
            );
            let spec = spec.unwrap();
            let (value, obligations) = crate::kernel::evaluate_checked_resource_value(
                &state,
                &spec,
                Some(&state),
                &PureFactContext::new(),
            )
            .unwrap();
            let value = value.into_native();
            assert_eq!(value, ProgramValue::of_stored_bool(condition), "{text}");
            assert!(obligations.is_empty(), "{text}");
            let before = diagnostics::describe_contract_expression(&surface);
            let _ = crate::kernel::KernelTermExport::default()
                .argument(&root)
                .unwrap();
            let after =
                raise_kernel_term(&root, ParameterBinding::default(), &state, &names).unwrap();
            assert_eq!(diagnostics::describe_contract_expression(&after), before);
        }
    }
}

#[test]
fn common_float_calls_round_trip_existing_function_syntax() {
    let _session = crate::kernel::VerificationSession::enter();
    for (format, spelling) in [
        (crate::kernel::KernelFloatType::Float32, "float"),
        (crate::kernel::KernelFloatType::Float64, "double"),
    ] {
        let variable = OldMachineTerm::var(Variable(1008204));
        let names = (BTreeMap::<_, String>::from([(Variable(1008204), "x".to_string())]))
            .into_iter()
            .map(|(var, name)| (var, SurfaceBinder::from(name)))
            .collect::<BTreeMap<_, _>>();
        let state = ExecutionState::new().with_local("x", format.value(variable.clone()));
        let source = OldMachineTerm::ClickFunctionApplication {
            name: "step".into(),
            arguments: vec![crate::kernel::PureFunctionArgument::Value(format.value(
                OldMachineTerm::ClickFunctionApplication {
                    name: "step".into(),
                    arguments: vec![crate::kernel::PureFunctionArgument::Value(
                        format.value(variable),
                    )],
                    declared: crate::kernel::DeclaredResultType::int32(),
                },
            ))],
            declared: crate::kernel::DeclaredResultType::int32(),
        };
        let root = crate::kernel::KernelTermImport::default().float(format, &source);
        let surface =
            raise_kernel_term(&root, ParameterBinding::default(), &state, &names).unwrap();
        let text = diagnostics::describe_contract_expression(&surface);
        let parsed = parser::parse(&format!("function step(x: {spelling}) -> {spelling} {{ x }} function probe(x: {spelling}) -> {spelling} {{ {text} }}")).unwrap();
        let spec = crate::surface::lowering::elaborate_fixed_state_expression(
            parsed
                .click_function_definitions()
                .last()
                .unwrap()
                .body()
                .unwrap(),
            BTreeMap::new(),
            &state,
            None,
            ProgramValueBindings::new(),
            ProgramValueBindings::new(),
            None,
            &RecordedStates::new(),
            SpecDefinitions::new(
                &PredicateEnvironment::new(&[]),
                &ClickFunctionEnvironment::new(parsed.click_function_definitions()),
            ),
            BTreeSet::new(),
            BTreeMap::new(),
        )
        .unwrap();
        let (value, obligations) = crate::kernel::evaluate_checked_resource_value(
            &state,
            &spec,
            Some(&state),
            &PureFactContext::new(),
        )
        .unwrap();
        let value = value.into_native();
        assert_eq!(value, format.value(source), "{text}");
        assert!(obligations.is_empty());
    }
}

#[test]
fn mixed_float_boolean_calls_round_trip_existing_surface_syntax() {
    let _session = crate::kernel::VerificationSession::enter();
    let variable = OldMachineTerm::var(Variable(1008516));
    let names = (BTreeMap::<_, String>::from([(Variable(1008516), "x".to_string())]))
        .into_iter()
        .map(|(var, name)| (var, SurfaceBinder::from(name)))
        .collect::<BTreeMap<_, _>>();
    let state = ExecutionState::new().with_local("x", crate::kernel::float32(variable.clone()));
    let condition = crate::kernel::KernelFloatType::Float32.written_predicate(
        &crate::kernel::FloatCondition::Comparison {
            operator: crate::kernel::ComparisonOperator::LessThan,
            left: Box::new(variable.clone()),
            right: Box::new(OldMachineTerm::constant(0)),
        },
    );
    let source = OldMachineTerm::ClickFunctionApplication {
        name: "mixed_sink".into(),
        arguments: vec![
            crate::kernel::PureFunctionArgument::Value(ProgramValue::of_stored_bool(condition)),
            crate::kernel::PureFunctionArgument::Value(crate::kernel::float32(
                OldMachineTerm::ClickFunctionApplication {
                    name: "mixed_seed".into(),
                    arguments: vec![crate::kernel::PureFunctionArgument::Value(
                        crate::kernel::float32(variable),
                    )],
                    declared: crate::kernel::DeclaredResultType::int32(),
                },
            )),
        ],
        declared: crate::kernel::DeclaredResultType::int32(),
    };
    let root = crate::kernel::KernelTermImport::default()
        .float(crate::kernel::KernelFloatType::Float64, &source);
    assert!(
        root.children()
            .iter()
            .all(|child| !child.requires_native_argument_input())
    );
    let surface = raise_kernel_term(&root, ParameterBinding::default(), &state, &names).unwrap();
    let text = diagnostics::describe_contract_expression(&surface);
    let parsed = parser::parse(&format!("function mixed_seed(x: float) -> float {{ x }} function mixed_sink(flag: Bool, x: float) -> double {{ x as double }} function probe(x: float) -> double {{ {text} }}")).unwrap();
    // The clause reads `x` in the state it is evaluated in.
    let spec = crate::surface::lowering::elaborate_fixed_state_expression(
        parsed
            .click_function_definitions()
            .last()
            .unwrap()
            .body()
            .unwrap(),
        BTreeMap::new(),
        &state,
        Some(&state),
        ProgramValueBindings::new(),
        ProgramValueBindings::new(),
        None,
        &RecordedStates::new(),
        SpecDefinitions::new(
            &PredicateEnvironment::new(&[]),
            &ClickFunctionEnvironment::new(parsed.click_function_definitions()),
        ),
        BTreeSet::new(),
        BTreeMap::new(),
    );
    let spec = spec.unwrap();
    let (value, obligations) = crate::kernel::evaluate_checked_resource_value(
        &state,
        &spec,
        Some(&state),
        &PureFactContext::new(),
    )
    .unwrap();
    let value = value.into_native();
    assert_eq!(value, crate::kernel::float64(source), "{text}");
    assert!(obligations.is_empty());
}

#[test]
fn shared_pointer_call_arguments_keep_exact_native_name_policy() {
    let _session = crate::kernel::VerificationSession::enter();
    let pointer = crate::kernel::Pointer::new(
        Address::symbolic(Variable(1008590)),
        ProgramType::Int32Pointer,
    );
    let value = ProgramValue::Pointer(pointer);
    let argument = crate::kernel::PureFunctionArgument::Value(value.clone());
    let root = crate::kernel::KernelTermImport::default().argument(&argument);
    let state = ExecutionState::new().with_local("p", value.clone());
    let bound = BTreeMap::<Variable, SurfaceBinder>::new();
    for names in [vec![], vec![(value.clone(), "exact_p".into())]] {
        with_proof_local_value_names(names, || {
            let native = synthesize_legacy_call_argument(
                &argument,
                ParameterBinding::default(),
                &state,
                &bound,
            );
            let shared = raise_call_argument(&root, ParameterBinding::default(), &state, &bound);
            assert_eq!(shared, native);
            let call = synthesize_surface_call(
                "pointer_probe",
                std::slice::from_ref(&argument),
                ParameterBinding::default(),
                &state,
                &bound,
            );
            assert_eq!(
                call,
                native.map(|argument| SyntaxTerm::Call {
                    name: "pointer_probe".into(),
                    arguments: vec![argument],
                })
            );
        });
    }
}

/// Reduced from the inclusive-range loop's signed `0 <= total` premise.
/// There is one named word, no program execution, and no recorded snapshot.
fn comparison_over_named_word_round_trip(
    local_type: MachineIntegerType,
    comparison_type: MachineIntegerType,
) {
    let _session = crate::kernel::VerificationSession::enter();
    let word = OldMachineTerm::var(Variable(730_001));
    let state = ExecutionState::new().with_local(
        "x",
        match local_type {
            MachineIntegerType::Int32 => crate::kernel::int32(word.clone()),
            MachineIntegerType::UInt32 => ProgramValue::UInt32(
                crate::kernel::RetainedUInt32::from_written_word(word.clone()),
            ),
            _ => unreachable!(),
        },
    );
    let mut import = crate::kernel::KernelTermImport::for_exact_field_inputs();
    let root = crate::kernel::KernelTerm::boolean_comparison_raw(
        comparison_type,
        CompareRelation::LessEqual,
        [&OldMachineTerm::constant(0), &word]
            .map(|operand| import.machine(comparison_type, operand)),
    );
    let original =
        Proposition::condition_is(StoredConditionTerm::from_root(root.clone()).unwrap(), true);
    let surface = synthesize_surface_proposition(&original, ParameterBinding::default(), &state)
        .expect("one current local names the only variable");

    let text = crate::surface::printing::source_click_proposition(&surface);
    let lowered = relower_written_proposition(&surface, &state).unwrap();
    assert_eq!(lowered, original, "raised source: {text}");
}

#[test]
fn signed_comparison_over_a_signed_local_round_trips() {
    comparison_over_named_word_round_trip(MachineIntegerType::Int32, MachineIntegerType::Int32);
}

#[test]
fn unsigned_comparison_over_an_unsigned_local_round_trips() {
    comparison_over_named_word_round_trip(MachineIntegerType::UInt32, MachineIntegerType::UInt32);
}

fn raw_signed_nonnegative(word: OldMachineTerm) -> Proposition {
    Proposition::condition_is(
        raw_machine_comparison(
            MachineIntegerType::Int32,
            CompareRelation::LessEqual,
            &OldMachineTerm::constant(0),
            &word,
        ),
        true,
    )
}

#[test]
fn unsigned_small_bound_produces_round_tripping_signed_facts() {
    let word = OldMachineTerm::var(Variable(730_002));
    let raw_signed_bound = raw_signed_nonnegative(word.clone());
    let converted_signed_bound = raw_signed_nonnegative(OldMachineTerm::sign_cast32(
        MachineIntegerType::UInt32,
        MachineIntegerType::Int32,
        word.clone(),
    ));
    let parent = PureFactContext::new();
    assert!(!parent.contains_assumed_exact(&raw_signed_bound));
    let small = parent.clone().assume_condition_field(
        StoredConditionTerm::unsigned_less_equal(word.clone(), OldMachineTerm::constant(256)),
        true,
    );
    assert!(!small.contains_assumed_exact(&raw_signed_bound));
    let state = ExecutionState::new().with_local(
        "x",
        ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
            word.clone(),
        )),
    );
    let signed_word = OldMachineTerm::sign_cast32(
        MachineIntegerType::UInt32,
        MachineIntegerType::Int32,
        word.clone(),
    );
    let upper = Proposition::condition_is(
        raw_machine_comparison(
            MachineIntegerType::Int32,
            CompareRelation::LessEqual,
            &signed_word,
            &OldMachineTerm::constant(256),
        ),
        true,
    );
    for fact in [&converted_signed_bound, &upper] {
        assert!(small.contains_assumed_exact(fact));
        let surface = synthesize_surface_proposition(fact, ParameterBinding::default(), &state)
            .expect("the derived signed bound has a typed Surface form");
        let text = crate::surface::printing::source_click_proposition(&surface);
        assert_eq!(
            relower_written_proposition(&surface, &state).unwrap(),
            *fact,
            "{text}"
        );
    }
    let beyond_sign_bit = parent.assume_condition_field(
        StoredConditionTerm::unsigned_less_equal(word, OldMachineTerm::constant(0x8000_0000)),
        true,
    );
    assert!(!beyond_sign_bit.contains_assumed_exact(&raw_signed_bound));
    assert!(!beyond_sign_bit.contains_assumed_exact(&converted_signed_bound));
}

#[test]
fn unsigned_small_bound_recovers_an_already_converted_signed_source() {
    let signed = OldMachineTerm::var(Variable(730_003));
    let unsigned = OldMachineTerm::sign_cast32(
        MachineIntegerType::Int32,
        MachineIntegerType::UInt32,
        signed.clone(),
    );
    let facts = PureFactContext::new().assume_condition_field(
        StoredConditionTerm::unsigned_less_equal(unsigned, OldMachineTerm::constant(256)),
        true,
    );
    assert!(facts.contains_assumed_exact(&raw_signed_nonnegative(signed)));
}

#[test]
fn shared_constructor_fields_preserve_native_spelling_and_refusals() {
    use crate::kernel::{
        AlgebraicTermNode, AlgebraicValue, KernelMatch, KernelTermExport, KernelTermImport,
    };
    let _session = crate::kernel::VerificationSession::enter();
    let variable = Variable(999981);
    let names = (BTreeMap::<_, String>::from([(variable, "item".into())]))
        .into_iter()
        .map(|(var, name)| (var, SurfaceBinder::from(name)))
        .collect::<BTreeMap<_, _>>();
    let state = ExecutionState::new();
    let word = OldMachineTerm::var(variable);
    for value in [
        crate::kernel::int32(word.clone()),
        ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
            word.clone(),
        )),
        ProgramValue::Int64(crate::kernel::RetainedInt64::from_test_word(word.clone())),
        ProgramValue::UInt64(crate::kernel::RetainedUInt64::from_test_word(word.clone())),
        crate::kernel::int8(word.clone()),
        crate::kernel::uint8(word.clone()),
        MachineIntegerType::Int16.symbolic_value(variable),
        MachineIntegerType::UInt16.symbolic_value(variable),
        ProgramValue::from_written_bool(word),
        int32(7),
        ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
            OldMachineTerm::uint32_constant(7),
        )),
        ProgramValue::uint64_literal(0),
        ProgramValue::bool_constant(true),
        ProgramValue::bool_constant(false),
        ProgramValue::bool_variable(variable),
    ] {
        let mut native =
            KernelMatch::test_scrutinee(vec![crate::kernel::AlgebraicValueType::Program(
                value.program_type(),
            )]);
        native.node = AlgebraicTermNode::Constructor {
            variant: "Arm".into(),
            fields: vec![AlgebraicValue::Program(value)],
        };
        let expected =
            synthesize_surface_algebraic(&native, ParameterBinding::default(), &state, &names);
        assert!(
            expected.is_some(),
            "constructor field needs a Surface spelling"
        );
        let root = KernelTermImport::default().algebraic(&native);
        let exports = KernelTermExport::algebraic_export_count();
        assert_eq!(
            raise_kernel_term(&root, ParameterBinding::default(), &state, &names),
            expected
        );
        assert_eq!(KernelTermExport::algebraic_export_count(), exports);
    }
}

#[test]
fn shared_algebraic_reads_and_variables_raise_without_tree_exports() {
    use crate::kernel::{
        AlgebraicTerm, AlgebraicTermNode, KernelTermExport, KernelTermImport, TypeParameterName,
    };
    let _session = crate::kernel::VerificationSession::enter();
    let ty = TypeParameterName::intern("ReadBoundary");
    let state = ExecutionState::new();
    let pointer = Address::symbolic(Variable(999983));
    let parameters = vec![crate::languages::interface::ImportedParameter::new(
        InterfaceType::ParameterPointer(ty),
        "p".into(),
        None,
    )];
    let arguments = vec![ProgramExpression::value(ProgramValue::typed_pointer(
        pointer.clone(),
        ProgramType::ParameterPointer(ty),
    ))];
    let binding = ParameterBinding::new(&parameters, &arguments);
    let variable = Variable(999984);
    let names = (BTreeMap::<_, String>::from([(variable, "value".into())]))
        .into_iter()
        .map(|(var, name)| (var, SurfaceBinder::from(name)))
        .collect::<BTreeMap<_, _>>();
    for node in [
        AlgebraicTermNode::Variable(variable),
        AlgebraicTermNode::MemoryLoad {
            point: crate::kernel::ProgramPoint::at(&crate::kernel::intern_memory_ref(
                state.memory(),
            )),
            pointer: Box::new(pointer.clone()),
        },
    ] {
        let native = AlgebraicTerm {
            algebraic_type: ty.algebraic_type(),
            node,
        };
        let expected = synthesize_surface_algebraic(&native, binding, &state, &names).unwrap();
        let root = KernelTermImport::default().algebraic(&native);
        let exports = KernelTermExport::algebraic_export_count();
        assert_eq!(
            raise_kernel_term(&root, binding, &state, &names),
            Some(expected)
        );
        assert_eq!(KernelTermExport::algebraic_export_count(), exports);
    }
}

#[test]
fn shared_boolean_raising_preserves_overflow_and_algebraic_spelling() {
    use crate::kernel::{
        AlgebraicTermNode, AlgebraicValue, AlgebraicValueType, KernelMatch, KernelTermExport,
        MachineOperandView,
    };
    let _session = crate::kernel::VerificationSession::enter();
    let variable = Variable(999986);
    let names = (BTreeMap::<_, String>::from([(variable, "x".into())]))
        .into_iter()
        .map(|(var, name)| (var, SurfaceBinder::from(name)))
        .collect::<BTreeMap<_, _>>();
    let state = ExecutionState::new();
    let assert_raised_bool = |root: &crate::kernel::KernelTerm, expected| {
        let exports = (
            KernelTermExport::machine_export_count(),
            KernelTermExport::algebraic_export_count(),
        );
        assert_eq!(
            raise_kernel_term(root, ParameterBinding::default(), &state, &names),
            Some(expected)
        );
        assert_eq!(
            (
                KernelTermExport::machine_export_count(),
                KernelTermExport::algebraic_export_count()
            ),
            exports
        );
    };
    let word = OldMachineTerm::var(variable);
    let name =
        SyntaxTerm::ProgramExpression(ProgramExpression::Variable(names[&variable].clone().into()));
    for format in [MachineIntegerType::Int32, MachineIntegerType::Int64] {
        for (op, expression) in [
            (OverflowOperation::Add, SyntaxTerm::Add as fn(_, _) -> _),
            (OverflowOperation::Subtract, SyntaxTerm::Subtract),
            (OverflowOperation::Multiply, SyntaxTerm::Multiply),
        ] {
            let condition = StoredConditionTerm::written_overflow(
                format,
                op,
                [&word, &word].map(MachineOperandView::Old),
            );
            let root = condition.root().unwrap();
            let spell = |held| {
                synthesize_surface_atomic_proposition(
                    &Proposition::ConditionIs(condition.clone(), held),
                    ParameterBinding::default(),
                    &state,
                    &names,
                )
                .unwrap()
            };
            let defined = SyntaxProposition::Defined {
                expression: expression(Box::new(name.clone()), Box::new(name.clone())),
            };
            assert_eq!(spell(false), defined);
            let overflow = SyntaxProposition::Not(Box::new(defined));
            assert_eq!(spell(true), overflow);
            assert_raised_bool(root, proposition_bool_value(overflow).unwrap());
            assert!(!root.has_cached_native_argument());
        }
    }
    let unsigned = OldMachineTerm::uint32_constant(7);
    let mixed_bool = crate::kernel::StoredConditionTerm::written_overflow(
        MachineIntegerType::Int32,
        OverflowOperation::Add,
        [&unsigned, &OldMachineTerm::var(variable)].map(crate::kernel::MachineOperandView::Old),
    );
    let raised_bool = synthesize_surface_bool(
        mixed_bool.producer_view(),
        ParameterBinding::default(),
        &ExecutionState::new(),
        &names,
    );

    let mixed = Proposition::condition_is(mixed_bool, false);
    let expected = SyntaxTerm::ProgramExpression(ProgramExpression::value(ProgramValue::UInt32(
        crate::kernel::RetainedUInt32::from_written_word(unsigned),
    )));
    let defined = synthesize_surface_atomic_proposition(
        &mixed,
        ParameterBinding::default(),
        &ExecutionState::new(),
        &names,
    )
    .expect("written definedness");
    assert!(
        matches!(&defined, SyntaxProposition::Defined { expression: SyntaxTerm::Add(left, _) } if **left == expected)
    );
    assert_eq!(
        raised_bool,
        Some(proposition_bool_value(SyntaxProposition::Not(Box::new(defined))).unwrap())
    );
    let literal = OldMachineTerm::int64_constant(23);
    let state_with_local = ExecutionState::new().with_local(
        "named_literal",
        ProgramValue::Int64(crate::kernel::RetainedInt64::from_test_word(
            literal.clone(),
        )),
    );
    let guard = StoredConditionTerm::written_overflow(
        MachineIntegerType::Int64,
        OverflowOperation::Add,
        [&literal, &word].map(MachineOperandView::Old),
    );
    let defined = synthesize_surface_atomic_proposition(
        &Proposition::condition_is(guard, false),
        ParameterBinding::default(),
        &state_with_local,
        &names,
    )
    .expect("written definedness with a wide literal");
    let expected_literal = SyntaxTerm::ProgramExpression(ProgramExpression::value(
        ProgramValue::Int64(crate::kernel::RetainedInt64::from_test_word(literal)),
    ));
    assert!(
        matches!(&defined, SyntaxProposition::Defined { expression: SyntaxTerm::Add(left, _) } if **left == expected_literal)
    );
    let mut constructor =
        KernelMatch::test_scrutinee(vec![AlgebraicValueType::Program(ProgramType::Int32)]);
    constructor.node = AlgebraicTermNode::Constructor {
        variant: "Arm".into(),
        fields: vec![AlgebraicValue::Program(int32(7))],
    };
    let root = StoredConditionTerm::algebraic_equal(&constructor, &constructor).kernel_operand();
    let operand =
        synthesize_surface_algebraic(&constructor, ParameterBinding::default(), &state, &names)
            .unwrap();
    let expected = proposition_bool_value(SyntaxProposition::Comparison {
        left: operand.clone(),
        operator: ComparisonOperator::Equal,
        right: operand,
    })
    .unwrap();
    assert_raised_bool(&root, expected.clone());
    let _ = crate::kernel::KernelTermExport::default()
        .argument(&root)
        .unwrap();

    assert_raised_bool(&root, expected);
}

#[derive(Clone, Copy)]
enum EqualityProducer {
    Address,
    Offset,
    Pointer,
}

#[test]
fn equality_certificates_cite_each_admitted_declaration() {
    for producer in [EqualityProducer::Address, EqualityProducer::Pointer] {
        for order in [[0, 1], [1, 0]] {
            for raise_before_admission in [false, true] {
                check_equality_certificate(producer, order, raise_before_admission);
            }
        }
    }
}

#[test]
fn scaled_offset_certificates_cite_each_admitted_declaration() {
    for order in [[0, 1], [1, 0]] {
        for raise_before_admission in [false, true] {
            check_equality_certificate(EqualityProducer::Offset, order, raise_before_admission);
        }
    }
}

fn check_equality_certificate(
    producer: EqualityProducer,
    order: [usize; 2],
    raise_before_admission: bool,
) {
    use crate::kernel::{
        KernelTerm, LoadKind, LocalBindingId, LocalFunctionId, LocalStorageInstance, Pointer,
        PointerEquality,
    };

    let _session = crate::kernel::VerificationSession::enter();
    let declarations = [
        ("first", ProgramType::Int32),
        ("second", ProgramType::Int64),
    ];
    let locals = declarations.map(|(name, ty)| {
        let binding = LocalBindingId::new(
            LocalFunctionId::new(None, "address_equality".into()),
            false,
            0,
            Some(name.into()),
        );
        binding.initialize_program_type(ty);
        Address::new(
            AddressBase::AutomaticLocal {
                binding,
                instance: LocalStorageInstance::Implicit,
            },
            AddressOffset::constant(0),
        )
    });
    assert_eq!(locals[0], locals[1]);
    let pointer = |a: &Address| Pointer::new(a.clone(), ProgramType::UInt8Pointer);
    let other = Address::symbolic(Variable(99832));
    let other = match producer {
        EqualityProducer::Address => pointer(&locals[0]).with_address(other),
        _ => pointer(&other),
    };
    let state = ExecutionState::new()
        .begin_function_entry_memory()
        .with_local("other", ProgramValue::Pointer(other.clone()));
    let equality = |i: usize, local: &Address| {
        let field = match producer {
            EqualityProducer::Address | EqualityProducer::Pointer => {
                let mut local = pointer(local);
                if matches!(producer, EqualityProducer::Pointer) {
                    use crate::kernel::effective_type::{CAccessClass, CScalarClass};
                    local = local
                        .with_declared_object_class(Some(CAccessClass::Scalar(CScalarClass::Int)));
                }
                let pair = if i == 0 {
                    [&local, &other]
                } else {
                    [&other, &local]
                };
                StoredConditionTerm::logical_pointer_equal(pair[0], pair[1])
            }
            EqualityProducer::Offset => {
                // A displacement has no base of its own. The address of its
                // index read carries the local declaration.
                // Admit the read selected for a load at this state. The state
                // itself and the selected cell can have different read views.
                let read = crate::kernel::canonical_form_of_load_at(
                    &state.program_point(),
                    local.clone(),
                    LoadKind::Int32,
                );
                let index = AddressOffset::scaled_int32_node(read, 4);
                let limit = AddressOffset::scaled_int32_node(OldMachineTerm::constant(9), 4);
                let offsets = if i == 0 {
                    [index, limit]
                } else {
                    [limit, index]
                };
                StoredConditionTerm::from_root(KernelTerm::address_offset_equal_raw(
                    offsets.map(|o| o.shared().clone()),
                ))
                .unwrap()
            }
        };
        assert!(matches!(
            (producer, field.pointer_equality()),
            (EqualityProducer::Address, Some(PointerEquality::Address(_)))
                | (EqualityProducer::Offset, Some(PointerEquality::Offset(_)))
                | (EqualityProducer::Pointer, Some(PointerEquality::Pointer(_)))
        ));
        let proposition = Proposition::condition_is(field, true);
        if raise_before_admission {
            synthesize_surface_proposition(&proposition, ParameterBinding::default(), &state)
                .expect("raise the written operands before admission");
        }
        proposition
    };
    let mut facts = PureFactContext::new();
    for i in order {
        facts = facts.assume_proposition(equality(i, &locals[i]));
    }
    for (i, (name, ty)) in declarations.into_iter().enumerate() {
        // Query the same numeric address through the other declaration.
        // The supporting premise must still name its admitted producer.
        let query = equality(i, &locals[1 - i]);
        assert_eq!(query, equality(i, &locals[i]));
        let (known, consulted) = crate::kernel::collect_consulted_premises(|| {
            crate::kernel::capture_implicit_consulted_premises(|| facts.proves_exact(&query))
        });
        assert!(known);
        let proof =
            crate::kernel::search::ProofSearch::derive_solve_proposition(&facts, &query).unwrap();
        for premises in [consulted, proof.context_premises()] {
            let [premise] = premises.as_slice() else {
                panic!("expected one premise: {premises:?}")
            };
            let raised =
                synthesize_surface_proposition(premise, ParameterBinding::default(), &state)
                    .expect("raise the admitted premise");
            let SyntaxProposition::Comparison {
                left,
                operator: ComparisonOperator::Equal,
                right,
            } = &raised
            else {
                panic!("expected comparison: {raised:?}")
            };
            let operand = if i == 0 { left } else { right };
            let address_term = if matches!(producer, EqualityProducer::Offset) {
                let SyntaxTerm::MemoryLoad {
                    pointer,
                    value_type: ProgramType::Int32,
                    ..
                } = operand
                else {
                    panic!("expected an int32 index read: {operand:?}");
                };
                pointer.as_ref()
            } else {
                operand
            };
            let SyntaxTerm::ProgramExpression(address) = address_term else {
                panic!("expected a program address: {address_term:?}");
            };
            let Some(local) = address.pointer_literal() else {
                panic!("expected local address: {address:?}");
            };
            assert_local_declaration(local.address(), name, ty);
            if matches!(producer, EqualityProducer::Pointer) {
                use crate::kernel::effective_type::{CAccessClass, CScalarClass};
                assert_eq!(
                    local.object_class(),
                    Some(CAccessClass::Scalar(CScalarClass::Int))
                );
            }
            let relowered =
                relower_written_proposition(&raised, &state).expect("lower the raised operands");
            let replay = if matches!(producer, EqualityProducer::Offset) {
                // Surface compares the two indices. Restore the common byte
                // stride to those lowered operands before replaying this certificate.
                let Proposition::ConditionIs(comparison, true) = &relowered else {
                    panic!("expected an index comparison: {relowered:?}");
                };
                let (_, CompareRelation::Equal, indices) =
                    comparison.producer_view().comparison().unwrap()
                else {
                    panic!("expected equal indices");
                };
                // Word-equality lowering can put its literal on either side.
                // Restore the source orientation before applying the stride.
                let mut indices = indices;
                if indices[i].written_read_point().is_none() {
                    indices.swap(0, 1);
                }
                let (_, address, kind) = indices[i]
                    .written_read_point()
                    .expect("lowered structural index read");
                let AddressBase::AutomaticLocal { binding, .. } = &address.base else {
                    panic!("expected lowered index address: {address:?}");
                };
                assert_eq!(
                    (binding.spelling(), binding.program_type(), kind),
                    (Some(name), Some(ty), LoadKind::Int32),
                    "lowered read selected another declaration"
                );
                assert_eq!(indices[1 - i].literal().and_then(|v| v.as_const()), Some(9));
                let offsets = indices.map(|index| {
                    AddressOffset::scaled_int32_node(
                        index.written_predicate_operand().into_owned(),
                        4,
                    )
                    .shared()
                    .clone()
                });
                Proposition::condition_is(
                    StoredConditionTerm::from_root(KernelTerm::address_offset_equal_raw(offsets))
                        .unwrap(),
                    true,
                )
            } else {
                relowered
            };
            let (Proposition::ConditionIs(written, true), Proposition::ConditionIs(lowered, true)) =
                (premise, &replay)
            else {
                panic!("expected equality: {replay:?}")
            };
            if matches!(producer, EqualityProducer::Offset) {
                let read = |field: &StoredConditionTerm| {
                    let sides = field.producer_view().written_offset_operands().unwrap();
                    let crate::kernel::OffsetView::Int32Scaled { index, .. } =
                        crate::kernel::OffsetTree::view(sides[i])
                    else {
                        panic!("expected scaled index")
                    };
                    index
                        .operand_view()
                        .written_cell()
                        .expect("selected index read")
                };
                assert_eq!(
                    read(lowered),
                    read(written),
                    "replay changed the selected read for {name}"
                );
            }
            match producer {
                EqualityProducer::Address => {
                    let operands = lowered.operand_view().written_address_operands().unwrap();
                    assert_local_declaration(operands[i], name, ty);
                }
                EqualityProducer::Pointer => {
                    let operands = lowered.operand_view().written_pointer_values().unwrap();
                    assert_local_declaration(operands[i].address(), name, ty);
                }
                EqualityProducer::Offset => {}
            }
            assert_eq!(
                lowered.root(),
                written.root(),
                "replay changed the admitted producer for {name}"
            );
            assert!(proof.check(&PureFactContext::new().assume_proposition(replay)));
        }
        assert!(!proof.check(&PureFactContext::new()));
    }
}

fn assert_local_declaration(address: &Address, name: &str, ty: ProgramType) {
    let AddressBase::AutomaticLocal { binding, .. } = &address.base else {
        panic!("expected automatic local: {address:?}");
    };
    assert_eq!(
        (binding.spelling(), binding.program_type()),
        (Some(name), Some(ty))
    );
}

#[test]
fn machine_comparison_used_as_a_boolean_word_raises_without_exporting_the_guard() {
    let _session = crate::kernel::VerificationSession::enter();
    let left = OldMachineTerm::var(Variable(992731));
    let right = OldMachineTerm::var(Variable(992732));
    let state = ExecutionState::new()
        .with_local(
            "first",
            ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
                left.clone(),
            )),
        )
        .with_local(
            "second",
            ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
                right.clone(),
            )),
        );
    let field = raw_machine_comparison(
        MachineIntegerType::UInt32,
        CompareRelation::GreaterEqual,
        &right,
        &left,
    );
    let _root = field.root().unwrap();

    let word = OldMachineTerm::bool_cast_stored(MachineIntegerType::UInt8, field.clone());
    let Some(SyntaxTerm::If {
        condition,
        then_branch,
        else_branch,
    }) = synthesize_bool_word(&word, ParameterBinding::default(), &state, &BTreeMap::new())
    else {
        panic!("expected a Boolean word spelled as a conditional")
    };

    assert_eq!(
        (*then_branch, *else_branch),
        (bool_literal(true), bool_literal(false))
    );
    let raised = relower_written_proposition(&condition, &state).unwrap();
    assert_eq!(
        raised.written_machine_comparison(),
        Some((
            MachineIntegerType::UInt32,
            CompareRelation::GreaterEqual,
            [&right, &left],
            true
        ))
    );
}

#[test]
fn a_written_narrow_boolean_cast_raises_its_selected_guard() {
    let _session = crate::kernel::VerificationSession::enter();
    let declaration = Variable(992733);
    let guard = StoredConditionTerm::variable(declaration);
    let format = MachineIntegerType::UInt8;
    let cast = OldMachineTerm::bool_cast_stored(format, guard.clone());
    let zero = OldMachineTerm::literal_word(format, 0);
    let field = StoredConditionTerm::written_machine_comparison(
        format,
        CompareRelation::Equal,
        [&cast, &zero].map(MachineOperandView::Old),
    );
    let crate::kernel::KernelTermNode::BoolCompare {
        arguments: [word, _],
        ..
    } = field.root().unwrap().node()
    else {
        panic!("a retained written comparison");
    };
    assert!(matches!(
        word.node(),
        crate::kernel::KernelTermNode::WrittenMachine(_)
    ));
    let names = BTreeMap::from([
        (declaration, SurfaceBinder::from("selected")),
        (Variable(992734), SurfaceBinder::from("other")),
    ]);
    let state = ExecutionState::new();
    assert!(
        synthesize_boolean_cell_read(
            field.operand_view(),
            ParameterBinding::default(),
            &state,
            &names,
        )
        .is_none()
    );
    assert!(!word.node().written_boolean_cast_has_native_output());
    let Some(SyntaxTerm::CUnary {
        operand,
        op: CUnaryOp::Cast(CastShape { target_type, .. }),
    }) = raise_kernel_term(word, ParameterBinding::default(), &state, &names)
    else {
        panic!("the written cast and its guard");
    };
    assert_eq!(target_type, ProgramType::UInt8);
    assert_eq!(*operand, SyntaxTerm::Binding("selected".into()));
    assert!(!guard.root().unwrap().has_cached_native_argument());
    assert!(!word.has_cached_machine_leaf());
    assert!(!word.node().written_boolean_cast_has_native_output());
}

/// A wide written word that nothing holds raises from its slot.
fn raise_wide_written_word(
    word: &OldMachineTerm,
    state: &ExecutionState,
    names: &BTreeMap<Variable, SurfaceBinder>,
) -> SyntaxTerm {
    let root = crate::kernel::KernelTerm::written_machine_operand_view(
        MachineIntegerType::Int32,
        MachineOperandView::Old(word),
    );
    assert!(matches!(
        root.node(),
        crate::kernel::KernelTermNode::WrittenMachine(_)
    ));
    raise_kernel_term(&root, ParameterBinding::default(), state, names)
        .expect("the written slot raises")
}

/// A wide written compound of a cast over a variable raises as the kernel
/// cast of that variable, without its native word.
#[test]
fn a_wide_written_cast_compound_raises_as_the_kernel_cast() {
    let _session = crate::kernel::VerificationSession::enter();
    let _synthesis = SurfaceSynthesisScope::enter();
    let variable = Variable(992_751);
    let word = OldMachineTerm::Cast {
        spelling: crate::kernel::MachineCastSpelling::Generic,
        from: MachineIntegerType::Int32,
        to: MachineIntegerType::Int64,
        value: Box::new(OldMachineTerm::var(variable)),
    };
    let names = BTreeMap::from([(variable, SurfaceBinder::from("count"))]);
    let state = ExecutionState::new();
    let root = crate::kernel::KernelTerm::written_machine_operand_view(
        MachineIntegerType::Int64,
        MachineOperandView::Old(&word),
    );
    let cast = root
        .node()
        .written_word_compound_term(MachineIntegerType::Int64)
        .expect("a cast compound");
    assert!(matches!(
        cast.node(),
        crate::kernel::KernelTermNode::MachineCast { .. }
    ));
    let raised = raise_kernel_term(&root, ParameterBinding::default(), &state, &names)
        .expect("the compound raises");
    assert_eq!(
        Some(raised),
        raise_kernel_term(&cast, ParameterBinding::default(), &state, &names)
    );
}

/// A wide written choice raises as the kernel conditional of its guard over
/// its two branches.
#[test]
fn a_wide_written_choice_compound_raises_as_the_kernel_conditional() {
    let _session = crate::kernel::VerificationSession::enter();
    let _synthesis = SurfaceSynthesisScope::enter();
    let [guard, left, right] = [992_752, 992_753, 992_754].map(Variable);
    let word = OldMachineTerm::If {
        condition: StoredConditionTerm::variable(guard),
        then_term: Box::new(OldMachineTerm::var(left)),
        else_term: Box::new(OldMachineTerm::var(right)),
    };
    let names = BTreeMap::from([
        (guard, SurfaceBinder::from("flag")),
        (left, SurfaceBinder::from("left")),
        (right, SurfaceBinder::from("right")),
    ]);
    let state = ExecutionState::new();
    let root = crate::kernel::KernelTerm::written_machine_operand_view(
        MachineIntegerType::Int64,
        MachineOperandView::Old(&word),
    );
    let choice = root
        .node()
        .written_word_compound_term(MachineIntegerType::Int64)
        .expect("a choice compound");
    assert!(matches!(
        choice.node(),
        crate::kernel::KernelTermNode::MachineIf { .. }
    ));
    assert_eq!(
        raise_kernel_term(&root, ParameterBinding::default(), &state, &names),
        raise_kernel_term(&choice, ParameterBinding::default(), &state, &names)
    );
}

#[test]
fn a_wide_written_boolean_cast_raises_as_the_cast_of_its_guard() {
    let _session = crate::kernel::VerificationSession::enter();
    let _synthesis = SurfaceSynthesisScope::enter();
    let declaration = Variable(992_741);
    let guard = StoredConditionTerm::variable(declaration);
    let word = OldMachineTerm::bool_cast_stored(MachineIntegerType::Int32, guard.clone());
    let names = BTreeMap::from([
        (declaration, SurfaceBinder::from("selected")),
        (Variable(992_742), SurfaceBinder::from("other")),
    ]);
    let state = ExecutionState::new();
    let raised = raise_wide_written_word(&word, &state, &names);
    let cast =
        crate::kernel::KernelTerm::bool_cast(MachineIntegerType::Int32, guard.kernel_operand())
            .unwrap();
    assert_eq!(
        Some(raised),
        raise_kernel_term(&cast, ParameterBinding::default(), &state, &names)
    );
}

#[test]
fn a_wide_written_mixed_call_raises_as_the_call() {
    use crate::kernel::{IntegerTerm, PureFunctionArgument};
    let _session = crate::kernel::VerificationSession::enter();
    let _synthesis = SurfaceSynthesisScope::enter();
    let variable = Variable(992_743);
    let word = OldMachineTerm::ClickFunctionApplication {
        name: "wide_mixed".into(),
        arguments: vec![
            PureFunctionArgument::Integer(IntegerTerm::constant_i64(17).into()),
            PureFunctionArgument::Value(crate::kernel::int32(OldMachineTerm::var(variable))),
        ],
        declared: crate::kernel::DeclaredResultType::int32(),
    };
    let names = BTreeMap::from([(variable, SurfaceBinder::from("x"))]);
    let raised = raise_wide_written_word(&word, &ExecutionState::new(), &names);
    let SyntaxTerm::Call { name, arguments } = &raised else {
        panic!("the retained call: {raised:?}");
    };
    assert_eq!(name, "wide_mixed");
    let [SyntaxTerm::IntegerLiteral(integer), argument] = arguments.as_slice() else {
        panic!("Integer and word arguments: {arguments:?}");
    };
    assert_eq!(integer, "17");
    assert!(
        matches!(argument, SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name)) if name == &"x".into()),
        "{argument:?}"
    );
}

#[test]
fn a_wide_written_read_raises_at_its_version_point() {
    let _session = crate::kernel::VerificationSession::enter();
    let _synthesis = SurfaceSynthesisScope::enter();
    let cell = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(0));
    let state = ExecutionState::new()
        .with_local(
            "value",
            ProgramValue::typed_pointer(cell.clone(), ProgramType::Int32Pointer),
        )
        .begin_function_entry_memory();
    let kind = crate::kernel::LoadKind::Int32;
    let point = state
        .program_point()
        .point_for_read(&cell, kind)
        .expect("the entry read");
    assert!(point.read_version_id().is_some());
    let word = crate::kernel::canonical_read_at(&point, &cell, kind).into_word();
    let raised = raise_wide_written_word(&word, &state, &BTreeMap::new());
    assert_eq!(
        Some(raised),
        synthesize_point_read(
            &point,
            &cell,
            ProgramType::Int32,
            ParameterBinding::default(),
            &state,
            &BTreeMap::new(),
        )
    );
}

#[test]
fn shared_pointer_comparisons_preserve_native_spelling() {
    use crate::kernel::Pointer;
    let _session = crate::kernel::VerificationSession::enter();
    let left = Pointer::new(
        Address::symbolic(Variable(999988)),
        ProgramType::Int32Pointer,
    );
    let right = Pointer::new(
        Address::symbolic(Variable(999989)),
        ProgramType::Int32Pointer,
    );
    let parameters = ["p", "q"].map(|name| {
        crate::languages::interface::ImportedParameter::new(
            InterfaceType::Int32Pointer,
            name.into(),
            None,
        )
    });
    let arguments = [left.clone(), right.clone()]
        .map(|value| ProgramExpression::value(ProgramValue::Pointer(value)));
    let binding = ParameterBinding::new(&parameters, &arguments);
    let state = ExecutionState::new();
    let names = BTreeMap::<Variable, SurfaceBinder>::new();
    for native in [
        StoredConditionTerm::written_pointer_equal(&left.clone(), &right.clone()),
        StoredConditionTerm::written_address_equal(
            &left.address().clone(),
            &right.address().clone(),
        ),
        StoredConditionTerm::written_address_equal(&left.address().clone(), &Address::null()),
        StoredConditionTerm::written_offset_equal(
            &AddressOffset::scaled_int32_node(OldMachineTerm::constant(1), 4),
            &AddressOffset::scaled_int32_node(OldMachineTerm::constant(2), 4),
        ),
    ] {
        let field = native.clone();
        let root = field.kernel_operand();
        for (held, expected_operator) in [
            (true, ComparisonOperator::Equal),
            (false, ComparisonOperator::NotEqual),
        ] {
            let stored = field.clone();
            let surface = synthesize_surface_proposition(
                &Proposition::ConditionIs(stored, held),
                binding,
                &state,
            );
            assert!(
                matches!(surface, Some(SyntaxProposition::Comparison {operator, ..}) if operator == expected_operator)
            );
            assert!(!root.has_cached_native_argument());
        }
        let expected =
            synthesize_surface_bool(native.operand_view(), binding, &state, &names).unwrap();
        assert_eq!(
            raise_kernel_term(&root, binding, &state, &names),
            Some(expected.clone())
        );
        assert_eq!(field, native);
        assert_eq!(
            raise_kernel_term(&root, binding, &state, &names),
            Some(expected)
        );
    }
}

#[test]
fn closed_machine_orders_round_trip_after_checked_rewrite() {
    use crate::kernel::proof::PureFactStore;
    for (spelling, suffix, value) in [
        (
            "uint32",
            "u32",
            ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
                OldMachineTerm::var(Variable(999701)),
            )),
        ),
        (
            "int64",
            "i64",
            ProgramValue::Int64(crate::kernel::RetainedInt64::from_test_word(
                OldMachineTerm::var(Variable(999701)),
            )),
        ),
        (
            "uint64",
            "u64",
            crate::kernel::test_terms::uint64_variable_value(999701),
        ),
    ] {
        for bound in [5, 100] {
            let _session = crate::kernel::VerificationSession::enter();
            let state = ExecutionState::new().with_local("x", value.clone());
            let values = ProgramValueBindings::from([("x".to_string(), value.clone())]);
            let empty = BTreeMap::new();
            let lower = |surface: &SyntaxProposition| {
                crate::surface::proof::fixed_state_proofs::lower_fixed_state_proposition_retaining_requirements(
                    surface, &PureFactContext::new(), ContractEnvironment::new(&values, &empty),
                    FixedStateFrame::new(&state, &state, None, &RecordedStates::new()),
                    SpecDefinitions::new(&PredicateEnvironment::new(&[]), &ClickFunctionEnvironment::new(&[])),
                    FixedStateLoweringOptions::default(),
                ).unwrap().0
            };
            let file = parser::parse(&format!("theorem probe(x: {spelling}) {{ requires x == 9{suffix}; ensures x <= {bound}{suffix}; }}")).unwrap();
            let theorem = &file.theorem_definitions()[0];
            let Requirement::Proposition(equality) = &theorem.requires()[0] else {
                panic!("requirement")
            };
            let Ensure::Proposition(goal) = theorem.ensures()[0].ensure() else {
                panic!("ensure")
            };
            let equality = lower(equality);
            let produced = PureFactStore::from_ordered(std::slice::from_ref(&equality))
                .check_equality_rewrite(&lower(goal), &equality)
                .unwrap()
                .proposition()
                .clone();
            let Proposition::ConditionIs(condition, true) = &produced else {
                panic!("retained native comparison: {produced:?}")
            };
            assert!(condition.producer_view().comparison().is_some());
            assert_eq!(
                PureFactContext::new().decide_boolean_operand(condition.producer_view()),
                Some(9 <= bound)
            );
            let raised =
                synthesize_surface_proposition(&produced, ParameterBinding::default(), &state)
                    .unwrap();
            let text = crate::surface::printing::source_click_proposition(&raised);
            let file = parser::parse(&format!(
                "theorem probe(x: {spelling}) {{ requires {text}; ensures true; }}"
            ))
            .unwrap();
            let Requirement::Proposition(written) = &file.theorem_definitions()[0].requires()[0]
            else {
                panic!("requirement")
            };
            assert_eq!(
                lower(written),
                produced,
                "{spelling}, bound {bound}: {text}"
            );
        }
    }
}

/// A checked rewrite folds a comparison that its operands' type range decides
/// exactly as lowering folds the Surface text it raises to. The `split_at`
/// precondition `mid <= bytes.len()` rewritten by `mid == 0u64` leaves
/// `0u64 <= bytes.len()`, which lowers to `true`
/// (`design/charon-trial/split-slices/empty.click`); the rewrite states
/// `true`. A comparison lowering keeps, `0u32 <= y`, stays a comparison.
#[test]
fn range_decided_machine_orders_fold_after_checked_rewrite() {
    use crate::kernel::proof::PureFactStore;
    let x = Variable(999711);
    let y = Variable(999712);
    const U64_MAX: &str = "18446744073709551615";
    const U32_MAX: &str = "4294967295";
    for (unsigned64, source, goal, folded) in [
        (true, "0", "x <= y", Some(true)),
        (true, "0", "y >= x", Some(true)),
        (true, "0", "x > y", Some(false)),
        (true, "0", "y < x", Some(false)),
        (true, U64_MAX, "y <= x", Some(true)),
        (true, U64_MAX, "x < y", Some(false)),
        (false, U32_MAX, "y <= x", Some(true)),
        (false, U32_MAX, "y > x", Some(false)),
        (false, "0", "x <= y", None),
        (true, "0", "x == y", None),
    ] {
        let _session = crate::kernel::VerificationSession::enter();
        let (spelling, suffix, format) = if unsigned64 {
            ("uint64", "u64", MachineIntegerType::UInt64)
        } else {
            ("uint32", "u32", MachineIntegerType::UInt32)
        };
        let [x_value, y_value] = [x, y].map(|variable| format.symbolic_value(variable));
        let state = ExecutionState::new()
            .with_local("x", x_value.clone())
            .with_local("y", y_value.clone());
        let values =
            ProgramValueBindings::from([("x".to_string(), x_value), ("y".to_string(), y_value)]);
        let empty = BTreeMap::new();
        let lower = |surface: &SyntaxProposition| {
            crate::surface::proof::fixed_state_proofs::lower_fixed_state_proposition_retaining_requirements(
                surface, &PureFactContext::new(), ContractEnvironment::new(&values, &empty),
                FixedStateFrame::new(&state, &state, None, &RecordedStates::new()),
                SpecDefinitions::new(&PredicateEnvironment::new(&[]), &ClickFunctionEnvironment::new(&[])),
                FixedStateLoweringOptions::default(),
            ).unwrap().0
        };
        let parameters = format!("x: {spelling}, y: {spelling}");
        let file = parser::parse(&format!(
            "theorem probe({parameters}) {{ requires x == {source}{suffix}; ensures {goal}; }}"
        ))
        .unwrap();
        let theorem = &file.theorem_definitions()[0];
        let Requirement::Proposition(equality) = &theorem.requires()[0] else {
            panic!("requirement")
        };
        let Ensure::Proposition(goal_syntax) = theorem.ensures()[0].ensure() else {
            panic!("ensure")
        };
        let equality = lower(equality);
        let produced = PureFactStore::from_ordered(std::slice::from_ref(&equality))
            .check_equality_rewrite(&lower(goal_syntax), &equality)
            .unwrap()
            .proposition()
            .clone();
        let case = format!("{spelling} {goal} with x == {source}");
        match folded {
            Some(value) => assert_eq!(
                produced,
                Proposition::condition_is(
                    crate::kernel::StoredConditionTerm::constant(value),
                    true
                ),
                "{case}"
            ),
            None => assert!(
                matches!(produced.machine_comparison_kind(), Some((_, _, true))),
                "{case}: {produced:?}"
            ),
        }
        let raised =
            synthesize_surface_proposition(&produced, ParameterBinding::default(), &state).unwrap();
        let text = crate::surface::printing::source_click_proposition(&raised);
        let file = parser::parse(&format!(
            "theorem probe({parameters}) {{ requires {text}; ensures true; }}"
        ))
        .unwrap();
        let Requirement::Proposition(written) = &file.theorem_definitions()[0].requires()[0] else {
            panic!("requirement")
        };
        assert_eq!(lower(written), produced, "{case}: {text}");
    }
}

#[test]
fn closed_machine_order_keeps_a_defined_right_disjunct() {
    let file = parser::parse(
        "theorem probe() { requires 64u64 >= 64u64 or (1u64 << 1u64) == 2u64; ensures true; }",
    )
    .unwrap();
    let Requirement::Proposition(written) = &file.theorem_definitions()[0].requires()[0] else {
        panic!("requirement")
    };
    let lowered = relower_written_proposition(written, &ExecutionState::new()).unwrap();
    assert!(matches!(lowered, Proposition::Or(..)));
}

#[test]
fn closed_machine_order_short_circuits_undefined_right_operand() {
    let file = parser::parse(
        "theorem probe() { requires 64u64 >= 64u64 or (1u64 << 64u64) == 2u64; ensures true; }",
    )
    .unwrap();
    let Requirement::Proposition(written) = &file.theorem_definitions()[0].requires()[0] else {
        panic!("requirement")
    };
    let lowered = relower_written_proposition(written, &ExecutionState::new()).unwrap();
    assert!(matches!(
        lowered.machine_comparison_kind(),
        Some((
            MachineIntegerType::UInt64,
            CompareRelation::GreaterEqual,
            true
        ))
    ));
}

#[test]
fn closed_machine_order_lowering_preserves_relations_and_truth_checking() {
    use crate::kernel::MachineIntegerType as T;
    let state = ExecutionState::new();
    for (format, spelling) in [
        (T::Int32, "int32"),
        (T::UInt32, "uint32"),
        (T::Int64, "int64"),
        (T::UInt64, "uint64"),
    ] {
        for (operator, relation, truth) in [
            ("<", CompareRelation::LessThan, false),
            ("<=", CompareRelation::LessEqual, false),
            (">", CompareRelation::GreaterThan, true),
            (">=", CompareRelation::GreaterEqual, true),
        ] {
            let file = parser::parse(&format!("theorem probe() {{ requires (9 as {spelling}) {operator} (5 as {spelling}); ensures true; }}")).unwrap();
            let Requirement::Proposition(written) = &file.theorem_definitions()[0].requires()[0]
            else {
                panic!("requirement")
            };
            let lowered = relower_written_proposition(written, &state).unwrap();
            let Proposition::ConditionIs(condition, true) = &lowered else {
                panic!("expected a condition: {lowered:?}")
            };
            let Some((actual, actual_relation, _)) = condition.producer_view().comparison() else {
                panic!("{spelling} {operator}: {lowered:?}")
            };
            assert_eq!((actual, actual_relation), (format, relation));
            assert_eq!(
                PureFactContext::new().decide_boolean_operand(condition.producer_view()),
                Some(truth)
            );
            assert_eq!(
                crate::kernel::proof::checked_branch_fact_is_available(
                    &crate::kernel::proof::PureFactStore::from_ordered(&[]),
                    &lowered,
                ),
                truth,
            );
        }
    }
}

/// Parsed arithmetic, checked rewriting, and the ordinary speller retain one
/// exact form after a substitution exposes literal operands.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.8s in the parallel gate"]
fn machine_arithmetic_round_trips_after_checked_rewrite() {
    use crate::kernel::MachineIntegerType as T;
    use crate::kernel::proof::PureFactStore;
    let mut failures = Vec::new();
    for (format, spelling, suffix) in [
        (T::Int32, "int32", ""),
        (T::UInt32, "uint32", "u32"),
        (T::Int64, "int64", "i64"),
        (T::UInt64, "uint64", "u64"),
    ] {
        for bound in [5, 100] {
            for operator in [
                None,
                Some("+"),
                Some("-"),
                Some("*"),
                Some("/"),
                Some("%"),
                Some("<<"),
                Some(">>"),
            ] {
                let _session = crate::kernel::VerificationSession::enter();
                let value = OldMachineTerm::var(Variable(999701));
                let value = match format {
                    T::Int32 => crate::kernel::int32(value),
                    T::UInt32 => crate::kernel::uint32(value),
                    T::Int64 => {
                        ProgramValue::Int64(crate::kernel::RetainedInt64::from_test_word(value))
                    }
                    T::UInt64 => {
                        ProgramValue::UInt64(crate::kernel::RetainedUInt64::from_test_word(value))
                    }
                    _ => unreachable!(),
                };
                let state = ExecutionState::new().with_local("x", value.clone());
                let values = ProgramValueBindings::from([("x".to_string(), value)]);
                let empty = BTreeMap::new();
                let lower = |surface: &SyntaxProposition| {
                    crate::surface::proof::fixed_state_proofs::lower_fixed_state_proposition_retaining_requirements(
                        surface, &PureFactContext::new(), ContractEnvironment::new(&values, &empty),
                        FixedStateFrame::new(&state, &state, None, &RecordedStates::new()),
                        SpecDefinitions::new(&PredicateEnvironment::new(&[]), &ClickFunctionEnvironment::new(&[])),
                        FixedStateLoweringOptions::default(),
                    ).unwrap().0
                };
                let expression = operator.map_or_else(
                    || "x".to_string(),
                    |op| format!("(x {op} 3{suffix}) as {spelling}"),
                );
                let file = parser::parse(&format!("theorem probe(x: {spelling}) {{ requires x == 9{suffix}; ensures {expression} <= {bound}{suffix}; }}")).unwrap();
                let theorem = &file.theorem_definitions()[0];
                let Requirement::Proposition(equality) = &theorem.requires()[0] else {
                    panic!("requirement")
                };
                let Ensure::Proposition(goal) = theorem.ensures()[0].ensure() else {
                    panic!("ensure")
                };
                let equality = lower(equality);
                let original = lower(goal);
                let facts = PureFactStore::from_ordered(std::slice::from_ref(&equality));
                let produced = facts
                    .check_equality_rewrite(&original, &equality)
                    .unwrap()
                    .proposition()
                    .clone();
                let value = match operator {
                    None => 9,
                    Some("+") => 12,
                    Some("-") => 6,
                    Some("*") => 27,
                    Some("/") => 3,
                    Some("%") => 0,
                    Some("<<") => 72,
                    Some(">>") => 1,
                    _ => unreachable!(),
                };
                let Proposition::ConditionIs(condition, truth) = &produced else {
                    panic!("expected an arithmetic comparison: {produced:?}")
                };
                let view = condition.producer_view();
                let actual = if view.is_integer_comparison() {
                    crate::kernel::proof::integer_arithmetic::literal_integer_comparison_value(view)
                } else {
                    PureFactContext::new().decide_boolean_operand(view)
                };
                assert_eq!(
                    actual.map(|value| value == *truth),
                    Some(value <= bound),
                    "{format:?} {operator:?} bound={bound}: {produced:?}"
                );
                let Some(raised) =
                    synthesize_surface_proposition(&produced, ParameterBinding::default(), &state)
                else {
                    println!("UNSPELLABLE {format:?} {operator:?} bound={bound}: {produced:?}");
                    failures.push(format!(
                        "{format:?} {operator:?} bound={bound} (unspellable)"
                    ));
                    continue;
                };
                let text = crate::surface::printing::source_click_proposition(&raised);
                let file = parser::parse(&format!(
                    "theorem probe(x: {spelling}) {{ requires {text}; ensures true; }}"
                ))
                .unwrap();
                let Requirement::Proposition(written) =
                    &file.theorem_definitions()[0].requires()[0]
                else {
                    panic!("requirement")
                };
                let restored = lower(written);
                if restored != produced {
                    println!(
                        "BROKEN {format:?} {operator:?} bound={bound}: {text}\n  produced: {produced:?}\n  restored: {restored:?}"
                    );
                    failures.push(format!("{format:?} {operator:?} bound={bound}"));
                }
            }
        }
    }
    assert!(
        failures.is_empty(),
        "round-trip failures: {}",
        failures.join(", ")
    );
}

fn assert_narrow_comparison_round_trip(
    proposition: &Proposition,
    format: MachineIntegerType,
    state: &ExecutionState,
    lower: impl Fn(&SyntaxProposition) -> Proposition,
) {
    let Some((actual, _, _)) = proposition.machine_comparison_kind() else {
        panic!("expected a retained {format:?} comparison: {proposition:?}")
    };
    assert_eq!(actual, format);
    let raised = synthesize_surface_proposition(proposition, ParameterBinding::default(), state)
        .expect("a narrow comparison has an exact typed spelling");
    let text = crate::surface::printing::source_click_proposition(&raised);
    let parsed = parser::parse(&format!(
        "theorem probe() {{ requires {text}; ensures true; }}"
    ))
    .unwrap();
    let Requirement::Proposition(written) = &parsed.theorem_definitions()[0].requires()[0] else {
        panic!()
    };
    assert_eq!(lower(written), *proposition, "{format:?}: {text}");
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.2s in the parallel gate"]
fn narrow_comparisons_round_trip_after_checked_rewrite() {
    use crate::kernel::MachineIntegerType as T;
    use crate::kernel::proof::PureFactStore;
    for (source, source_spelling) in [
        (T::Int32, "int32"),
        (T::UInt32, "uint32"),
        (T::Int64, "int64"),
        (T::UInt64, "uint64"),
    ] {
        for (target, spelling) in [
            (T::Int8, "int8"),
            (T::UInt8, "uint8"),
            (T::Int16, "int16"),
            (T::UInt16, "uint16"),
        ] {
            for operator in ["<", "<=", ">", ">="] {
                for bound in [5, 100] {
                    let _session = crate::kernel::VerificationSession::enter();
                    let x = source.symbolic_value(Variable(999702));
                    let state = ExecutionState::new().with_local("x", x.clone());
                    let values = ProgramValueBindings::from([("x".to_string(), x)]);
                    let empty = BTreeMap::new();
                    let lower = |surface: &SyntaxProposition| {
                        crate::surface::proof::fixed_state_proofs::lower_fixed_state_proposition_retaining_requirements(
                            surface, &PureFactContext::new(), ContractEnvironment::new(&values, &empty),
                            FixedStateFrame::new(&state, &state, None, &RecordedStates::new()),
                            SpecDefinitions::new(&PredicateEnvironment::new(&[]), &ClickFunctionEnvironment::new(&[])),
                            FixedStateLoweringOptions::default(),
                        ).unwrap().0
                    };
                    let input = parser::parse(&format!("theorem probe() {{ requires x == (9 as {}); ensures to_integer(x as {spelling}) {operator} {bound}; }}", source_spelling)).unwrap();
                    let theorem = &input.theorem_definitions()[0];
                    let Requirement::Proposition(equality) = &theorem.requires()[0] else {
                        panic!()
                    };
                    let Ensure::Proposition(goal) = theorem.ensures()[0].ensure() else {
                        panic!()
                    };
                    let equality = lower(equality);
                    let produced = PureFactStore::from_ordered(std::slice::from_ref(&equality))
                        .check_equality_rewrite(&lower(goal), &equality)
                        .unwrap()
                        .proposition()
                        .clone();
                    assert_narrow_comparison_round_trip(&produced, target, &state, lower);
                }
            }
        }
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.6s in the parallel gate"]
fn narrow_comparison_literals_preserve_format_polarity_and_builtin_truth() {
    use crate::kernel::MachineIntegerType as T;
    for (format, spelling) in [
        (T::Int8, "int8"),
        (T::UInt8, "uint8"),
        (T::Int16, "int16"),
        (T::UInt16, "uint16"),
    ] {
        let (min, max) = format.format().bounds();
        for (left, right, less) in [(min.clone(), max.clone(), true), (max, min, false)] {
            for (operator, holds) in [("<", less), ("<=", less), (">", !less), (">=", !less)] {
                let _session = crate::kernel::VerificationSession::enter();
                let state = ExecutionState::new();
                let input = parser::parse(&format!("theorem probe() {{ requires ({left} as {spelling}) {operator} ({right} as {spelling}); ensures true; }}")).unwrap();
                let Requirement::Proposition(written) =
                    &input.theorem_definitions()[0].requires()[0]
                else {
                    panic!()
                };
                let Proposition::ConditionIs(condition, true) =
                    relower_written_proposition(written, &state).unwrap()
                else {
                    panic!()
                };
                for truth in [true, false] {
                    let proposition = Proposition::condition_is(condition.clone(), truth);
                    assert_narrow_comparison_round_trip(&proposition, format, &state, |p| {
                        relower_written_proposition(p, &state).unwrap()
                    });
                    assert_eq!(
                        crate::kernel::reasoning::path_facts::solve_builtin_prop(&proposition),
                        holds == truth
                    );
                }
            }
        }
    }
}

#[test]
fn retained_narrow_literal_comparisons_raise_without_filing_native_operands() {
    use crate::kernel::{
        KernelTerm, KernelTermImport, MachineIntegerType as T, StoredConditionTerm,
    };

    let _session = crate::kernel::VerificationSession::enter();
    let state = ExecutionState::new();
    for format in [T::Int8, T::UInt8, T::Int16, T::UInt16] {
        let mut import = KernelTermImport::for_exact_field_inputs();
        let operands = [format.format().mask(), 0]
            .map(|bits| import.machine(format, &OldMachineTerm::literal_word(format, bits)));
        let root = KernelTerm::boolean_comparison_raw(
            format,
            CompareRelation::LessEqual,
            operands.clone(),
        );
        let cases = [false, true].map(|truth| {
            let proposition = Proposition::condition_is(
                StoredConditionTerm::from_root(root.clone()).unwrap(),
                truth,
            );
            let raised =
                synthesize_surface_proposition(&proposition, ParameterBinding::default(), &state)
                    .expect("a typed narrow literal comparison");
            assert!(!root.has_cached_machine_leaf());
            assert!(
                operands
                    .iter()
                    .all(|operand| !operand.has_cached_machine_leaf())
            );
            (proposition, raised)
        });
        for (proposition, raised) in cases {
            let text = crate::surface::printing::source_click_proposition(&raised);
            let file = parser::parse(&format!(
                "theorem probe() {{ requires {text}; ensures true; }}"
            ))
            .unwrap();
            let Requirement::Proposition(written) = &file.theorem_definitions()[0].requires()[0]
            else {
                panic!("a narrow comparison requirement");
            };
            assert_eq!(
                relower_written_proposition(written, &state).unwrap(),
                proposition,
                "{text}"
            );
        }
    }
}

#[test]
fn narrow_symbolic_comparisons_keep_their_existing_normal_forms() {
    use crate::kernel::MachineIntegerType as T;
    for format in [T::Int8, T::UInt8, T::Int16, T::UInt16] {
        let _session = crate::kernel::VerificationSession::enter();
        let state = ExecutionState::new()
            .with_local(
                "a",
                format
                    .value_from_term(OldMachineTerm::var(Variable(999703)))
                    .expect("test value admits its written operand"),
            )
            .with_local(
                "b",
                format
                    .value_from_term(OldMachineTerm::var(Variable(999704)))
                    .expect("test value admits its written operand"),
            );
        for operator in ["<", "<=", ">", ">=", "=="] {
            // Symbolic Integer observations keep their existing canonical
            // direction. Test facts the source actually produces, separately
            // from the newly retained closed comparisons above.
            let parsed = parser::parse(&format!("theorem probe() {{ requires to_integer(a) {operator} to_integer(b); ensures true; }}")).unwrap();
            let Requirement::Proposition(written) = &parsed.theorem_definitions()[0].requires()[0]
            else {
                panic!()
            };
            let Proposition::ConditionIs(condition, true) =
                relower_written_proposition(written, &state).unwrap()
            else {
                panic!()
            };
            for truth in [true, false] {
                let proposition = Proposition::condition_is(condition.clone(), truth);
                assert_narrow_comparison_round_trip(&proposition, format, &state, |p| {
                    relower_written_proposition(p, &state).unwrap()
                });
            }
        }
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: retained pthread value parse/lower round trip"]
fn pthread_handle_words_use_c_names_and_retained_states() {
    use crate::kernel::{KernelTermImport, ThreadHandleId};
    let _session = crate::kernel::VerificationSession::enter();
    let native = crate::kernel::KernelTerm::thread_handle(ThreadHandleId(1008820))
        .retained_machine_leaf()
        .unwrap();
    let root = KernelTermImport::default().machine(MachineIntegerType::UInt64, &native);
    let saved = ExecutionState::new().with_local(
        "h",
        ProgramValue::UInt64(crate::kernel::RetainedUInt64::from_test_word(native)),
    );
    let now = saved
        .clone()
        .with_local("h", ProgramValue::uint64_literal(0));
    let current =
        raise_kernel_term(&root, ParameterBinding::default(), &saved, &BTreeMap::new()).unwrap();
    assert_eq!(diagnostics::describe_contract_expression(&current), "h");
    let selector = ProgramPointSelector::test_entry("created".into());
    let mut points = RecordedStates::new();
    points.insert(selector.clone(), saved);
    let _points = SynthesisRecordedPointsScope::enter(&points);
    let retained =
        raise_kernel_term(&root, ParameterBinding::default(), &now, &BTreeMap::new()).unwrap();
    assert!(matches!(&retained, SyntaxTerm::At { selector: actual, .. } if *actual == selector));
    let text = diagnostics::describe_contract_expression(&retained);
    assert_eq!(text, "at(created.entry, h)");
    let parsed = parser::parse(&format!(
        "theorem probe() {{ requires {text} == 0; ensures true; }}"
    ))
    .unwrap();
    let Requirement::Proposition(claim) = &parsed.theorem_definitions()[0].requires()[0] else {
        panic!("comparison")
    };
    let lowered = relower_written_proposition_with_states(claim, &now, &now, &points).unwrap();
    let Proposition::ConditionIs(condition, true) = lowered else {
        panic!("comparison")
    };
    let view = crate::kernel::machine_integer::comparison::structural_boolean_comparison_view(
        condition.producer_view(),
    )
    .unwrap();
    assert_eq!(view.format, MachineIntegerType::Int64);
    assert_eq!(
        crate::kernel::KernelTerm::retained_machine_operand(
            view.format,
            view.operands[0].operand_view()
        ),
        root.with_machine_observation_type(view.format)
    );
}

fn check_int64_literal_comparison_round_trips(values: &[i64]) {
    use crate::kernel::proof::PureFactStore;
    for value in values {
        for operator in ["<", "<=", ">", ">="] {
            for reverse in [false, true] {
                let _session = crate::kernel::VerificationSession::enter();
                let state = ExecutionState::new().with_local(
                    "x",
                    ProgramValue::Int64(crate::kernel::RetainedInt64::from_test_word(
                        OldMachineTerm::var(Variable(999707)),
                    )),
                );
                let parse = |text: &str| {
                    let file = parser::parse(&format!(
                        "theorem probe() {{ requires {text}; ensures true; }}"
                    ))
                    .unwrap();
                    let Requirement::Proposition(p) = &file.theorem_definitions()[0].requires()[0]
                    else {
                        panic!("expected a proposition")
                    };
                    p.clone()
                };
                let equality = relower_written_proposition(
                    &parse(&format!("x == ({value}i64 as int64)")),
                    &state,
                )
                .unwrap();
                let expression = if reverse {
                    format!("100i64 {operator} x")
                } else {
                    format!("x {operator} 100i64")
                };
                let original = relower_written_proposition(&parse(&expression), &state).unwrap();
                let rewritten = PureFactStore::from_ordered(std::slice::from_ref(&equality))
                    .check_equality_rewrite(&original, &equality)
                    .unwrap()
                    .proposition()
                    .clone();
                let Proposition::ConditionIs(condition, true) = rewritten else {
                    panic!("expected a comparison")
                };
                for truth in [true, false] {
                    let produced = Proposition::condition_is(condition.clone(), truth);
                    let raised = synthesize_surface_proposition(
                        &produced,
                        ParameterBinding::default(),
                        &state,
                    )
                    .unwrap();
                    let text = crate::surface::printing::source_click_proposition(&raised);
                    let restored = relower_written_proposition(&parse(&text), &state).unwrap();
                    assert_eq!(
                        restored, produced,
                        "value={value} reverse={reverse} {operator}, truth={truth}: {text}"
                    );
                }
            }
        }
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.5s in the parallel gate"]
fn negative_int64_comparisons_round_trip_after_rewrite() {
    check_int64_literal_comparison_round_trips(&[-10, -1]);
}

#[test]
fn int64_boundary_comparisons_round_trip_after_rewrite() {
    check_int64_literal_comparison_round_trips(&[i64::MIN, i64::MAX]);
}

#[test]
fn nonnegative_int64_comparisons_round_trip_after_rewrite() {
    check_int64_literal_comparison_round_trips(&[0, 9]);
}

#[test]
fn negative_int64_comparisons_round_trip_under_point_selectors() {
    let _session = crate::kernel::VerificationSession::enter();
    let state = ExecutionState::new();
    let word = |n| {
        SyntaxTerm::ProgramExpression(ProgramExpression::value(ProgramValue::Int64(
            crate::kernel::RetainedInt64::from_test_word(OldMachineTerm::int64_constant(n)),
        )))
    };
    for left in [
        word(-9),
        SyntaxTerm::Old(Box::new(word(-9))),
        SyntaxTerm::At {
            selector: ProgramPointSelector::from(ProgramPointRef {
                region: CodeRegionRef::Function,
                kind: ProgramPointKind::Entry,
            }),
            expression: Box::new(word(-9)),
        },
    ] {
        let original = SyntaxProposition::Comparison {
            left,
            operator: ComparisonOperator::LessEqual,
            right: word(100),
        };
        let expected = relower_written_proposition(&original, &state).unwrap();
        let text = crate::surface::printing::source_click_proposition(&original);
        let parsed = parser::parse(&format!(
            "theorem probe() {{ requires {text}; ensures true; }}"
        ))
        .unwrap();
        let Requirement::Proposition(written) = &parsed.theorem_definitions()[0].requires()[0]
        else {
            panic!("expected a proposition")
        };
        assert_eq!(
            relower_written_proposition(written, &state).unwrap(),
            expected,
            "{text}"
        );
    }
}

fn check_comparison_guard_conditional_round_trips(
    format: crate::kernel::MachineIntegerType,
    spelling: &str,
    guards: &[(&str, u64)],
    operators: &[&str],
    replacement: u64,
) {
    for operator in operators {
        for &(guard, bound) in guards {
            let guard = format!("{guard} {operator} ({bound} as {spelling})");
            for reverse in [false, true] {
                check_conditional_round_trip(format, spelling, &guard, reverse, replacement);
            }
        }
    }
}

fn check_conditional_round_trip(
    format: crate::kernel::MachineIntegerType,
    spelling: &str,
    guard: &str,
    reverse: bool,
    replacement: u64,
) {
    let equality = format!("x == ({replacement} as {spelling})");
    check_conditional_round_trip_using_equality(format, spelling, guard, reverse, &equality);
}

fn check_conditional_round_trip_using_equality(
    format: crate::kernel::MachineIntegerType,
    spelling: &str,
    guard: &str,
    reverse: bool,
    equality: &str,
) {
    check_conditional_round_trip_with_arm(format, spelling, guard, reverse, equality, "x");
}

fn check_conditional_round_trip_with_arm(
    format: crate::kernel::MachineIntegerType,
    spelling: &str,
    guard: &str,
    reverse: bool,
    equality: &str,
    then_value: &str,
) {
    let fixture = ConditionalRoundTrip::new(format, spelling);
    let equality = fixture.lower(equality);
    let original = fixture.goal(guard, reverse, then_value);
    fixture.check(&original, &equality, guard, reverse);
}

struct ConditionalRoundTrip<'a> {
    spelling: &'a str,
    state: ExecutionState,
    _session: crate::kernel::VerificationSession,
}

impl<'a> ConditionalRoundTrip<'a> {
    fn new(format: MachineIntegerType, spelling: &'a str) -> Self {
        let session = crate::kernel::VerificationSession::enter();
        let state = ExecutionState::new()
            .with_local(
                "x",
                format
                    .value_from_term(OldMachineTerm::var(Variable(999708)))
                    .expect("test value admits its written operand"),
            )
            .with_local(
                "y",
                format
                    .value_from_term(OldMachineTerm::var(Variable(999709)))
                    .expect("test value admits its written operand"),
            )
            .with_local(
                "z",
                format
                    .value_from_term(OldMachineTerm::var(Variable(999710)))
                    .expect("test value admits its written operand"),
            )
            .with_local(
                "flag",
                ProgramValue::of_stored_bool(crate::kernel::StoredConditionTerm::variable(
                    Variable(999711),
                )),
            );
        Self {
            spelling,
            state,
            _session: session,
        }
    }

    fn lower(&self, text: &str) -> Proposition {
        let file = parser::parse(&format!(
            "theorem probe() {{ requires {text}; ensures true; }}"
        ))
        .unwrap();
        let Requirement::Proposition(written) = &file.theorem_definitions()[0].requires()[0] else {
            panic!("expected a proposition");
        };
        relower_written_proposition(written, &self.state).unwrap()
    }

    fn goal(&self, guard: &str, reverse: bool, then_value: &str) -> Proposition {
        let spelling = self.spelling;
        let value = format!("to_integer(if {guard} {{ {then_value} }} else {{ 3 as {spelling} }})");
        let goal = if reverse {
            format!("100 <= {value}")
        } else {
            format!("{value} <= 100")
        };
        self.lower(&goal)
    }

    fn check(&self, original: &Proposition, equality: &Proposition, guard: &str, reverse: bool) {
        use crate::kernel::proof::PureFactStore;
        let spelling = self.spelling;
        let rewritten = PureFactStore::from_ordered(std::slice::from_ref(equality))
            .check_equality_rewrite(original, equality)
            .unwrap()
            .proposition()
            .clone();
        let Proposition::ConditionIs(condition, true) = rewritten else {
            panic!("expected a comparison");
        };
        for truth in [true, false] {
            let produced = Proposition::condition_is(condition.clone(), truth);
            let raised =
                synthesize_surface_proposition(&produced, ParameterBinding::default(), &self.state)
                    .unwrap();
            assert_eq!(
                relower_written_proposition(&raised, &self.state).unwrap(),
                produced,
                "Surface AST: {spelling}, guard={guard}, reverse={reverse}, truth={truth}, equality={equality:?}"
            );
            let text = crate::surface::printing::source_click_proposition(&raised);
            assert_eq!(
                self.lower(&text),
                produced,
                "{spelling}, guard={guard}, reverse={reverse}, truth={truth}, equality={equality:?}: {text}"
            );
        }
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.5s in the parallel gate"]
fn closed_uint32_order_guard_conditionals_round_trip_after_rewrite() {
    check_comparison_guard_conditional_round_trips(
        crate::kernel::MachineIntegerType::UInt32,
        "uint32",
        &[("x", 8), ("x", 10)],
        &["<", "<=", ">", ">="],
        9,
    );
}
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.5s in the parallel gate"]
fn closed_int64_order_guard_conditionals_round_trip_after_rewrite() {
    check_comparison_guard_conditional_round_trips(
        crate::kernel::MachineIntegerType::Int64,
        "int64",
        &[("x", 8), ("x", 10)],
        &["<", "<=", ">", ">="],
        9,
    );
}
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.5s in the parallel gate"]
fn closed_uint64_order_guard_conditionals_round_trip_after_rewrite() {
    check_comparison_guard_conditional_round_trips(
        crate::kernel::MachineIntegerType::UInt64,
        "uint64",
        &[("x", 8), ("x", 10)],
        &["<", "<=", ">", ">="],
        9,
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.8s in the parallel gate"]
fn symbolic_order_guard_conditionals_round_trip_after_rewrite() {
    use crate::kernel::MachineIntegerType as T;
    for (format, spelling) in [
        (T::Int32, "int32"),
        (T::UInt32, "uint32"),
        (T::Int64, "int64"),
        (T::UInt64, "uint64"),
    ] {
        check_comparison_guard_conditional_round_trips(
            format,
            spelling,
            &[("y", 8)],
            &["<", "<=", ">", ">="],
            9,
        );
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.7s in the parallel gate"]
fn closed_wide_equality_guard_conditionals_round_trip_after_rewrite() {
    use crate::kernel::MachineIntegerType as T;
    for (format, spelling) in [(T::Int64, "int64"), (T::UInt64, "uint64")] {
        check_comparison_guard_conditional_round_trips(
            format,
            spelling,
            &[("x", 8), ("x", 9)],
            &["==", "!="],
            9,
        );
    }
}

#[test]
fn closed_unsigned_equality_guards_keep_high_bit_literals() {
    check_comparison_guard_conditional_round_trips(
        crate::kernel::MachineIntegerType::UInt64,
        "uint64",
        &[("x", u64::MAX)],
        &["==", "!="],
        u64::MAX,
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.2s in the parallel gate"]
fn symbolic_equality_guard_conditionals_round_trip_after_rewrite() {
    use crate::kernel::MachineIntegerType as T;
    for (format, spelling) in [
        (T::Int32, "int32"),
        (T::UInt32, "uint32"),
        (T::Int64, "int64"),
        (T::UInt64, "uint64"),
    ] {
        for op in ["==", "!="] {
            for guard in [
                format!("y {op} (8 as {spelling})"),
                format!("(8 as {spelling}) {op} y"),
                format!("y {op} z"),
            ] {
                for reverse in [false, true] {
                    check_conditional_round_trip(format, spelling, &guard, reverse, 9);
                }
            }
        }
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.5s in the parallel gate"]
fn symbolic_unsigned_equality_guards_keep_high_bit_literals() {
    for op in ["==", "!="] {
        for guard in [
            format!("y {op} {}u64", u64::MAX),
            format!("{}u64 {op} y", u64::MAX),
        ] {
            for reverse in [false, true] {
                check_conditional_round_trip(
                    crate::kernel::MachineIntegerType::UInt64,
                    "uint64",
                    &guard,
                    reverse,
                    9,
                );
            }
        }
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.4s in the parallel gate"]
fn boolean_equality_guards_round_trip_after_rewrite() {
    use MachineIntegerType as T;
    for (format, spelling) in [
        (T::Int32, "int32"),
        (T::UInt32, "uint32"),
        (T::Int64, "int64"),
        (T::UInt64, "uint64"),
    ] {
        let mut fixture = ConditionalRoundTrip::new(format, spelling);
        for (name, id) in [("a", 999712), ("b", 999713)] {
            fixture.state = fixture.state.with_local(
                name,
                ProgramValue::of_stored_bool(crate::kernel::StoredConditionTerm::variable(
                    Variable(id),
                )),
            );
        }
        for replacement in [
            "if a == b { true } else { false }",
            "a",
            "if y < z { true } else { false }",
        ] {
            let equality = fixture.lower(&format!("flag == ({replacement})"));
            let literal = format!("(5 as {spelling})");
            for guard in ["flag", "not flag"] {
                for arm in ["x", literal.as_str()] {
                    for reverse in [false, true] {
                        let original = fixture.goal(guard, reverse, arm);
                        fixture.check(&original, &equality, guard, reverse);
                    }
                }
            }
        }
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.5s in the parallel gate"]
fn boolean_variable_guard_conditionals_round_trip_after_rewrite() {
    use crate::kernel::MachineIntegerType as T;
    for (format, spelling) in [
        (T::Int32, "int32"),
        (T::UInt32, "uint32"),
        (T::Int64, "int64"),
        (T::UInt64, "uint64"),
    ] {
        for guard in ["flag", "not flag"] {
            for reverse in [false, true] {
                check_conditional_round_trip(format, spelling, guard, reverse, 9);
            }
        }
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.0s in the parallel gate"]
fn reflexive_guard_conditionals_round_trip_after_rewrite() {
    use crate::kernel::MachineIntegerType as T;
    for (format, spelling) in [
        (T::Int32, "int32"),
        (T::UInt32, "uint32"),
        (T::Int64, "int64"),
        (T::UInt64, "uint64"),
    ] {
        for op in ["==", "!=", "<", "<=", ">", ">="] {
            let guard = format!("x {op} y");
            for reverse in [false, true] {
                check_conditional_round_trip_using_equality(
                    format, spelling, &guard, reverse, "x == y",
                );
            }
        }
    }
}

#[test]
fn closed_machine_equality_lowering_retains_its_comparison() {
    use crate::kernel::MachineIntegerType as T;
    let state = ExecutionState::new();
    // A wide equality is filed at `int64`, as the folding constructor files
    // a symbolic one.
    for (spelling, filed) in [
        ("int8", T::Int8),
        ("uint8", T::UInt8),
        ("int16", T::Int16),
        ("uint16", T::UInt16),
        ("int32", T::Int32),
        ("uint32", T::UInt32),
        ("int64", T::Int64),
        ("uint64", T::Int64),
    ] {
        for (right, operator, held, truth) in [
            (5, "==", true, false),
            (9, "==", true, true),
            (5, "!=", false, true),
            (9, "!=", false, false),
        ] {
            let source = format!(
                "theorem probe() {{ requires (9 as {spelling}) {operator} ({right} as {spelling}); ensures true; }}"
            );
            let file = parser::parse(&source).unwrap();
            let Requirement::Proposition(written) = &file.theorem_definitions()[0].requires()[0]
            else {
                panic!("requirement")
            };
            let lowered = relower_written_proposition(written, &state).unwrap();
            let Proposition::ConditionIs(condition, actual_held) = &lowered else {
                panic!("expected a condition: {lowered:?}")
            };
            let Some((actual, CompareRelation::Equal, _)) = condition.producer_view().comparison()
            else {
                panic!("{source}: {lowered:?}")
            };
            assert_eq!((actual, *actual_held), (filed, held), "{source}");
            assert_eq!(
                PureFactContext::new().decide_boolean_operand(condition.producer_view())
                    == Some(held),
                truth,
                "{source}"
            );
            assert_eq!(
                crate::kernel::machine_integer::comparison::closed_condition_value(
                    condition.producer_view()
                ) == Some(held),
                truth,
                "{source}: {condition:?}"
            );
            let raised =
                synthesize_surface_proposition(&lowered, ParameterBinding::default(), &state)
                    .unwrap();
            assert_eq!(
                relower_written_proposition(&raised, &state).unwrap(),
                lowered,
                "{source}: {}",
                crate::surface::printing::source_click_proposition(&raised)
            );
        }
    }
}

#[test]
fn a_constant_condition_raises_as_a_bool_literal_that_lowers_back() {
    let state = ExecutionState::new();
    for constant in [false, true] {
        for held in [false, true] {
            let kernel = Proposition::condition_is(
                crate::kernel::StoredConditionTerm::constant(constant),
                held,
            );
            let raised =
                synthesize_surface_proposition(&kernel, ParameterBinding::default(), &state)
                    .unwrap();
            let text = crate::surface::printing::source_click_proposition(&raised);
            let literal = if constant { "true" } else { "false" };
            let expected = if held {
                literal.to_string()
            } else {
                format!("not {literal}")
            };
            assert_eq!(text, expected);
            assert_eq!(
                relower_written_proposition(&raised, &state).unwrap(),
                kernel
            );
            let file = parser::parse(&format!(
                "theorem probe() {{ requires {text}; ensures true; }}"
            ))
            .unwrap();
            let Requirement::Proposition(written) = &file.theorem_definitions()[0].requires()[0]
            else {
                panic!("requirement")
            };
            assert_eq!(written, &raised, "{text}");
            assert_eq!(
                relower_written_proposition(written, &state).unwrap(),
                kernel,
                "{text}"
            );
        }
    }
}

#[test]
fn closed_bool_literal_comparison_lowering_retains_its_comparison() {
    let state = ExecutionState::new();
    for (left, operator, right, held, truth) in [
        (true, "==", false, true, false),
        (true, "==", true, true, true),
        (false, "!=", true, false, true),
        (true, "!=", true, false, false),
    ] {
        let source =
            format!("theorem probe() {{ requires {left} {operator} {right}; ensures true; }}");
        let file = parser::parse(&source).unwrap();
        let Requirement::Proposition(written) = &file.theorem_definitions()[0].requires()[0] else {
            panic!("requirement")
        };
        let lowered = relower_written_proposition(written, &state).unwrap();
        let Proposition::ConditionIs(condition, actual_held) = &lowered else {
            panic!("{source}: {lowered:?}")
        };
        assert!(condition.operand_view().equality().is_some());
        assert_eq!(*actual_held, held, "{source}");
        assert_eq!(
            crate::kernel::machine_integer::comparison::closed_condition_value(
                condition.operand_view()
            ) == Some(held),
            truth,
            "{source}"
        );
        assert_eq!(
            PureFactContext::new().decide_boolean_operand(condition.operand_view()) == Some(held),
            truth,
            "{source}"
        );
        let raised =
            synthesize_surface_proposition(&lowered, ParameterBinding::default(), &state).unwrap();
        assert_eq!(
            relower_written_proposition(&raised, &state).unwrap(),
            lowered,
            "{source}: {}",
            crate::surface::printing::source_click_proposition(&raised)
        );
    }
}

fn bitwise_round_trip_operands(spelling: &str) -> [String; 4] {
    [
        format!("z & (7 as {spelling})"),
        format!("z | (7 as {spelling})"),
        format!("z ^ (7 as {spelling})"),
        "~z".into(),
    ]
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 2.2s in the parallel gate"]
fn nested_machine_conditionals_round_trip_after_rewrite() {
    use MachineIntegerType as T;
    for (format, spelling) in [
        (T::Int32, "int32"),
        (T::UInt32, "uint32"),
        (T::Int64, "int64"),
        (T::UInt64, "uint64"),
    ] {
        let mut fixture = ConditionalRoundTrip::new(format, spelling);
        fixture.state = fixture.state.with_local(
            "inner",
            ProgramValue::of_stored_bool(crate::kernel::StoredConditionTerm::variable(Variable(
                999712,
            ))),
        );
        for replacement in [
            "y".into(),
            format!("y & (7 as {spelling})"),
            "if inner { y } else { z }".into(),
            format!("if y < z {{ y }} else {{ 4 as {spelling} }}"),
        ] {
            let equality = fixture.lower(&format!("x == ({replacement})"));
            for guard in ["flag", "not flag", "y < z", "y == z"] {
                for reverse in [false, true] {
                    let original = fixture.goal(guard, reverse, "x");
                    fixture.check(&original, &equality, guard, reverse);
                }
            }
        }
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.3s in the parallel gate"]
fn bitwise_arm_conditionals_round_trip_after_rewrite() {
    use crate::kernel::MachineIntegerType as T;
    for (format, spelling) in [
        (T::Int32, "int32"),
        (T::UInt32, "uint32"),
        (T::Int64, "int64"),
        (T::UInt64, "uint64"),
    ] {
        for operand in bitwise_round_trip_operands(spelling) {
            let equality = format!("x == ({operand})");
            for guard in ["flag", "not flag"] {
                for reverse in [false, true] {
                    check_conditional_round_trip_using_equality(
                        format, spelling, guard, reverse, &equality,
                    );
                }
            }
        }
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 4.4s in the parallel gate"]
fn bitwise_guard_conditionals_round_trip_after_rewrite() {
    use crate::kernel::MachineIntegerType as T;
    for (format, spelling) in [
        (T::Int32, "int32"),
        (T::UInt32, "uint32"),
        (T::Int64, "int64"),
        (T::UInt64, "uint64"),
    ] {
        // The source goal depends on the guard and comparison direction,
        // while the equality depends only on the bitwise operand.
        let fixture = ConditionalRoundTrip::new(format, spelling);
        let equalities = bitwise_round_trip_operands(spelling)
            .map(|operand| fixture.lower(&format!("x == ({operand})")));
        for guard in [
            "x < y", "x <= y", "x > y", "x >= y", "x == y", "x != y", "y < x", "y <= x", "y > x",
            "y >= x", "y == x", "y != x",
        ] {
            for reverse in [false, true] {
                let original = fixture.goal(guard, reverse, "z");
                for equality in &equalities {
                    fixture.check(&original, equality, guard, reverse);
                }
            }
        }
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.6s in the parallel gate"]
fn intrinsically_decided_bitwise_guards_retain_their_conditionals() {
    use crate::kernel::MachineIntegerType as T;
    for (format, spelling) in [
        (T::Int32, "int32"),
        (T::UInt32, "uint32"),
        (T::Int64, "int64"),
        (T::UInt64, "uint64"),
    ] {
        let _session = crate::kernel::VerificationSession::enter();
        let state = ExecutionState::new()
            .with_local(
                "z",
                format
                    .value_from_term(OldMachineTerm::var(Variable(999710)))
                    .expect("test value admits its written operand"),
            )
            .with_local(
                "y",
                format
                    .value_from_term(OldMachineTerm::var(Variable(999709)))
                    .expect("test value admits its written operand"),
            );
        for guard in [
            format!("(z & (7 as {spelling})) < (100 as {spelling})"),
            format!("(z ^ (7 as {spelling})) == (z ^ (7 as {spelling}))"),
            format!("(z | (7 as {spelling})) < (z | (7 as {spelling}))"),
            "(~z) == (~z)".into(),
            "(~z) < (~z)".into(),
            "(z >> 1) == (z >> 1)".into(),
            "(z >> 1) < (z >> 1)".into(),
        ] {
            let text = format!("to_integer(if {guard} {{ y }} else {{ 3 as {spelling} }}) <= 100");
            let file = parser::parse(&format!(
                "theorem probe() {{ requires {text}; ensures true; }}"
            ))
            .unwrap();
            let Requirement::Proposition(written) = &file.theorem_definitions()[0].requires()[0]
            else {
                panic!()
            };
            let original = relower_written_proposition(written, &state).unwrap();
            assert!(
                matches!(
                    original.written_machine_comparison(),
                    Some((_, _, [OldMachineTerm::If { .. }, _], true))
                ),
                "{text}: {original:?}"
            );
            let raised =
                synthesize_surface_proposition(&original, ParameterBinding::default(), &state)
                    .unwrap();
            assert_eq!(
                relower_written_proposition(&raised, &state).unwrap(),
                original,
                "{text}"
            );
            let printed = crate::surface::printing::source_click_proposition(&raised);
            let file = parser::parse(&format!(
                "theorem probe() {{ requires {printed}; ensures true; }}"
            ))
            .unwrap();
            let Requirement::Proposition(parsed) = &file.theorem_definitions()[0].requires()[0]
            else {
                panic!()
            };
            assert_eq!(
                relower_written_proposition(parsed, &state).unwrap(),
                original,
                "{printed}"
            );
        }
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.5s in the parallel gate"]
fn mixed_format_integer_comparisons_of_bitwise_values_round_trip() {
    use crate::kernel::MachineIntegerType as T;
    for (format, spelling) in [
        (T::Int32, "int32"),
        (T::UInt32, "uint32"),
        (T::Int64, "int64"),
        (T::UInt64, "uint64"),
    ] {
        let _session = crate::kernel::VerificationSession::enter();
        let state = ExecutionState::new()
            .with_local(
                "z",
                format
                    .value_from_term(OldMachineTerm::var(Variable(999710)))
                    .expect("test value admits its written operand"),
            )
            .with_local(
                "y",
                format
                    .value_from_term(OldMachineTerm::var(Variable(999709)))
                    .expect("test value admits its written operand"),
            );
        for op in ["&", "|", "^"] {
            let text = format!("(z {op} (7 as {spelling})) < y");
            let file = parser::parse(&format!(
                "theorem probe() {{ requires {text}; ensures true; }}"
            ))
            .unwrap();
            let Requirement::Proposition(written) = &file.theorem_definitions()[0].requires()[0]
            else {
                panic!()
            };
            let native = relower_written_proposition(written, &state).unwrap();
            let Some((_, _, [left, right], true)) = native.written_machine_comparison() else {
                panic!("native bitwise comparison");
            };
            let left = crate::kernel::IntegerTerm::from_machine(format, left.clone()).unwrap();
            // Same-format observations canonically use a native comparison.
            // A mixed-format observation pair must retain its Integer form.
            let other_format = if format.format().bits() == 32 {
                T::Int64
            } else {
                T::Int32
            };
            let right =
                crate::kernel::IntegerTerm::from_machine(other_format, right.clone()).unwrap();
            let state = state.clone().with_local(
                "y",
                other_format
                    .value_from_term(OldMachineTerm::var(Variable(999709)))
                    .expect("test value admits its written operand"),
            );
            for condition in [
                crate::kernel::IntegerComparisonOperator::LessThan
                    .condition(left.clone(), right.clone()),
                crate::kernel::IntegerComparisonOperator::Equal.condition(left, right),
            ] {
                for truth in [true, false] {
                    let original = Proposition::condition_is(condition.clone(), truth);
                    let raised = synthesize_surface_proposition(
                        &original,
                        ParameterBinding::default(),
                        &state,
                    )
                    .unwrap();
                    assert_eq!(
                        relower_written_proposition(&raised, &state).unwrap(),
                        original,
                        "{text}: {raised:?}"
                    );
                    let printed = crate::surface::printing::source_click_proposition(&raised);
                    let file = parser::parse(&format!(
                        "theorem probe() {{ requires {printed}; ensures true; }}"
                    ))
                    .unwrap();
                    let Requirement::Proposition(parsed) =
                        &file.theorem_definitions()[0].requires()[0]
                    else {
                        panic!()
                    };
                    assert_eq!(
                        relower_written_proposition(parsed, &state).unwrap(),
                        original,
                        "{printed}"
                    );
                }
            }
        }
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.7s in the parallel gate"]
fn closed_word32_equality_guards_with_selected_literal_arms_round_trip() {
    use crate::kernel::MachineIntegerType as T;
    for (format, spelling) in [(T::Int32, "int32"), (T::UInt32, "uint32")] {
        for guard in ["x == 9", "x != 9"] {
            for replacement in [9, 10] {
                for reverse in [false, true] {
                    check_conditional_round_trip(format, spelling, guard, reverse, replacement);
                }
            }
        }
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 2.7s in the parallel gate"]
fn fixed_right_shifts_in_conditionals_round_trip_after_rewrite() {
    use crate::kernel::MachineIntegerType as T;
    for (format, spelling, max_count) in [
        (T::Int32, "int32", 31),
        (T::UInt32, "uint32", 31),
        (T::Int64, "int64", 63),
        (T::UInt64, "uint64", 63),
    ] {
        for count in [1, 7, max_count] {
            let equality = format!("x == (z >> {count})");
            for reverse in [false, true] {
                for guard in ["flag", "not flag"] {
                    check_conditional_round_trip_using_equality(
                        format, spelling, guard, reverse, &equality,
                    );
                }
                for guard in ["x < y", "x == y", "y <= x", "y != x"] {
                    check_conditional_round_trip_with_arm(
                        format, spelling, guard, reverse, &equality, "z",
                    );
                }
            }
        }
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.6s in the parallel gate"]
fn fixed_unsigned_left_shifts_in_conditionals_round_trip_after_rewrite() {
    use crate::kernel::MachineIntegerType as T;
    for (format, spelling, max_count) in [(T::UInt32, "uint32", 31), (T::UInt64, "uint64", 63)] {
        for count in [1, 7, max_count] {
            let equality = format!("x == (z << {count})");
            for reverse in [false, true] {
                for guard in ["flag", "not flag"] {
                    check_conditional_round_trip_using_equality(
                        format, spelling, guard, reverse, &equality,
                    );
                }
                for guard in ["x < y", "x == y", "y <= x", "y != x"] {
                    check_conditional_round_trip_with_arm(
                        format, spelling, guard, reverse, &equality, "z",
                    );
                }
            }
        }
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 2.4s in the parallel gate"]
fn variable_shift_counts_in_conditionals_round_trip_after_rewrite() {
    use MachineIntegerType as T;
    for (format, spelling, operator) in [
        (T::Int32, "int32", ">>"),
        (T::UInt32, "uint32", ">>"),
        (T::Int64, "int64", ">>"),
        (T::UInt64, "uint64", ">>"),
        (T::UInt32, "uint32", "<<"),
        (T::UInt64, "uint64", "<<"),
    ] {
        let mut fixture = ConditionalRoundTrip::new(format, spelling);
        fixture.state = fixture.state.with_local(
            "w",
            format
                .value_from_term(OldMachineTerm::var(Variable(999712)))
                .expect("test value admits its written operand"),
        );
        for count in ["w", "3"] {
            let equality = fixture.lower(&format!("x == (z {operator} {count})"));
            for reverse in [false, true] {
                for (guards, arm) in [
                    (&["flag", "not flag"][..], "x"),
                    (&["x < y", "x == y", "y <= x", "y != x"][..], "z"),
                ] {
                    for guard in guards {
                        let original = fixture.goal(guard, reverse, arm);
                        fixture.check(&original, &equality, guard, reverse);
                    }
                }
            }
        }
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.6s in the parallel gate"]
fn signed_variable_arithmetic_in_conditionals_round_trips_after_rewrite() {
    use MachineIntegerType as T;
    for (format, spelling) in [(T::Int32, "int32"), (T::Int64, "int64")] {
        let mut fixture = ConditionalRoundTrip::new(format, spelling);
        fixture.state = fixture.state.with_local(
            "w",
            format
                .value_from_term(OldMachineTerm::var(Variable(999712)))
                .expect("test value admits its written operand"),
        );
        for operator in ["+", "-", "*", "&"] {
            let equality = fixture.lower(&format!("x == ((z {operator} w) as {spelling})"));
            for reverse in [false, true] {
                for (guards, arm) in [
                    (&["flag", "not flag"][..], "x"),
                    (&["x < y", "x == y", "y <= x", "y != x"][..], "z"),
                ] {
                    for guard in guards {
                        let original = fixture.goal(guard, reverse, arm);
                        fixture.check(&original, &equality, guard, reverse);
                    }
                }
            }
        }
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 3.0s in the parallel gate"]
fn wrapping_add_subtract_in_conditionals_round_trip_after_rewrite() {
    use crate::kernel::MachineIntegerType as T;
    for (format, spelling, boundary) in [
        (T::UInt32, "uint32", u64::from(u32::MAX)),
        (T::UInt64, "uint64", u64::MAX),
    ] {
        for (op, value) in ["+", "-"]
            .into_iter()
            .flat_map(|op| [1, 7, boundary].map(|value| (op, value)))
        {
            let equality = format!("x == (z {op} ({value} as {spelling}))");
            for reverse in [false, true] {
                for guard in ["flag", "not flag"] {
                    check_conditional_round_trip_using_equality(
                        format, spelling, guard, reverse, &equality,
                    );
                }
                for guard in ["x < y", "x == y", "y <= x", "y != x"] {
                    check_conditional_round_trip_with_arm(
                        format, spelling, guard, reverse, &equality, "z",
                    );
                }
            }
        }
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.7s in the parallel gate"]
fn two_variable_unsigned_arithmetic_in_conditionals_round_trips_after_rewrite() {
    use crate::kernel::MachineIntegerType as T;
    for (format, spelling) in [(T::UInt32, "uint32"), (T::UInt64, "uint64")] {
        let mut fixture = ConditionalRoundTrip::new(format, spelling);
        fixture.state = fixture.state.clone().with_local(
            "w",
            format
                .value_from_term(OldMachineTerm::var(Variable(999712)))
                .expect("test value admits its written operand"),
        );
        for operator in ["+", "-", "*"] {
            let equality = fixture.lower(&format!("x == ((z {operator} w) as {spelling})"));
            for reverse in [false, true] {
                for (guards, then_value) in [
                    (&["flag", "not flag"][..], "x"),
                    (&["x < y", "x == y", "y <= x", "y != x"][..], "z"),
                ] {
                    for guard in guards {
                        let original = fixture.goal(guard, reverse, then_value);
                        fixture.check(&original, &equality, guard, reverse);
                    }
                }
            }
        }
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.8s in the parallel gate"]
fn variable_divisors_in_conditionals_round_trip_after_rewrite() {
    use MachineIntegerType as T;
    for (format, spelling) in [(T::UInt32, "uint32"), (T::UInt64, "uint64")] {
        let mut fixture = ConditionalRoundTrip::new(format, spelling);
        fixture.state = fixture.state.with_local(
            "w",
            format
                .value_from_term(OldMachineTerm::var(Variable(999712)))
                .expect("test value admits its written operand"),
        );
        for operator in ["/", "%"] {
            let literal = format!("(3 as {spelling})");
            for divisor in ["w", literal.as_str()] {
                let equality = fixture.lower(&format!("x == (z {operator} {divisor})"));
                for reverse in [false, true] {
                    for (guards, arm) in [
                        (&["flag", "not flag"][..], "x"),
                        (&["x < y", "x == y", "y <= x", "y != x"][..], "z"),
                    ] {
                        for guard in guards {
                            let original = fixture.goal(guard, reverse, arm);
                            fixture.check(&original, &equality, guard, reverse);
                        }
                    }
                }
            }
        }
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 2.9s in the parallel gate"]
fn literal_divisors_in_conditionals_round_trip_after_rewrite() {
    use crate::kernel::MachineIntegerType as T;
    for (format, spelling, boundary) in [
        (T::UInt32, "uint32", u64::from(u32::MAX)),
        (T::UInt64, "uint64", u64::MAX),
    ] {
        for (op, value) in ["/", "%"]
            .into_iter()
            .flat_map(|op| [3, 7, boundary].map(|value| (op, value)))
        {
            let equality = format!("x == (z {op} ({value} as {spelling}))");
            for reverse in [false, true] {
                for guard in ["flag", "not flag"] {
                    check_conditional_round_trip_using_equality(
                        format, spelling, guard, reverse, &equality,
                    );
                }
                for guard in ["x < y", "x == y", "y <= x", "y != x"] {
                    check_conditional_round_trip_with_arm(
                        format, spelling, guard, reverse, &equality, "z",
                    );
                }
            }
        }
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 2.9s in the parallel gate"]
fn signed_literal_divisors_in_conditionals_round_trip_after_rewrite() {
    use crate::kernel::MachineIntegerType as T;
    for (format, spelling) in [(T::Int32, "int32"), (T::Int64, "int64")] {
        let fixture = ConditionalRoundTrip::new(format, spelling);
        for op in ["/", "%"] {
            for divisor in [3, 7, -3, -7] {
                let equality = fixture.lower(&format!("x == (z {op} (({divisor}) as {spelling}))"));
                for reverse in [false, true] {
                    for (guards, then_value) in [
                        (&["flag", "not flag"][..], "x"),
                        (&["x < y", "x == y", "y <= x", "y != x"][..], "z"),
                    ] {
                        for guard in guards {
                            let original = fixture.goal(guard, reverse, then_value);
                            fixture.check(&original, &equality, guard, reverse);
                        }
                    }
                }
            }
        }
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 3.0s in the parallel gate"]
fn wrapping_product_in_conditionals_round_trip_after_rewrite() {
    use crate::kernel::MachineIntegerType as T;
    for (format, spelling, boundary) in [
        (T::UInt32, "uint32", u64::from(u32::MAX)),
        (T::UInt64, "uint64", u64::MAX),
    ] {
        for value in [3, 7, boundary] {
            for product in [
                format!("z * ({value} as {spelling})"),
                format!("({value} as {spelling}) * z"),
            ] {
                let equality = format!("x == ({product})");
                for reverse in [false, true] {
                    for guard in ["flag", "not flag"] {
                        check_conditional_round_trip_using_equality(
                            format, spelling, guard, reverse, &equality,
                        );
                    }
                    for guard in ["x < y", "x == y", "y <= x", "y != x"] {
                        check_conditional_round_trip_with_arm(
                            format, spelling, guard, reverse, &equality, "z",
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn a_reflexive_pointer_equality_raises_as_contract_equality_that_lowers_back() {
    use crate::kernel::Pointer;
    let _session = crate::kernel::VerificationSession::enter();
    let node = Pointer::new(
        Address::symbolic(Variable(999977)),
        ProgramType::Int32Pointer,
    );
    let parameters = [crate::languages::interface::ImportedParameter::new(
        InterfaceType::Int32Pointer,
        "node".into(),
        None,
    )];
    let arguments = [ProgramExpression::value(ProgramValue::Pointer(
        node.clone(),
    ))];
    let binding = ParameterBinding::new(&parameters, &arguments);
    let state = ExecutionState::new().with_local("node", ProgramValue::Pointer(node.clone()));
    // A fold of `fact p == identity` with both sides `node` owes this
    // pointer equality. It raises as contract `==`, not as the weaker
    // address-word equality, and lowering keeps its node.
    for (held, expected) in [(true, "node == node"), (false, "node != node")] {
        let equality = Proposition::condition_is(
            StoredConditionTerm::written_address_equal(
                &node.address().clone(),
                &node.address().clone(),
            ),
            held,
        );
        let surface = synthesize_surface_proposition(&equality, binding, &state).unwrap();
        assert_eq!(
            crate::surface::printing::source_click_proposition(&surface),
            expected
        );
        assert_eq!(
            relower_written_proposition(&surface, &state).unwrap(),
            equality,
            "{expected}"
        );
    }
}

#[test]
fn call_capture_names_the_selected_result_at_its_declared_type() {
    use crate::kernel::{LocalBindingId, LocalFunctionId};
    use crate::languages::interface::ImportedFunction;

    let capture = LocalBindingId::temporary(LocalFunctionId::new(None, "f".into()), 0);
    capture.initialize_program_type(ProgramType::Int32);
    let capture = crate::kernel::BindingName::from(capture);
    let (call, result) = crate::kernel::program_call_value(0, "get", Vec::new());
    let function = ImportedFunction::external(InterfaceType::Int32, "f".into(), Vec::new())
        .with_prelowered_kernel_function(crate::kernel::program_function(
            ProgramType::Int32,
            "f",
            Vec::new(),
            crate::kernel::program_seq(call, crate::kernel::program_assign(&capture, result)),
        ));
    let layout = crate::surface::lowering::SourceExecutionLayout::for_function(&function).unwrap();
    let term = OldMachineTerm::var(Variable(977_921));
    let value = crate::kernel::int32(term.clone());
    let state = ExecutionState::new().with_local(&capture, value.clone());
    let mut points = RecordedStates::new().with_source_layout(layout);
    let expected = SyntaxTerm::RegionResult(CodeRegionRef::Path(vec![SourcePathStep::Call(
        "get".into(),
        0,
    )]));

    let raise = |points: &RecordedStates, sought: &OldMachineTerm, state: &ExecutionState| {
        let _scope = SynthesisRecordedPointsScope::enter(points);
        raise_old_word(
            None,
            sought,
            ParameterBinding::default(),
            state,
            &BTreeMap::new(),
        )
    };
    let before = ProgramPointSelector::test_entry("before".into());
    points.insert(before.clone(), ExecutionState::new());
    points.record_call_result(0, Some(value.clone()));
    assert_eq!(raise(&points, &term, &state), Some(expected.clone()));
    let saved = ProgramPointSelector::test_entry("saved".into());
    points.insert(saved.clone(), state.clone());

    // The same static call runs again and its capture is assigned a new
    // symbolic value. The earlier value is still named at the recorded point.
    let newer = OldMachineTerm::var(Variable(977_922));
    let newer_value = crate::kernel::int32(newer.clone());
    let current = state.clone().with_local(&capture, newer_value.clone());
    points.record_call_result(0, Some(newer_value.clone()));
    let historical = SyntaxTerm::At {
        selector: saved,
        expression: Box::new(expected.clone()),
    };
    assert_eq!(raise(&points, &newer, &current), Some(expected.clone()));
    assert_eq!(raise(&points, &term, &current), Some(historical.clone()));

    let lower = |expression| {
        crate::surface::lowering::elaborate_fixed_state_expression(
            expression,
            BTreeMap::new(),
            &current,
            None,
            ProgramValueBindings::new(),
            ProgramValueBindings::new(),
            None,
            &points,
            SpecDefinitions::new(
                &PredicateEnvironment::new(&[]),
                &ClickFunctionEnvironment::new(&[]),
            ),
            BTreeSet::new(),
            BTreeMap::new(),
        )
    };
    assert_eq!(lower(&historical).unwrap(), SpecExpression::value(value));
    assert_eq!(
        lower(&expected).unwrap(),
        SpecExpression::value(newer_value)
    );
    let missing = SyntaxTerm::At {
        selector: before,
        expression: Box::new(expected.clone()),
    };
    assert!(lower(&missing).unwrap_err().contains("at `before.entry`"));

    points.record_call_result(
        0,
        Some(ProgramValue::UInt32(
            crate::kernel::RetainedUInt32::from_written_word(term.clone()),
        )),
    );
    assert_ne!(raise(&points, &term, &state), Some(expected));
}

#[test]
fn floating_call_capture_names_only_the_selected_read() {
    use crate::kernel::{
        ExecutionValue, KernelFloatType, KernelTerm, KernelTermNode, LocalBindingId,
        LocalFunctionId, RetainedProgramValue, SpecPoint, StoredExecutionValue,
    };
    use crate::languages::interface::ImportedFunction;

    let _session = crate::kernel::VerificationSession::enter();
    for (format, interface) in [
        (KernelFloatType::Float32, InterfaceType::Float32),
        (KernelFloatType::Float64, InterfaceType::Float64),
    ] {
        let ty = format.program_type();
        let capture = LocalBindingId::temporary(LocalFunctionId::new(None, "f".into()), 0);
        capture.initialize_program_type(ty);
        let capture = crate::kernel::BindingName::from(capture);
        let (call, result) = crate::kernel::program_call_value(0, "get", Vec::new());
        let function = ImportedFunction::external(interface, "f".into(), Vec::new())
            .with_prelowered_kernel_function(crate::kernel::program_function(
                ty,
                "f",
                Vec::new(),
                crate::kernel::program_seq(call, crate::kernel::program_assign(&capture, result)),
            ));
        let layout = crate::surface::lowering::SourceExecutionLayout::for_function(&function)
            .expect("call capture layout");
        let mut points = RecordedStates::new().with_source_layout(layout);
        let first = ExecutionState::new()
            .with_memory(SymbolicMemory::new().with_block("floating-capture-cell", 8));
        let second = first.clone().begin_function_entry_memory();
        assert_eq!(first.memory(), second.memory());
        let cell = Address::new(
            AddressBase::Concrete("floating-capture-cell".into()),
            AddressOffset::constant(0),
        );
        let read = SpecExpression::MemoryLoad {
            point: SpecPoint::Current,
            pointer: Box::new(SpecExpression::value(ProgramValue::typed_pointer(
                cell.clone(),
                ty.pointer_to().unwrap(),
            ))),
            value_type: ty,
            exact: true,
        };
        let [selected, other] = [&first, &second].map(|state| {
            let (value, _) = crate::kernel::evaluate_checked_resource_value(
                state,
                &read,
                None,
                &PureFactContext::new(),
            )
            .expect("exact checked float read");
            value.shared().expect("retained read").clone()
        });
        assert_ne!(selected, other);
        let KernelTermNode::FloatRead(descriptor) = selected.node() else {
            panic!("a floating read");
        };
        let (point, _) = descriptor.parts();
        let stored = |root| StoredExecutionValue::from(ExecutionValue::Shared(root));
        let captured = stored(selected.clone());
        let wrong_point = stored(other.clone());
        let wrong_cell = stored(KernelTerm::float_read(
            format,
            point.clone(),
            Address::null().shared().clone(),
        ));
        let wrong_kind = match format {
            KernelFloatType::Float32 => crate::kernel::LoadKind::Float64,
            KernelFloatType::Float64 => crate::kernel::LoadKind::Float32,
        };
        let wrong_kind = StoredExecutionValue::from(format.value(OldMachineTerm::read_named(
            point.clone(),
            cell.clone(),
            wrong_kind,
        )));
        let expected = SyntaxTerm::RegionResult(CodeRegionRef::Path(vec![SourcePathStep::Call(
            "get".into(),
            0,
        )]));

        for recorded in [
            RetainedProgramValue::from(ExecutionValue::Shared(selected.clone())),
            RetainedProgramValue::from(format.value(OldMachineTerm::read_named(
                point.clone(),
                cell,
                format.load_kind(),
            ))),
        ] {
            points.record_retained_call_result(0, Some(recorded));
            assert_eq!(
                points.call_capture_expression(&capture, &captured, None),
                Some(expected.clone())
            );
            for other in [&wrong_point, &wrong_cell, &wrong_kind] {
                assert!(
                    points
                        .call_capture_expression(&capture, other, None)
                        .is_none()
                );
            }
            assert!(!selected.has_cached_native_argument());
            assert!(!other.has_cached_native_argument());
        }
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.1s in the parallel gate"]
fn widening_casts_in_conditionals_round_trip_after_rewrite() {
    use MachineIntegerType as T;
    for (destination, spelling) in [(T::Int64, "int64"), (T::UInt64, "uint64")] {
        for source in [T::Int32, T::UInt32] {
            let mut fixture = ConditionalRoundTrip::new(destination, spelling);
            fixture.state = fixture.state.with_local(
                "w",
                source
                    .value_from_term(OldMachineTerm::var(Variable(999712)))
                    .expect("test value admits its written operand"),
            );
            let equality = fixture.lower(&format!("x == (w as {spelling})"));
            for reverse in [false, true] {
                for (guard, arm) in [
                    ("flag", "x"),
                    ("not flag", "x"),
                    ("x < y", "z"),
                    ("x == y", "z"),
                    ("y <= x", "z"),
                    ("y != x", "z"),
                ] {
                    fixture.check(
                        &fixture.goal(guard, reverse, arm),
                        &equality,
                        guard,
                        reverse,
                    );
                }
            }
        }
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.9s in the parallel gate"]
fn signedness_casts_in_conditionals_round_trip_after_rewrite() {
    use MachineIntegerType as T;
    for (source, destination, spelling) in [
        (T::UInt32, T::Int32, "int32"),
        (T::Int32, T::UInt32, "uint32"),
        (T::UInt64, T::Int64, "int64"),
        (T::Int64, T::UInt64, "uint64"),
    ] {
        let mut fixture = ConditionalRoundTrip::new(destination, spelling);
        fixture.state = fixture.state.with_local(
            "w",
            source
                .value_from_term(OldMachineTerm::var(Variable(999712)))
                .expect("test value admits its written operand"),
        );
        let equality = fixture.lower(&format!("x == (w as {spelling})"));
        for reverse in [false, true] {
            for (guard, arm) in [
                ("flag", "x"),
                ("not flag", "x"),
                ("x < y", "z"),
                ("x == y", "z"),
                ("y <= x", "z"),
                ("y != x", "z"),
            ] {
                fixture.check(
                    &fixture.goal(guard, reverse, arm),
                    &equality,
                    guard,
                    reverse,
                );
            }
        }
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.9s in the parallel gate"]
fn low_word_casts_in_conditionals_round_trip_after_rewrite() {
    use MachineIntegerType as T;
    for (destination, spelling) in [(T::Int32, "int32"), (T::UInt32, "uint32")] {
        for source in [T::Int64, T::UInt64] {
            let mut fixture = ConditionalRoundTrip::new(destination, spelling);
            fixture.state = fixture.state.with_local(
                "w",
                source
                    .value_from_term(OldMachineTerm::var(Variable(999712)))
                    .expect("test value admits its written operand"),
            );
            let equality = fixture.lower(&format!("x == (w as {spelling})"));
            for reverse in [false, true] {
                for (guard, arm) in [
                    ("flag", "x"),
                    ("not flag", "x"),
                    ("x < y", "z"),
                    ("x == y", "z"),
                    ("y <= x", "z"),
                    ("y != x", "z"),
                ] {
                    fixture.check(
                        &fixture.goal(guard, reverse, arm),
                        &equality,
                        guard,
                        reverse,
                    );
                }
            }
        }
    }
}

#[test]
fn recorded_volatile_read_slots_retain_the_producer_value() {
    let _session = crate::kernel::VerificationSession::enter();
    let root = crate::kernel::KernelTerm::variable(
        crate::kernel::KernelType::Program(ProgramType::Float32),
        Variable(10993674),
    );
    let mut points = RecordedStates::new();
    points.record_read_retained_event_values(3, std::iter::once(root.clone().into()));
    assert_eq!(
        points.read_event_results.get(&(3, 0)).unwrap().root(),
        Some(&root)
    );
    let branch = points.clone();
    assert_eq!(
        branch.read_event_results.get(&(3, 0)).unwrap().root(),
        Some(&root)
    );
}

#[test]
fn captured_word_diagnostics_name_the_declaration_at_its_own_carrier() {
    use crate::kernel::{ExecutionValue, KernelTerm, KernelTermExport, KernelType};
    use crate::languages::interface::ImportedParameter;
    let _session = crate::kernel::VerificationSession::enter();
    let entries = [
        (InterfaceType::Int32, "count"),
        (InterfaceType::UInt32, "mask"),
    ];
    let words = entries.map(|(ty, _)| {
        ExecutionValue::Shared(KernelTerm::variable(
            KernelType::Program(ty.to_kernel_type()),
            Variable(999890),
        ))
    });
    let exports = KernelTermExport::machine_export_count();
    for order in [[0, 1], [1, 0]] {
        let parameters = order
            .map(|index| ImportedParameter::new(entries[index].0, entries[index].1.into(), None));
        let arguments = order.map(|index| ProgramExpression::value(words[index].clone()));
        let naming = std::sync::Arc::new(crate::surface::ParameterNaming::new(
            &parameters,
            &arguments,
        ));
        for binding in [
            ParameterBinding::new(&parameters, &arguments),
            ParameterBinding::new(&parameters, &arguments).with_naming(&naming),
        ] {
            for index in 0..2 {
                assert_eq!(
                    crate::surface::diagnostics::describe_execution_value(&words[index], binding),
                    entries[index].1
                );
            }
        }
    }
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}

#[test]
fn recorded_boolean_scalar_names_keep_the_written_carriers_without_export() {
    use crate::kernel::{
        AlgebraicBitvectorMatchArm, ExecutionValue, KernelMatch, KernelTerm, KernelTermImport,
        KernelType, MachineOperandView,
    };

    let _session = crate::kernel::VerificationSession::enter();
    let variable = Variable(1_083_995);
    let logical = KernelTerm::variable(KernelType::Bool, variable);
    let raw = KernelTerm::variable(KernelType::Program(ProgramType::Bool), variable);
    let literal = KernelTerm::boolean_literal(true);
    let guard = OldMachineTerm::BoolCast {
        to: MachineIntegerType::UInt8,
        value: StoredConditionTerm::variable(variable),
    };
    let raw_word = OldMachineTerm::var(variable);
    let matched = OldMachineTerm::AlgebraicMatch {
        scrutinee: Box::new(KernelMatch::test_scrutinee(Vec::new())),
        arms: vec![AlgebraicBitvectorMatchArm {
            variant: "Arm".into(),
            bindings: Vec::new(),
            body: raw_word.clone(),
            binding_names: Default::default(),
        }],
    };
    let raw_match = KernelTermImport::default().boolean_word_match(&matched);
    let ProgramValue::Bool(one) = ProgramValue::bool_constant(true) else {
        unreachable!();
    };
    let ProgramValue::Bool(zero) = ProgramValue::bool_constant(false) else {
        unreachable!();
    };
    let mut points = RecordedStates::new();
    for (index, (root, written)) in [
        (&logical, &guard),
        (&raw, &raw_word),
        (&literal, one.old_form()),
        (&raw_match, &matched),
    ]
    .into_iter()
    .enumerate()
    {
        points
            .record_retained_call_result(index, Some(ExecutionValue::Shared(root.clone()).into()));
        assert_eq!(
            points.call_result_naming_integer(MachineOperandView::Old(written)),
            Some(CodeRegionRef::Region(index))
        );
        assert!(!root.has_cached_native_argument());
    }
    assert!(
        points
            .call_result_naming_integer(MachineOperandView::Old(zero.old_form()))
            .is_none()
    );
}

#[test]
fn recorded_algebraic_call_names_keep_the_selected_read_without_export() {
    use crate::kernel::{
        AlgebraicTerm, AlgebraicTermNode, ExecutionValue, KernelMatch, KernelTerm,
        KernelTermExport, KernelTermNode, PureFunctionArgument, SpecExpression, SpecPoint,
    };
    let _session = crate::kernel::VerificationSession::enter();
    let address = Address::new(
        AddressBase::Concrete("recorded_algebraic_read".into()),
        AddressOffset::constant(0),
    );
    let entry = ExecutionState::new()
        .with_memory(SymbolicMemory::new().with_block("recorded_algebraic_read", 4));
    let current = entry.clone().begin_function_entry_memory();
    assert_eq!(entry.memory(), current.memory());
    assert_ne!(entry.program_point_id(), current.program_point_id());
    let ty = KernelMatch::test_scrutinee(Vec::new()).algebraic_type;
    let name = "algebraic_read_result";
    let expression = SpecExpression::MemoryLoad {
        point: SpecPoint::Current,
        pointer: Box::new(SpecExpression::value(ProgramValue::typed_pointer(
            address.clone(),
            ProgramType::Int32Pointer,
        ))),
        value_type: ProgramType::Int32,
        exact: true,
    };
    let captured = |state: &ExecutionState| {
        let (value, _) = crate::kernel::evaluate_checked_resource_value(
            state,
            &expression,
            None,
            &PureFactContext::new(),
        )
        .expect("a checked scalar read");
        let read = value.shared().expect("a retained scalar read").clone();
        let KernelTermNode::MemoryLoad { point, kind, .. } = read.node() else {
            panic!("a selected memory load");
        };
        let result =
            KernelTerm::algebraic_call(ty.clone(), name.into(), vec![(read.clone(), None)]);
        let written = AlgebraicTerm {
            algebraic_type: ty.clone(),
            node: AlgebraicTermNode::PureFunctionApplication {
                name: name.into(),
                arguments: vec![PureFunctionArgument::Value(crate::kernel::int32(
                    OldMachineTerm::read_named(point.clone(), address.clone(), *kind),
                ))],
            },
        };
        (read, result, written)
    };
    let (earlier_read, earlier_result, earlier) = captured(&entry);
    let (later_read, later_result, later) = captured(&current);
    assert_ne!(earlier, later);
    let exports = KernelTermExport::algebraic_export_count();
    let region = Some(CodeRegionRef::Region(0));

    for value in [
        ExecutionValue::Shared(earlier_result.clone()),
        ProgramValue::Parameter(Box::new(earlier.clone())).into(),
    ] {
        let mut recorded = RecordedStates::new();
        recorded.record_retained_call_result(0, Some(value.into()));
        assert_eq!(recorded.call_result_naming_algebraic(&earlier), region);
        assert_eq!(recorded.call_result_naming_algebraic(&later), None);

        let mut branch = recorded.clone();
        branch.record_retained_call_result(
            0,
            Some(ExecutionValue::Shared(later_result.clone()).into()),
        );
        assert_eq!(branch.call_result_naming_algebraic(&earlier), None);
        assert_eq!(branch.call_result_naming_algebraic(&later), region);
        assert_eq!(recorded.call_result_naming_algebraic(&earlier), region);
    }
    assert_eq!(KernelTermExport::algebraic_export_count(), exports);
    for root in [earlier_read, later_read, earlier_result, later_result] {
        assert!(!root.has_cached_native_argument());
    }
}

#[test]
fn recorded_machine_names_keep_the_selected_call_and_read_event_without_export() {
    use crate::kernel::{
        ExecutionValue, KernelTerm, KernelTermExport, KernelType, MachineBinaryOp,
    };
    let _session = crate::kernel::VerificationSession::enter();
    let [a, b] = [Variable(996955), Variable(996956)];
    let root = KernelTerm::machine_binary_shared(
        MachineIntegerType::Int32,
        MachineBinaryOp::Add,
        [a, b].map(|v| KernelTerm::variable(KernelType::Program(ProgramType::Int32), v)),
    );
    let written = OldMachineTerm::written_binary(
        MachineIntegerType::Int32,
        MachineBinaryOp::Add,
        OldMachineTerm::var(a),
        OldMachineTerm::var(b),
    );
    let value = ExecutionValue::Shared(root.clone());
    let exports = KernelTermExport::machine_export_count();
    let mut recorded = RecordedStates::new();
    for index in [5, 2] {
        recorded.record_retained_call_result(index, Some(value.clone().into()));
        recorded.record_read_retained_event_values(index, std::iter::once(value.clone()));
    }
    let expected_event = recorded.read_event_region(5, 0);
    assert_eq!(
        recorded.read_event_naming_scalar(crate::kernel::MachineOperandView::Old(&written)),
        Some(expected_event.clone())
    );
    assert_eq!(
        recorded.read_event_naming_value(&crate::kernel::int32(written.clone())),
        Some(expected_event.clone())
    );
    assert_eq!(
        recorded
            .region_result_value(&expected_event)
            .unwrap()
            .root(),
        Some(&root)
    );
    assert_eq!(
        recorded.call_result_naming_integer(crate::kernel::MachineOperandView::Old(&written)),
        Some(CodeRegionRef::Region(2))
    );
    let mut branch = recorded.clone();
    branch.record_retained_call_result(2, None);
    branch.record_read_event_values(5, std::iter::empty());
    assert_eq!(
        branch.call_result_naming_integer(crate::kernel::MachineOperandView::Old(&written)),
        Some(CodeRegionRef::Region(5))
    );
    assert_eq!(
        branch.read_event_naming_scalar(crate::kernel::MachineOperandView::Old(&written)),
        Some(branch.read_event_region(2, 0))
    );
    assert_eq!(
        recorded.call_result_naming_integer(crate::kernel::MachineOperandView::Old(&written)),
        Some(CodeRegionRef::Region(2))
    );
    assert_eq!(
        recorded.read_event_naming_scalar(crate::kernel::MachineOperandView::Old(&written)),
        Some(expected_event)
    );
    assert!(!root.has_cached_native_argument());
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}

#[test]
fn integer_observations_of_pointer_words_round_trip_under_a_mask() {
    let _session = crate::kernel::VerificationSession::enter();
    let state = ExecutionState::new().with_local(
        "target",
        ProgramValue::typed_pointer(
            Address::symbolic(Variable(999_964)),
            ProgramType::UInt64Pointer,
        ),
    );
    for (text, integer_comparison) in [
        (
            "(address(target) & 18446744073709551612u64) as uint64 == address(target)",
            false,
        ),
        (
            "to_integer(address(target) & 18446744073709551612u64) == to_integer(address(target))",
            false,
        ),
    ] {
        let file = parser::parse(&format!(
            "theorem probe() {{ requires {text}; ensures true; }}"
        ))
        .unwrap();
        let Requirement::Proposition(written) = &file.theorem_definitions()[0].requires()[0] else {
            panic!("word comparison");
        };
        let original = relower_written_proposition(written, &state).unwrap();
        assert_eq!(
            original.written_integer_comparison().is_some(),
            integer_comparison,
            "{text}"
        );
        let Proposition::ConditionIs(condition, _) = &original else {
            panic!("expected the retained condition for {text}");
        };
        let root = condition.root().unwrap();
        assert!(!root.has_cached_native_argument());
        let raised =
            synthesize_surface_proposition(&original, ParameterBinding::default(), &state).unwrap();
        assert!(!root.has_cached_native_argument());
        assert_eq!(
            relower_written_proposition(&raised, &state).unwrap(),
            original,
            "{raised:?}"
        );
    }
}

/// Lowering keeps a comparison of two identical or literal machine words,
/// `address(p) + 3u64 == address(p) + 3u64`, rather than deciding it;
/// checking decides it. A comparison its operands' type range decides,
/// `0u64 <= w`, keeps its established decision.
#[test]
fn identical_word_comparisons_keep_their_comparison_through_lowering() {
    let _session = crate::kernel::VerificationSession::enter();
    let pointer = crate::kernel::Pointer::new(
        Address::symbolic(Variable(999_962)),
        ProgramType::Int32Pointer,
    );
    let state = ExecutionState::new()
        .with_local("p", ProgramValue::Pointer(pointer))
        .with_local(
            "w",
            crate::kernel::test_terms::uint64_variable_value(999_961),
        );
    let lower = |text: &str| {
        let file = parser::parse(&format!(
            "theorem probe() {{ requires {text}; ensures true; }}"
        ))
        .unwrap();
        let Requirement::Proposition(written) = &file.theorem_definitions()[0].requires()[0] else {
            panic!("requirement")
        };
        relower_written_proposition(written, &state).unwrap()
    };
    let Proposition::ConditionIs(condition, true) = lower("address(p) + 3u64 == address(p) + 3u64")
    else {
        panic!("a held comparison")
    };
    let (_, CompareRelation::Equal, [left, right]) = condition
        .written_comparison_operands()
        .expect("written word equality")
    else {
        panic!("expected equality: {condition:?}")
    };
    assert_eq!(left, right);
    assert_eq!(
        PureFactContext::new().decide_boolean_operand(condition.producer_view()),
        Some(true)
    );
    let Proposition::ConditionIs(range, true) = lower("0u64 <= w") else {
        panic!("a held comparison")
    };
    assert!(range.producer_view().constant() == Some(true), "{range:?}");
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 2.1s in the parallel gate"]
fn pure_machine_conditional_operands_round_trip_after_rewrite() {
    use MachineIntegerType as T;
    for (format, spelling) in [
        (T::Int32, "int32"),
        (T::UInt32, "uint32"),
        (T::Int64, "int64"),
        (T::UInt64, "uint64"),
    ] {
        let mut fixture = ConditionalRoundTrip::new(format, spelling);
        fixture.state = fixture.state.with_local(
            "inner",
            ProgramValue::of_stored_bool(crate::kernel::StoredConditionTerm::variable(Variable(
                999712,
            ))),
        );
        for replacement in [
            "y",
            "if inner { y } else { z }",
            "if y < z { y } else { z }",
        ] {
            let equality = fixture.lower(&format!("x == ({replacement})"));
            for (guards, arm) in [
                (&["flag", "not flag"][..], "x"),
                (&["x < y", "y <= x", "x == y", "y != x"][..], "z"),
            ] {
                for guard in guards {
                    for reverse in [false, true] {
                        let original = fixture.goal(guard, reverse, arm);
                        fixture.check(&original, &equality, guard, reverse);
                    }
                }
            }
        }
    }
}

#[test]
fn exact_rewrite_keeps_equal_scalar_conditional_arms_through_lowering() {
    use crate::kernel::proof::PureFactStore;
    let fixture = ConditionalRoundTrip::new(MachineIntegerType::Int32, "int32");
    let equality = fixture.lower("to_integer(y) + 1 == to_integer(z) + 1");
    for written in [
        "to_integer(if flag { to_int32(to_integer(y) + 1) } else { to_int32(to_integer(z) + 1) }) + 1 <= 100",
        "(if flag { if to_integer(y) + 1 < 0 { true } else { false } } else { if to_integer(z) + 1 < 0 { true } else { false } }) == true",
    ] {
        let original = fixture.lower(written);
        let proof = PureFactStore::from_ordered(std::slice::from_ref(&equality))
            .check_equality_rewrite(&original, &equality)
            .unwrap();
        let expected = proof.proposition();
        assert_ne!(expected, &original);
        let raised =
            synthesize_surface_proposition(expected, ParameterBinding::default(), &fixture.state)
                .unwrap();
        let text = crate::surface::printing::source_click_proposition(&raised);
        assert!(text.contains("if flag"), "{text}");
        assert_eq!(
            relower_written_proposition(&raised, &fixture.state).unwrap(),
            *expected,
            "{text}"
        );
        assert_eq!(fixture.lower(&text), *expected, "{text}");
    }
}

#[test]
fn comparisons_of_conditionals_with_integer_conversions_round_trip_after_rewrite() {
    use MachineIntegerType as T;
    for (format, spelling) in [
        (T::Int32, "int32"),
        (T::UInt32, "uint32"),
        (T::Int64, "int64"),
        (T::UInt64, "uint64"),
    ] {
        let fixture = ConditionalRoundTrip::new(format, spelling);
        let equality = fixture.lower("to_integer(y) + 1 == to_integer(z) + 1");
        let conditional = format!(
            "to_integer(if flag {{ to_{spelling}(to_integer(y) + 1) }} else {{ to_{spelling}(to_integer(z) + 1) }})"
        );
        let mut comparisons = vec![(format!("{conditional} <= 100"), false)];
        if format == T::Int32 {
            comparisons.push((format!("100 < {conditional}"), true));
            comparisons.push((format!("{conditional} == to_integer(x)"), false));
            comparisons.push((
                format!("{conditional} == to_integer(to_int32(to_integer(x) + 1))"),
                false,
            ));
        }
        if format == T::UInt64 {
            comparisons.push((format!("{conditional} == 18446744073709551615"), false));
        }
        for (written, reverse) in comparisons {
            let original = fixture.lower(&written);
            assert!(
                matches!(original.machine_comparison_kind(), Some((_, _, true))),
                "{written}: {original:?}"
            );
            fixture.check(&original, &equality, "flag", reverse);
        }
    }
}

#[test]
fn reflexive_boolean_comparisons_round_trip_after_exact_rewrite() {
    use crate::kernel::proof::PureFactStore;
    let fixture = ConditionalRoundTrip::new(MachineIntegerType::Int32, "int32");
    let equality = fixture.lower("to_integer(y) + 1 == to_integer(z) + 1");
    let facts = PureFactStore::from_ordered(std::slice::from_ref(&equality));
    let left = "(if to_integer(y) + 1 < 0 { true } else { false })";
    let right = "(if to_integer(z) + 1 < 0 { true } else { false })";
    for (operator, truth) in [("==", true), ("!=", false)] {
        let original = fixture.lower(&format!("{left} {operator} {right}"));
        let proof = facts.check_equality_rewrite(&original, &equality).unwrap();
        let expected = proof.proposition();
        let Proposition::ConditionIs(condition, polarity) = expected else {
            panic!("expected a Boolean comparison, got {expected:?}");
        };
        let [left, right] = condition.operand_view().equality().unwrap();
        assert!(left.syntax_equal(right));
        assert_eq!(*polarity, truth);
        assert_eq!(
            PureFactContext::new().decide_boolean_operand(condition.operand_view()),
            Some(true)
        );
        let direct = fixture.lower(&format!("flag {operator} flag"));
        assert!(matches!(
            &direct,
            Proposition::ConditionIs(condition, polarity)
                if *polarity == truth && condition.operand_view().equality().is_some_and(|[left, right]| left.syntax_equal(right))
        ));
        let raised =
            synthesize_surface_proposition(expected, ParameterBinding::default(), &fixture.state)
                .unwrap();
        let text = crate::surface::printing::source_click_proposition(&raised);
        assert_eq!(
            relower_written_proposition(&raised, &fixture.state).unwrap(),
            *expected,
            "{text}"
        );
        assert_eq!(fixture.lower(&text), *expected, "{text}");
    }
}

#[test]
fn literal_float_comparisons_preserve_ieee_truth_and_round_trip() {
    use crate::kernel::{ComparisonOperator as C, KernelFloatType as F};
    let fixture = ConditionalRoundTrip::new(MachineIntegerType::Int32, "int32");
    for (format, width, negative_zero, nan, negative_one, one) in [
        (
            F::Float32,
            32,
            0x80000000,
            0x7fc00123,
            0xbf800000,
            0x3f800000,
        ),
        (
            F::Float64,
            64,
            0x8000000000000000,
            0x7ff8000000000123,
            0xbff0000000000000,
            0x3ff0000000000000,
        ),
    ] {
        let literal = |bits: u64| format!("float{width}_from_bits(0x{bits:x}u{width})");
        for (left, operator, right, token, truth) in [
            (negative_zero, C::Equal, 0, None, true),
            (nan, C::Equal, nan, None, false),
            (nan, C::LessEqual, one, Some("<="), false),
            (negative_one, C::LessThan, one, Some("<"), true),
            (one, C::GreaterThan, 0, Some(">"), true),
            (negative_zero, C::GreaterEqual, 0, Some(">="), true),
        ] {
            let written = match token {
                Some(token) => format!("{} {token} {}", literal(left), literal(right)),
                None => format!("ieee_eq({}, {})", literal(left), literal(right)),
            };
            let Proposition::ConditionIs(condition, true) = fixture.lower(&written) else {
                panic!("expected a comparison: {written}");
            };
            let (actual_format, actual_operator, operands) =
                condition.operand_view().float_comparison().expect(&written);
            assert_eq!(actual_format, format, "{written}");
            assert_eq!(actual_operator, operator, "{written}");
            assert_eq!(
                operands.map(|operand| operand.literal_bits()),
                [Some(left), Some(right)],
                "{written}"
            );
            assert_eq!(
                PureFactContext::new().decide_boolean_operand(condition.operand_view()),
                Some(truth),
                "{written}"
            );
            for polarity in [true, false] {
                let expected = Proposition::condition_is(condition.clone(), polarity);
                let raised = synthesize_surface_proposition(
                    &expected,
                    ParameterBinding::default(),
                    &fixture.state,
                )
                .unwrap();
                let text = crate::surface::printing::source_click_proposition(&raised);
                assert_eq!(
                    relower_written_proposition(&raised, &fixture.state).unwrap(),
                    expected,
                    "{text}"
                );
                assert_eq!(fixture.lower(&text), expected, "{text}");
            }
        }
    }
}

#[test]
fn integer_match_on_written_constructor_round_trips() {
    let _session = crate::kernel::VerificationSession::enter();
    let state = ExecutionState::new();
    let declarations = "spec enum Choice { Empty, Full(Integer) }";
    let written = "(match Choice::Full(7) { Choice::Empty => 0, Choice::Full(n) => n + 1 }) == 8";
    let parse = |text: &str| {
        parser::parse(&format!(
            "{declarations} theorem probe() {{ requires {text}; ensures true; }}"
        ))
        .unwrap()
    };
    let file = parse(written);
    let functions = ClickFunctionEnvironment::with_algebraic_types(
        file.click_function_definitions(),
        file.algebraic_type_definitions(),
    );
    let lower = |proposition: &SyntaxProposition| {
        crate::surface::proof::fixed_state_proofs::lower_fixed_state_proposition_retaining_requirements(
            proposition,
            &PureFactContext::new(),
            ContractEnvironment::new(&ProgramValueBindings::new(), &BTreeMap::new()),
            FixedStateFrame::new(&state, &state, None, &RecordedStates::new()),
            SpecDefinitions::new(&PredicateEnvironment::new(&[]), &functions),
            FixedStateLoweringOptions::default(),
        )
        .unwrap()
        .0
    };
    let Requirement::Proposition(proposition) = &file.theorem_definitions()[0].requires()[0] else {
        panic!("expected a proposition");
    };
    let original = lower(proposition);
    assert!(matches!(
        original.written_integer_comparison(),
        Some((crate::kernel::IntegerComparisonOperator::Equal, [left, _], true))
            if matches!(left.as_ref(), crate::kernel::IntegerTerm::AlgebraicMatch { .. })
    ));
    let raised =
        synthesize_surface_proposition(&original, ParameterBinding::default(), &state).unwrap();
    let text = crate::surface::printing::source_click_proposition(&raised);
    assert!(text.contains("match Choice::Full"), "{text}");
    assert!(
        crate::kernel::proof::propositions_are_alpha_equal(&lower(&raised), &original),
        "{text}"
    );
    let reparsed = parse(&text);
    let Requirement::Proposition(proposition) = &reparsed.theorem_definitions()[0].requires()[0]
    else {
        panic!("expected a proposition: {text}");
    };
    assert!(
        crate::kernel::proof::propositions_are_alpha_equal(&lower(proposition), &original),
        "{text}"
    );
}

#[test]
fn literal_integer_conversions_round_trip_after_exact_rewrite() {
    use crate::kernel::proof::PureFactStore;
    let fixture = ConditionalRoundTrip::new(MachineIntegerType::Int32, "int32");
    for (conversion, literal, incremented) in [
        ("to_int32", "7", "8"),
        ("to_uint32", "4294967295", "4294967296"),
        ("to_uint64", "18446744073709551615", "18446744073709551616"),
    ] {
        let input = "to_integer(y) + 1";
        let equality = fixture.lower(&format!("{input} == {literal}"));
        let original = fixture.lower(&format!(
            "to_integer({conversion}({input})) + 1 == {incremented}"
        ));
        let proof = PureFactStore::from_ordered(std::slice::from_ref(&equality))
            .check_equality_rewrite(&original, &equality)
            .unwrap();
        let expected = proof.proposition();
        let written = format!("to_integer({conversion}({literal})) + 1 == {incremented}");
        assert_eq!(fixture.lower(&written), *expected, "{written}");
        assert!(
            crate::kernel::proof::fact_reasoning::computes_leaf(expected),
            "{written}"
        );
        let raised =
            synthesize_surface_proposition(expected, ParameterBinding::default(), &fixture.state)
                .unwrap();
        let text = crate::surface::printing::source_click_proposition(&raised);
        assert!(text.contains(conversion), "{text}");
        assert_eq!(
            relower_written_proposition(&raised, &fixture.state).unwrap(),
            *expected,
            "{text}"
        );
        assert_eq!(fixture.lower(&text), *expected, "{text}");
    }
}

#[test]
fn an_abstract_local_read_raises_at_its_defining_point() {
    use crate::kernel::{
        AggregateDeclarationKind, AggregateLayout, AlgebraicTerm, AlgebraicTermNode,
        KernelTermImport, TypeParameterName,
    };
    let _session = crate::kernel::VerificationSession::enter();
    let ty = TypeParameterName::intern("AbstractLocalRaise");
    let declare = crate::kernel::prove_execution_statement_execution(
        ExecutionState::new(),
        crate::kernel::ProgramStatement::DeclareAggregate {
            name: "item".into(),
            layout: AggregateLayout::holding_value(ProgramType::Parameter(ty)),
            kind: AggregateDeclarationKind::Local,
            declared_class: None,
        },
    )
    .unwrap();
    let Proposition::ProgramStatementVerifies {
        outcome: crate::kernel::StatementOutcome::Normal(state),
        ..
    } = declare.proposition()
    else {
        panic!("declared local object");
    };
    let (_, pointer) = state.locals().held_value_local("item").unwrap();
    let store = |state: &ExecutionState, variable| {
        state.clone().with_memory(state.memory().clone().store(
            pointer.clone(),
            ProgramValue::Parameter(Box::new(AlgebraicTerm {
                algebraic_type: ty.algebraic_type(),
                node: AlgebraicTermNode::Variable(Variable(variable)),
            })),
        ))
    };
    let earlier = store(state, 1008301);
    let current = store(&earlier, 1008302);
    let ProgramValue::Parameter(value) = earlier.held_local_value("item").unwrap() else {
        panic!("abstract local");
    };
    let root = KernelTermImport::default().algebraic(&value);
    let raise = |state: &ExecutionState| {
        raise_kernel_term(&root, ParameterBinding::default(), state, &BTreeMap::new())
    };
    let variable = SyntaxTerm::ProgramExpression(ProgramExpression::Variable("item".into()));
    assert_eq!(raise(&earlier), Some(variable.clone()));
    assert_eq!(raise(&current), None);

    let selector = ProgramPointSelector::test_entry("before_write".into());
    let mut points = RecordedStates::new();
    points.insert(selector.clone(), earlier);
    let _points = SynthesisRecordedPointsScope::enter(&points);
    assert_eq!(
        raise(&current),
        Some(SyntaxTerm::At {
            selector,
            expression: Box::new(variable)
        })
    );
}

#[test]
fn predicate_arguments_raise_the_selected_word_and_refuse_it_as_an_array_pointer() {
    use crate::kernel::{ExecutionValue, KernelTerm, KernelTermExport, KernelType};
    let _session = crate::kernel::VerificationSession::enter();
    let state = ExecutionState::new();
    let operand = KernelTerm::fixture_call(
        KernelType::Program(ProgramType::UInt32),
        "selected_arg".into(),
        vec![],
    );
    let argument = Term::ProgramValue(ExecutionValue::Shared(operand.clone()).into());
    let predicate = |arguments| Proposition::Predicate {
        name: "accepts".into(),
        arguments,
    };
    let exports = KernelTermExport::machine_export_count();
    let surface = synthesize_surface_proposition(
        &predicate(vec![argument.clone()]),
        ParameterBinding::default(),
        &state,
    )
    .unwrap();
    assert_eq!(
        crate::surface::printing::source_click_proposition(&surface),
        "accepts(selected_arg())"
    );
    let malformed = predicate(vec![Term::ArrayReadPoint(state.program_point()), argument]);
    assert!(
        synthesize_surface_proposition(&malformed, ParameterBinding::default(), &state).is_none()
    );
    assert_eq!(KernelTermExport::machine_export_count(), exports);
    assert!(!operand.has_cached_native_argument());
}

#[test]
fn declared_predicate_array_raises_and_lowers_its_entry_point() {
    let _session = crate::kernel::VerificationSession::enter();
    let address = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(0));
    let entry = ExecutionState::new()
        .with_local(
            "p",
            ProgramValue::typed_pointer(address.clone(), ProgramType::Int32Pointer),
        )
        .begin_function_entry_memory();
    let post = entry.clone().with_memory(entry.memory().clone().store(
        address.clone(),
        crate::kernel::test_terms::int32_literal_value(9),
    ));
    let entry_view = entry.clone().with_materialized_memory_at_current_point(
        entry.memory().clone().materialize_cell_at(
            address,
            ProgramType::Int32,
            &entry.program_point(),
        ),
    );
    assert_eq!(
        entry_view.observation_point_id(),
        entry.observation_point_id()
    );
    assert_ne!(
        entry_view.program_point().seen_memory().arena_id(),
        entry.program_point().seen_memory().arena_id()
    );
    let file = crate::surface::parse(
        "predicate first_is(p: int32[], value: int32) { p[0] == value }
         theorem probe(p: int32*) { requires first_is(old(p), 7); ensures true; }",
    )
    .unwrap();
    let Requirement::Proposition(written) = &file.theorem_definitions()[0].requires()[0] else {
        panic!("predicate premise");
    };
    let points = RecordedStates::new();
    let predicates = PredicateEnvironment::new(file.predicate_definitions());
    let functions = ClickFunctionEnvironment::new(&[]);
    let lower = |surface: &SyntaxProposition, entry: &ExecutionState| {
        crate::surface::proof::fixed_state_proofs::lower_fixed_state_proposition_retaining_requirements(
            surface,
            &PureFactContext::new(),
            ContractEnvironment::new(&ProgramValueBindings::new(), &BTreeMap::new()),
            FixedStateFrame::new(entry, &post, None, &points),
            SpecDefinitions::new(&predicates, &functions),
            FixedStateLoweringOptions::default(),
        )
        .map(|(proposition, _, _, _)| proposition)
    };
    let original = lower(written, &entry).unwrap();
    let Proposition::Predicate { arguments, .. } = &original else {
        panic!("declared predicate");
    };
    assert!(matches!(
        arguments.get(1),
        Some(Term::ArrayReadPoint(point))
            if point.read_version_id() == entry.observation_point_id()
    ));
    let raised = synthesize_surface_proposition_at_entry_and_post(
        &original,
        ParameterBinding::default(),
        &entry_view,
        &post,
    )
    .expect("the indexed array argument has a spelling");
    assert!(
        matches!(&raised, SyntaxProposition::PredicateCall { arguments, .. }
        if matches!(arguments.first(), Some(SyntaxTerm::Old(_))))
    );
    assert_eq!(lower(&raised, &entry_view), Ok(original));
}

#[test]
fn declared_predicate_array_raises_at_its_write_point() {
    let _session = crate::kernel::VerificationSession::enter();
    let address = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(0));
    let entry = ExecutionState::new()
        .with_local(
            "p",
            ProgramValue::typed_pointer(address.clone(), ProgramType::Int32Pointer),
        )
        .begin_function_entry_memory();
    let write = |state: &ExecutionState| {
        state.clone().with_memory(state.memory().clone().store(
            address.clone(),
            crate::kernel::test_terms::int32_literal_value(7),
        ))
    };
    let first = write(&entry);
    let second = write(&first);
    assert_eq!(first.memory(), second.memory());

    let file = crate::surface::parse(
        "predicate first_is(p: int32[], value: int32) { p[0] == value }
         theorem probe(p: int32*) { requires first_is(p, 7); ensures true; }",
    )
    .unwrap();
    let Requirement::Proposition(written) = &file.theorem_definitions()[0].requires()[0] else {
        panic!("predicate premise");
    };
    let selector = ProgramPointSelector::test_entry("first".into());
    let mut points = RecordedStates::new();
    points.insert(selector.clone(), first.clone());
    let predicates = PredicateEnvironment::new(file.predicate_definitions());
    let functions = ClickFunctionEnvironment::new(&[]);
    let lower = |surface: &SyntaxProposition, current: &ExecutionState| {
        crate::surface::proof::fixed_state_proofs::lower_fixed_state_proposition_retaining_requirements(
            surface,
            &PureFactContext::new(),
            ContractEnvironment::new(&ProgramValueBindings::new(), &BTreeMap::new()),
            FixedStateFrame::new(&entry, current, None, &points),
            SpecDefinitions::new(&predicates, &functions),
            FixedStateLoweringOptions::default(),
        )
        .map(|(proposition, _, _, _)| proposition)
    };
    let original = lower(written, &first).unwrap();
    let Proposition::Predicate { arguments, .. } = &original else {
        panic!("declared predicate");
    };
    assert!(matches!(
        arguments.get(1),
        Some(Term::ArrayReadPoint(point))
            if point.read_version_id() == first.observation_point_id()
    ));
    assert_ne!(lower(written, &second).unwrap(), original);

    let _points = SynthesisRecordedPointsScope::enter(&points);
    let raised = synthesize_surface_proposition(&original, ParameterBinding::default(), &second)
        .expect("the array reference retains its write point");
    assert!(
        matches!(&raised, SyntaxProposition::PredicateCall { arguments, .. }
        if matches!(arguments.first(), Some(SyntaxTerm::At { selector: at, .. }) if at == &selector))
    );
    assert_eq!(lower(&raised, &second), Ok(original));
}

#[test]
fn fixed_width_opaque_field_observation_round_trips_its_store_point() {
    use crate::kernel::{AlgebraicTerm, AlgebraicTermNode, ExpressionOutcome, TypeParameterName};

    let _session = crate::kernel::VerificationSession::enter();
    let parameter = TypeParameterName::of(&crate::surface::generics::primitive_instance_type(
        "Vec",
        &[crate::kernel::AlgebraicValueType::Program(
            ProgramType::UInt32,
        )],
    ));
    let ty = ProgramType::Parameter(parameter);
    let block = local_read_test_address("record");
    let field = block.offset_by_bytes(8);
    let pointer =
        ProgramValue::typed_pointer(field.clone(), ProgramType::ParameterPointer(parameter));
    let parameters = [crate::languages::interface::ImportedParameter::new(
        InterfaceType::ParameterPointer(parameter),
        "p".into(),
        None,
    )];
    let arguments = [ProgramExpression::value(pointer.clone())];
    let state = ExecutionState::new()
        .with_memory(SymbolicMemory::new().with_block(block.base.clone(), 16))
        .with_local("p", pointer);
    let opaque = |parameter: TypeParameterName, id| {
        ProgramValue::Parameter(Box::new(AlgebraicTerm {
            algebraic_type: parameter.algebraic_type(),
            node: AlgebraicTermNode::Variable(Variable(id)),
        }))
    };
    let store = |state: &ExecutionState, address: &Address, value| {
        state
            .clone()
            .with_memory(state.memory().clone().store(address.clone(), value))
    };
    let first = store(&state, &field, opaque(parameter, 1008403));
    let observe = |state: &ExecutionState| {
        let memory =
            SymbolicMemory::new().materialize_cell_at(field.clone(), ty, &state.program_point());
        let ExpressionOutcome::Value(ProgramValue::Parameter(term)) = memory.load(&field) else {
            panic!("expected a named opaque resource cell");
        };
        term
    };
    let first_read = observe(&first);
    assert!(
        matches!(&first_read.node, AlgebraicTermNode::MemoryLoad { point, .. }
        if point.read_version_id() == first.program_point_id())
    );

    let mut current = first.clone();
    let mut samples = Vec::new();
    for count in [4, 16, 64, 256] {
        for value in 0..count {
            current = local_read_test_store(&current, &block, ProgramType::Int32, value);
        }
        let ((version, read), work) = crate::instrumentation::measure_deterministic_work(|| {
            (
                current.program_point().ordinary_typed_version(&field, ty),
                observe(&current),
            )
        });
        assert_eq!(
            version.and_then(|point| point.read_version_id()),
            first.program_point_id()
        );
        assert_eq!(read, first_read);
        samples.push(work);
    }
    assert!(
        samples.iter().all(|&work| work <= samples[0] + 8),
        "{samples:?}"
    );

    let second = store(&current, &field, opaque(parameter, 1008404));
    let second_read = observe(&second);
    assert!(
        matches!(&second_read.node, AlgebraicTermNode::MemoryLoad { point, .. }
        if point.read_version_id() == second.program_point_id())
    );
    assert_ne!(first_read, second_read);

    let goal = Proposition::Equal(
        Term::Algebraic((*first_read).into()),
        Term::Algebraic((*second_read).into()),
    );
    let selector = ProgramPointSelector::test_entry("before".into());
    let mut points = RecordedStates::new();
    points.insert(selector.clone(), first);
    let _points = SynthesisRecordedPointsScope::enter(&points);
    let raised = synthesize_surface_proposition(
        &goal,
        ParameterBinding::new(&parameters, &arguments),
        &second,
    )
    .expect("the indexed field reads have a Click spelling");
    assert!(matches!(&raised, SyntaxProposition::Comparison { left, .. }
        if matches!(left, SyntaxTerm::At { selector: point, .. } if *point == selector)));
    assert_eq!(
        relower_written_proposition_with_states(&raised, &state, &second, &points),
        Ok(goal),
    );

    let generic = TypeParameterName::intern("UnknownOpaqueField");
    assert!(generic.has_abstract_size());
    let unknown_overlap = store(&second, &block, opaque(generic, 1008405));
    assert!(
        unknown_overlap
            .program_point()
            .ordinary_typed_version(&field, ty)
            .is_none()
    );
}

#[test]
fn generic_parameter_cell_raises_and_lowers_its_entry_version() {
    use crate::kernel::{AlgebraicTermNode, TypeParameterName};

    let _session = crate::kernel::VerificationSession::enter();
    let ty = TypeParameterName::intern("GenericEntryRead");
    let address = |id| {
        Address::new(
            AddressBase::ExternalArgument,
            AddressOffset::variable(Variable(id)),
        )
    };
    let left = address(1008401);
    let right = address(1008402);
    let argument =
        |address| ProgramValue::typed_pointer(address, ProgramType::ParameterPointer(ty));
    let parameters = ["p", "q"].map(|name| {
        crate::languages::interface::ImportedParameter::new(
            InterfaceType::ParameterPointer(ty),
            name.into(),
            None,
        )
    });
    let arguments =
        [left.clone(), right.clone()].map(|address| ProgramExpression::value(argument(address)));
    let entry = ExecutionState::new()
        .with_local("p", argument(left.clone()))
        .with_local("q", argument(right))
        .begin_function_entry_memory();
    let post = entry.clone().with_memory(
        entry
            .memory()
            .clone()
            .store(left, crate::kernel::test_terms::int32_literal_value(9)),
    );
    let file = crate::surface::parse(
        "theorem probe<GenericEntryRead>(p: GenericEntryRead*, q: GenericEntryRead*) {
             requires old(*p) == old(*q);
             ensures true;
         }",
    )
    .unwrap();
    let Requirement::Proposition(written) = &file.theorem_definitions()[0].requires()[0] else {
        panic!("generic read premise");
    };
    let points = RecordedStates::new();
    let predicates = PredicateEnvironment::new(&[]);
    let functions = ClickFunctionEnvironment::new(&[]);
    let lower = |surface: &SyntaxProposition| {
        crate::surface::proof::fixed_state_proofs::lower_fixed_state_proposition_retaining_requirements(
            surface,
            &PureFactContext::new(),
            ContractEnvironment::new(&ProgramValueBindings::new(), &BTreeMap::new()),
            FixedStateFrame::new(&entry, &post, None, &points),
            SpecDefinitions::new(&predicates, &functions),
            FixedStateLoweringOptions::default(),
        )
        .map(|(proposition, _, _, _)| proposition)
    };
    let original = lower(written).unwrap();
    let Proposition::Equal(
        crate::kernel::Term::Algebraic(left),
        crate::kernel::Term::Algebraic(right),
    ) = &original
    else {
        panic!("generic value equality: {original:?}");
    };
    for term in [left.old_form(), right.old_form()] {
        assert!(matches!(
            &term.node,
            AlgebraicTermNode::MemoryLoad { point, .. }
                if point.read_version_id() == entry.observation_point_id()
        ));
    }
    let raised = synthesize_surface_proposition_at_entry_and_post(
        &original,
        ParameterBinding::new(&parameters, &arguments),
        &entry,
        &post,
    )
    .expect("the generic entry read has a spelling");
    assert_eq!(lower(&raised), Ok(original));
}

/// A definedness fact about one operation whose operand is itself an
/// operation raises to Surface text that lowers back to that same fact.
/// `defined(...)` claims its root operation's domain with its operands taken
/// as values, so `defined((a + b) + c)` is the outer addition's domain alone,
/// as the kernel files it, and not also the inner addition's.
#[test]
fn nested_operand_definedness_round_trips() {
    let format = MachineIntegerType::Int32;
    let a = OldMachineTerm::var(Variable(973_001));
    let b = OldMachineTerm::var(Variable(973_002));
    let c = OldMachineTerm::var(Variable(973_003));
    let state = ExecutionState::new()
        .with_local("a", crate::kernel::int32(a.clone()))
        .with_local("b", crate::kernel::int32(b.clone()))
        .with_local("c", crate::kernel::int32(c.clone()));
    let inner = OldMachineTerm::machine_binary(format, MachineBinaryOp::Add, a, b);
    let range = Proposition::signed_arithmetic_domain(format, MachineBinaryOp::Add, &inner, &c);
    let flat_atom = Proposition::condition_is(
        StoredConditionTerm::written_overflow(
            format,
            OverflowOperation::Add,
            [
                &OldMachineTerm::var(Variable(973_001)),
                &OldMachineTerm::var(Variable(973_002)),
            ]
            .map(crate::kernel::MachineOperandView::Old),
        ),
        false,
    );
    let atom = Proposition::condition_is(
        StoredConditionTerm::written_overflow(
            format,
            OverflowOperation::Add,
            [&inner, &c].map(crate::kernel::MachineOperandView::Old),
        ),
        false,
    );
    // Shallow `defined((a + b) + c)` claims the outer addition's domain
    // alone: the same kernel fact as evaluating that addition owes.
    let spelled = |atom: &Proposition| match synthesize_surface_proposition(
        atom,
        ParameterBinding::default(),
        &state,
    ) {
        Some(SyntaxProposition::Defined { expression }) => expression,
        other => panic!("an overflow atom raises as `defined`: {other:?}"),
    };
    let ab = spelled(&flat_atom);
    let ac = spelled(&Proposition::condition_is(
        StoredConditionTerm::written_overflow(
            format,
            OverflowOperation::Add,
            [
                &OldMachineTerm::var(Variable(973_001)),
                &OldMachineTerm::var(Variable(973_003)),
            ]
            .map(crate::kernel::MachineOperandView::Old),
        ),
        false,
    ));
    let SyntaxTerm::Add(_, c_term) = &ac else {
        panic!("`a + c`: {ac:?}");
    };
    let nested = SyntaxProposition::Defined {
        expression: SyntaxTerm::Add(Box::new(ab), c_term.clone()),
    };
    assert_eq!(
        relower_written_proposition(&nested, &state).as_ref(),
        Ok(&range),
        "shallow `defined(a + b + c)` is the outer addition's domain"
    );
    // Each fact raises to Surface text that lowers to the domain the kernel
    // files for its operation. The overflow atom is the search's private
    // query for that domain; its spelling lowers to the filed range form.
    let flat_range = Proposition::signed_arithmetic_domain(
        format,
        MachineBinaryOp::Add,
        &OldMachineTerm::var(Variable(973_001)),
        &OldMachineTerm::var(Variable(973_002)),
    );
    let mut failures = Vec::new();
    for (name, fact, expected) in [
        ("range", range.clone(), range.clone()),
        ("overflow atom", atom, range),
        ("flat atom", flat_atom, flat_range),
    ] {
        for (polarity, fact, expected) in [
            ("", fact.clone(), expected.clone()),
            (
                "not ",
                Proposition::Not(Box::new(fact)),
                Proposition::Not(Box::new(expected)),
            ),
        ] {
            let Some(raised) =
                synthesize_surface_proposition(&fact, ParameterBinding::default(), &state)
            else {
                failures.push(format!("{polarity}{name}: no spelling"));
                continue;
            };
            let lowered = relower_written_proposition(&raised, &state);
            if lowered.as_ref() != Ok(&expected) {
                failures.push(format!(
                    "{polarity}{name}:\n  raised:   {}\n  lowered:  {lowered:?}\n  expected: {expected:?}",
                    crate::surface::printing::source_click_proposition(&raised),
                ));
            }
            // The printed spelling is what a user or an expansion writes:
            // parsed back as a requirement, it lowers to the same fact.
            let printed = crate::surface::printing::source_click_proposition(&raised);
            let reparsed = match parser::parse(&format!(
                "void probe(int32 a, int32 b, int32 c) {{ requires {printed}; ensures true; }}"
            )) {
                Ok(file) => match file.function_blocks()[0].requires()[0].clone() {
                    Requirement::Proposition(proposition) => proposition,
                    other => panic!("`{printed}` parses as a proposition: {other:?}"),
                },
                Err(error) => {
                    failures.push(format!(
                        "{polarity}{name}: `{printed}` does not parse: {error}"
                    ));
                    continue;
                }
            };
            let relowered = relower_written_proposition(&reparsed, &state);
            if relowered.as_ref() != Ok(&expected) {
                failures.push(format!(
                    "{polarity}{name}:\n  printed:  {printed}\n  lowered:  {relowered:?}\n  expected: {expected:?}",
                ));
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn an_integer_comparison_in_a_boolean_call_argument_round_trips() {
    let fixture = ConditionalRoundTrip::new(MachineIntegerType::Int32, "int32");
    let expected = fixture.lower("to_integer(x) + 1 < to_integer(y)");
    let Proposition::ConditionIs(field, true) = &expected else {
        panic!("expected a positive comparison");
    };
    let word = OldMachineTerm::bool_cast_stored(MachineIntegerType::UInt8, field.clone());
    let facts = std::collections::HashMap::new();
    let mut rewrite = crate::kernel::proof::term_rewrite::TermRewrite::for_conditions(&facts);
    let argument = ProgramValue::from_written_bool(rewrite.bits(&word));
    let application = crate::kernel::SharedPureApplication::intern_fixture(
        "accepts".into(),
        vec![crate::kernel::PureFunctionArgument::Value(argument)],
    );
    let call = crate::kernel::KernelTermImport::for_exact_field_inputs().boolean_call(&application);
    let Some(SyntaxTerm::Call { arguments, .. }) = raise_kernel_term(
        &call,
        ParameterBinding::default(),
        &fixture.state,
        &BTreeMap::new(),
    ) else {
        panic!("expected a Boolean call");
    };
    let [
        SyntaxTerm::If {
            condition,
            then_branch,
            else_branch,
        },
    ] = arguments.as_slice()
    else {
        panic!("expected a Boolean comparison argument");
    };
    assert_eq!(**then_branch, bool_literal(true));
    assert_eq!(**else_branch, bool_literal(false));
    assert_eq!(
        relower_written_proposition(condition, &fixture.state).unwrap(),
        expected
    );
}

#[test]
fn retained_integer_comparison_raises_without_native_output() {
    use crate::kernel::{KernelTermExport, KernelTermNode};
    let fixture = ConditionalRoundTrip::new(MachineIntegerType::Int32, "int32");
    for operator in ["==", "!=", "<", "<=", ">", ">="] {
        let expected = fixture.lower(&format!("to_integer(x) + 1 {operator} to_integer(y)"));
        let Proposition::ConditionIs(condition, _) = &expected else {
            panic!("expected a retained comparison: {operator}");
        };
        let root = condition.root().unwrap();
        assert!(matches!(root.node(), KernelTermNode::IntegerCompare { .. }));
        assert!(!root.has_cached_native_argument());
        let exports = KernelTermExport::integer_export_count();
        let surface =
            synthesize_surface_proposition(&expected, ParameterBinding::default(), &fixture.state)
                .unwrap();
        assert_eq!(KernelTermExport::integer_export_count(), exports);
        assert!(!root.has_cached_native_argument());
        let text = crate::surface::printing::source_click_proposition(&surface);
        assert_eq!(
            relower_written_proposition(&surface, &fixture.state).unwrap(),
            expected,
            "{text}"
        );
        assert_eq!(fixture.lower(&text), expected, "{text}");
    }
}

#[test]
fn guarded_algebraic_matches_on_written_constructors_round_trip() {
    let _session = crate::kernel::VerificationSession::enter();
    let state = ExecutionState::new();
    let written = "(match Input::Hold(true, 7) { Input::Hold(flag, n) =>
        if flag { Box::Value(n) } else { Box::Value(0) } })
        == (match Input::Hold(false, 8) { Input::Hold(flag, n) =>
        if flag { Box::Value(0) } else { Box::Value(n - 1) } })";
    let parse = |text: &str| {
        parser::parse(&format!(
            "spec enum Input {{ Hold(Bool, Integer) }} spec enum Box {{ Value(Integer) }}
             theorem probe() {{ requires {text}; ensures true; }}"
        ))
        .unwrap()
    };
    let file = parse(written);
    let functions = ClickFunctionEnvironment::with_algebraic_types(
        file.click_function_definitions(),
        file.algebraic_type_definitions(),
    );
    let lower = |proposition: &SyntaxProposition| {
        crate::surface::proof::fixed_state_proofs::lower_fixed_state_proposition_retaining_requirements(
            proposition,
            &PureFactContext::new(),
            ContractEnvironment::new(&ProgramValueBindings::new(), &BTreeMap::new()),
            FixedStateFrame::new(&state, &state, None, &RecordedStates::new()),
            SpecDefinitions::new(&PredicateEnvironment::new(&[]), &functions),
            FixedStateLoweringOptions::default(),
        )
        .unwrap()
        .0
    };
    let lower_written = |file: &crate::surface::ClickFile| {
        let Requirement::Proposition(proposition) = &file.theorem_definitions()[0].requires()[0]
        else {
            panic!("expected a proposition");
        };
        lower(proposition)
    };
    let expected = lower_written(&file);
    let Proposition::Equal(Term::Algebraic(left), Term::Algebraic(right)) = &expected else {
        panic!("expected two algebraic operands");
    };
    for operand in [left, right] {
        assert!(matches!(
            operand.root().unwrap().node(),
            crate::kernel::KernelTermNode::Match(_)
        ));
    }
    let surface =
        synthesize_surface_proposition(&expected, ParameterBinding::default(), &state).unwrap();
    let text = crate::surface::printing::source_click_proposition(&surface);
    for actual in [lower(&surface), lower_written(&parse(&text))] {
        assert!(
            crate::kernel::proof::propositions_are_alpha_equal(&expected, &actual),
            "{text}\nlowered: {actual:?}"
        );
    }
}

/// A slice application's count raises as `f(x).len()` of the application
/// that names it (`design/rust-slice-values.md`, step 2b-iii-c-ii), never
/// as an integer application of the same name or any placeholder; the
/// slice itself raises as the application.
#[test]
fn a_slice_application_and_its_count_raise_from_the_application() {
    let _session = crate::kernel::VerificationSession::enter();
    let application = crate::kernel::SharedPureApplication::intern_fixture(
        "bytes_of".into(),
        vec![crate::kernel::PureFunctionArgument::Value(
            crate::kernel::test_terms::int32_literal_value(3),
        )],
    );
    let count = raise_kernel_term(
        &crate::kernel::KernelTerm::application_count(&application),
        ParameterBinding::default(),
        &ExecutionState::new(),
        &BTreeMap::new(),
    );
    let Some(SyntaxTerm::Call { name, arguments }) = count else {
        panic!("a slice application's count raises as a call: {count:?}");
    };
    assert_eq!(name, crate::surface::RUST_SLICE_LEN);
    let [
        SyntaxTerm::Call {
            name: slice,
            arguments: values,
        },
    ] = arguments.as_slice()
    else {
        panic!("`len` reads the application: {arguments:?}");
    };
    assert_eq!(slice, "bytes_of");
    assert_eq!(
        values.as_slice(),
        &[SyntaxTerm::ProgramExpression(ProgramExpression::value(
            crate::kernel::test_terms::int32_literal_value(3),
        ))]
    );
    let value = crate::kernel::pure_slice_application_value(
        &application,
        crate::kernel::SliceElement::UInt8,
        ProgramType::SlicePointer(crate::kernel::SliceElement::UInt8),
    );
    let exports = crate::kernel::KernelTermExport::machine_export_count();
    let raised = slices::raise_slice(
        &value,
        ParameterBinding::default(),
        &ExecutionState::new(),
        &BTreeMap::new(),
    );
    assert_eq!(
        crate::kernel::KernelTermExport::machine_export_count(),
        exports
    );
    assert!(
        matches!(&raised, Some(SyntaxTerm::Call { name, .. }) if name == "bytes_of"),
        "{raised:?}"
    );

    // A different data address shares just the count. Its construction
    // must still select this application's length when named and replayed.
    let slice =
        crate::kernel::Pointer::new(crate::kernel::Address::null(), ProgramType::UInt8Pointer)
            .with_application_count(&application);
    let mut labels = crate::surface::proof_diagnostics::render::MemoryStateLabels::default();
    labels.fallback_slice_name(&slice, Some("before".into()), "buffer".into());
    let text = crate::surface::proof_diagnostics::render::source_stored_value(
        &ProgramValue::Pointer(slice.clone()).into(),
        &mut labels,
    );
    assert!(
        text.contains("from_raw_parts") && text.contains("bytes_of(3)"),
        "{text}"
    );
    let raised = slices::raise_slice(
        &slice,
        ParameterBinding::default(),
        &ExecutionState::new(),
        &BTreeMap::new(),
    );
    assert!(
        matches!(&raised, Some(SyntaxTerm::Call { name, arguments })
        if name == crate::surface::RUST_SLICE_FROM_RAW_PARTS
        && matches!(arguments.get(1), Some(SyntaxTerm::Call { name, arguments })
            if name == crate::surface::RUST_SLICE_LEN
            && matches!(arguments.as_slice(), [SyntaxTerm::Call { name, .. }] if name == "bytes_of"))),
        "{raised:?}"
    );
    assert_eq!(
        crate::kernel::KernelTermExport::machine_export_count(),
        exports
    );
}

#[test]
fn a_slice_parameter_with_a_different_count_producer_does_not_hide_its_arguments() {
    use crate::kernel::{
        KernelTermExport, PureFunctionArgument, SharedMachineIntegerTerm, SharedPureApplication,
        SliceElement,
    };
    let _session = crate::kernel::VerificationSession::enter();
    let word = OldMachineTerm::constant(3);
    let descriptors = [
        PureFunctionArgument::Value(crate::kernel::int32(word.clone())),
        PureFunctionArgument::SharedMachine(SharedMachineIntegerTerm::intern(
            MachineIntegerType::Int32,
            word,
        )),
    ];
    let [first, second] = descriptors
        .map(|argument| SharedPureApplication::intern_fixture("bytes_of".into(), vec![argument]));
    assert_eq!(first, second);
    let ProgramValue::Pointer(data) =
        ProgramValue::typed_pointer(Address::null(), ProgramType::UInt8Pointer)
    else {
        unreachable!()
    };
    let slice = data.clone().with_application_count(&second);
    let parameters = [crate::languages::interface::ImportedParameter::new(
        InterfaceType::Slice(SliceElement::UInt8),
        "other".into(),
        None,
    )];
    let arguments = [ProgramExpression::value(ProgramValue::Pointer(
        data.with_application_count(&first),
    ))];
    let binding = ParameterBinding::new(&parameters, &arguments);
    let before = KernelTermExport::machine_export_count();
    let raised =
        slices::raise_slice(&slice, binding, &ExecutionState::new(), &BTreeMap::new()).unwrap();
    let SyntaxTerm::Call { name, arguments } = raised else {
        panic!("a separately constructed slice: {raised:?}")
    };
    assert_eq!(name, crate::surface::RUST_SLICE_FROM_RAW_PARTS);
    let SyntaxTerm::Call {
        name,
        arguments: count,
    } = &arguments[1]
    else {
        panic!("a slice count: {arguments:?}")
    };
    assert_eq!(name, crate::surface::RUST_SLICE_LEN);
    assert!(matches!(count.as_slice(), [SyntaxTerm::Call { name, .. }] if name == "bytes_of"));
    assert_eq!(KernelTermExport::machine_export_count(), before);
}

/// A slice no one value names raises as its construction,
/// `slice::from_raw_parts(p, n)`, of its spelled components.
#[test]
fn an_unnamed_slice_raises_as_its_construction() {
    let _session = crate::kernel::VerificationSession::enter();
    let ProgramValue::Pointer(data) =
        ProgramValue::typed_pointer(crate::kernel::Address::null(), ProgramType::UInt8Pointer)
    else {
        unreachable!("a typed pointer is a pointer")
    };
    let slice = data.with_element_count(OldMachineTerm::uint64_constant(4));
    let raised = slices::raise_slice(
        &slice,
        ParameterBinding::default(),
        &ExecutionState::new(),
        &BTreeMap::new(),
    );
    let Some(SyntaxTerm::Call { name, arguments }) = raised else {
        panic!("an unnamed slice raises as a call: {raised:?}");
    };
    assert_eq!(name, crate::surface::RUST_SLICE_FROM_RAW_PARTS);
    assert_eq!(arguments.len(), 2);
}

/// A string slice raises with `str`'s own operations
/// (`design/rust-slice-values.md`, "String slices"): the slice as its name,
/// its count as `str::len` and its data pointer as `str::as_ptr` of that
/// name, the same slice at the byte slice type as `str::as_bytes` of it,
/// and an unnamed string slice as `str::from_utf8_unchecked` of its
/// construction. Each spelling lowers back to the same type.
#[test]
fn a_string_slice_raises_with_its_own_operations() {
    let _session = crate::kernel::VerificationSession::enter();
    let string = ProgramType::SlicePointer(crate::kernel::SliceElement::Str);
    let variable = Variable(961_000);
    let ProgramValue::Pointer(text) = crate::kernel::symbolic_call_result(string, variable) else {
        unreachable!("a slice result is a pointer")
    };
    let _name = folds::Binding::enter(
        (folds::BinderCarrier::Program, variable),
        SurfaceBinder::Written("s".into()),
    );
    let _slice = folds::PointerBinding::enter(
        variable,
        ProgramType::SlicePointer(crate::kernel::SliceElement::Str),
    );
    let raise = |slice: &crate::kernel::Pointer| {
        slices::raise_slice(
            slice,
            ParameterBinding::default(),
            &ExecutionState::new(),
            &BTreeMap::new(),
        )
    };
    let name = SyntaxTerm::ProgramExpression(ProgramExpression::Variable("s".into()));
    let call = |name: &str, arguments: Vec<SyntaxTerm>| SyntaxTerm::Call {
        name: name.to_string(),
        arguments,
    };
    assert_eq!(raise(&text), Some(name.clone()));
    assert_eq!(
        raise(&text.clone().with_type(ProgramType::SlicePointer(
            crate::kernel::SliceElement::UInt8
        ))),
        Some(call(crate::surface::RUST_STR_AS_BYTES, vec![name.clone()]))
    );
    assert_eq!(
        raise_old_word(
            None,
            text.written_element_count().unwrap(),
            ParameterBinding::default(),
            &ExecutionState::new(),
            &BTreeMap::new(),
        ),
        Some(call(crate::surface::RUST_STR_LEN, vec![name.clone()]))
    );
    assert_eq!(
        slices::raise_slice_data(
            text.as_ptr().address(),
            ParameterBinding::default(),
            &ExecutionState::new(),
            &BTreeMap::new(),
        ),
        Some(call(crate::surface::RUST_STR_AS_PTR, vec![name]))
    );
    let ProgramValue::Pointer(data) =
        ProgramValue::typed_pointer(crate::kernel::Address::null(), ProgramType::UInt8Pointer)
    else {
        unreachable!("a typed pointer is a pointer")
    };
    let unnamed = data
        .with_element_count(OldMachineTerm::uint64_constant(4))
        .with_type(string);
    let Some(SyntaxTerm::Call { name, arguments }) = raise(&unnamed) else {
        panic!("an unnamed string slice raises as a call");
    };
    assert_eq!(name, crate::surface::RUST_STR_FROM_UTF8_UNCHECKED);
    assert!(
        matches!(arguments.as_slice(), [SyntaxTerm::Call { name, .. }] if name == crate::surface::RUST_SLICE_FROM_RAW_PARTS),
        "{arguments:?}"
    );
}

/// A pointer into a slice parameter's elements steps by the slice's
/// element, `xs.as_ptr() + 1` for the second element of any `[T]`, also
/// where no local holds the slice (a state after a call the slice was
/// passed to, as `xs.swap(0, 2)` in `design/charon-trial/core-methods`).
/// The parameter route used to skip a slice, whose type has no pointee, and
/// left the pointer to a fallback that counts 4-byte words: an `i64`
/// element raised as `xs.as_ptr() + 2`, and a `u8` or `i16` one not at all.
#[test]
fn store_index_disequality_raises_the_selected_read_with_its_word_cast() {
    use crate::kernel::{KernelTerm, KernelTermExport, StoredMachineTerm, VerificationSession};

    let _session = VerificationSession::enter();
    let cell = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(0));
    for (format, pointer_type) in [
        (MachineIntegerType::Int32, ProgramType::Int32Pointer),
        (MachineIntegerType::UInt64, ProgramType::UInt64Pointer),
    ] {
        let pointer = ProgramValue::typed_pointer(cell.clone(), pointer_type);
        let entry = ExecutionState::new()
            .with_local("p", pointer)
            .begin_function_entry_memory();
        let first = local_read_test_store(&entry, &cell, format.program_type(), 7);
        let current = local_read_test_store(&first, &cell, format.program_type(), 9);
        let mark = ProgramPointSelector::test_entry("before_write".into());
        let mut points = RecordedStates::new();
        points.insert(mark, first.clone());
        let _points = SynthesisRecordedPointsScope::enter(&points);
        let older = StoredMachineTerm::read_at(&first, &cell, format);
        let newer = StoredMachineTerm::read_at(&current, &cell, format);
        let one = KernelTerm::written_machine_literal(format, 1);
        let left = KernelTerm::machine_binary_shared(
            format,
            MachineBinaryOp::Subtract,
            [older.root().unwrap().clone(), one],
        );
        let exports = KernelTermExport::machine_export_count();
        let raised = synthesize_store_index_disequality(
            MachineOperandView::Shared(&left),
            newer.operand_view(),
            format,
            ParameterBinding::default(),
            &current,
            &BTreeMap::new(),
        )
        .expect("the selected indices have a Surface spelling");
        let SyntaxProposition::Comparison {
            left: SyntaxTerm::CUnary { .. },
            operator: ComparisonOperator::NotEqual,
            ..
        } = &raised
        else {
            panic!("the arithmetic index needs its machine cast");
        };
        let text = crate::surface::diagnostics::describe_click_proposition(&raised);
        assert!(text.contains("before_write"), "{text}");
        assert!(
            text.contains(if format == MachineIntegerType::Int32 {
                "as int32"
            } else {
                "as uint64"
            }),
            "{text}"
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(!left.has_cached_machine_leaf());
        assert!(!older.root().unwrap().has_cached_machine_leaf());
        assert!(!newer.root().unwrap().has_cached_machine_leaf());
    }
}

#[test]
fn a_pointer_into_a_slice_parameter_steps_by_its_element() {
    use crate::kernel::SliceElement;
    for (element, thin, width) in [
        (SliceElement::Int64, ProgramType::Int64Pointer, 8u32),
        (SliceElement::UInt32, ProgramType::UInt32Pointer, 4),
        (SliceElement::Int16, ProgramType::Int16Pointer, 2),
        (SliceElement::UInt8, ProgramType::UInt8Pointer, 1),
    ] {
        let _session = crate::kernel::VerificationSession::enter();
        let data = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(0));
        let ProgramValue::Pointer(pointer) = ProgramValue::typed_pointer(data.clone(), thin) else {
            unreachable!("a typed pointer is a pointer")
        };
        let slice =
            ProgramValue::Pointer(pointer.with_element_count(OldMachineTerm::uint64_constant(3)));
        let parameters = [crate::languages::interface::ImportedParameter::new(
            InterfaceType::Slice(element),
            "xs".into(),
            None,
        )];
        let arguments = [ProgramExpression::value(slice)];
        let state = ExecutionState::new().with_memory(
            SymbolicMemory::new().with_block(AddressBase::ExternalArgument, 3 * width),
        );
        let second = data.with_offset(AddressOffset::constant(i64::from(width)));
        let binding = ParameterBinding::new(&parameters, &arguments);
        let naming = std::sync::Arc::new(crate::surface::ParameterNaming::new(
            &parameters,
            &arguments,
        ));
        for binding in [binding, binding.with_naming(&naming)] {
            let spelled = synthesize_surface_pointer(&second, binding, &state, &BTreeMap::new())
                .unwrap_or_else(|| {
                    panic!("{element:?}: the second element's address is unspelled")
                });
            assert_eq!(
                crate::surface::diagnostics::describe_contract_expression(
                    &SyntaxTerm::ProgramExpression(spelled)
                ),
                "(xs.as_ptr() + 1)",
                "{element:?}"
            );
        }
    }
}

#[test]
fn declared_resource_raises_retained_machine_arguments() {
    use crate::kernel::{
        ExecutionValue, KernelTerm, KernelTermExport, KernelType, ResourceArguments,
        StoredResourceField,
    };

    let _session = crate::kernel::VerificationSession::enter();
    let definition = Variable(1_083_334);
    let word = KernelTerm::variable(KernelType::Program(ProgramType::Int32), definition);
    let increment = KernelTerm::machine_binary_shared(
        MachineIntegerType::Int32,
        MachineBinaryOp::Add,
        [word.clone(), KernelTerm::int32_literal(1)],
    );
    let narrow = KernelTerm::written_machine_literal(MachineIntegerType::UInt8, 251);
    let resource = Resource::Token {
        name: "entry".into(),
        arguments: ResourceArguments::from_stored([
            StoredResourceField::from_program(ExecutionValue::Shared(increment.clone())),
            StoredResourceField::from_program(ExecutionValue::Shared(narrow.clone())),
        ]),
    };
    let exports = KernelTermExport::machine_export_count();
    let Some(ResourceSubject::Declared {
        kind,
        name,
        arguments,
        ..
    }) = synthesize_surface_resource_subject(
        &resource,
        ParameterBinding::default(),
        &ExecutionState::new(),
        &BTreeMap::from([(definition, SurfaceBinder::from("value"))]),
    )
    else {
        panic!("the declared resource and both arguments should raise");
    };
    assert_eq!(kind, crate::surface::ResourceKind::Token);
    assert_eq!(name, "entry");
    let [
        SyntaxTerm::Add(left, _),
        SyntaxTerm::ProgramExpression(ProgramExpression::Value(literal)),
    ] = arguments.as_slice()
    else {
        panic!("the arguments should keep their addition and typed literal forms");
    };
    assert_eq!(
        **left,
        SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
            SurfaceBinder::from("value").into()
        ))
    );
    assert_eq!(literal.program_type(), ProgramType::UInt8);
    assert!(!increment.has_cached_native_argument());
    assert!(!word.has_cached_native_argument());
    assert!(!narrow.has_cached_native_argument());
    assert_eq!(exports, KernelTermExport::machine_export_count());
}

/// A signed comparison over C arithmetic already raises through its Integer
/// observations. Spelling a presentation's conjunct observations keeps that
/// single observation instead of observing it again.
#[test]
fn conjunct_observations_keep_a_raised_signed_arithmetic_observation() {
    let _session = crate::kernel::VerificationSession::enter();
    let state = ExecutionState::new()
        .with_local(
            "x",
            crate::kernel::test_terms::int32_variable_value(1_099_921),
        )
        .with_local(
            "y",
            crate::kernel::test_terms::int32_variable_value(1_099_922),
        );
    let lower = |text: &str| {
        let parsed = parser::parse(&format!(
            "void probe(int32 x, int32 y) {{ requires {text}; ensures true; }}"
        ))
        .unwrap();
        let Requirement::Proposition(requirement) = &parsed.function_blocks()[0].requires()[0]
        else {
            panic!("comparison requirement");
        };
        relower_written_proposition(requirement, &state).unwrap()
    };
    let original = lower("to_integer(x) == to_integer(y + 3)");
    let mut raised =
        synthesize_surface_proposition(&original, ParameterBinding::default(), &state).unwrap();
    spell_conjunct_observations(&original, &mut raised);
    let spelling = crate::surface::printing::source_click_proposition(&raised);
    assert_eq!(spelling, "to_integer(x) == to_integer((y + 3))");
    assert_eq!(lower(&spelling), original, "{spelling}");
}

/// `values[x] == values[9]` for an unsigned `x` is the equality of two
/// unsigned 64-bit scaled offsets. It raises as the comparison of its
/// indices, as an `int32` offset equality does, and that comparison lowers
/// back to the same index read.
#[test]
fn an_unsigned_wide_offset_equality_raises_as_its_index_comparison() {
    use crate::kernel::{
        KernelTerm, LoadKind, LocalBindingId, LocalFunctionId, LocalStorageInstance,
    };

    let _session = crate::kernel::VerificationSession::enter();
    let binding = LocalBindingId::new(
        LocalFunctionId::new(None, "unsigned_wide_offset".into()),
        false,
        0,
        Some("x".into()),
    );
    binding.initialize_program_type(ProgramType::UInt32);
    let local = Address::new(
        AddressBase::AutomaticLocal {
            binding,
            instance: LocalStorageInstance::Implicit,
        },
        AddressOffset::constant(0),
    );
    let state = ExecutionState::new().begin_function_entry_memory();
    let read =
        crate::kernel::canonical_form_of_load_at(&state.program_point(), local, LoadKind::UInt32);
    let wide = OldMachineTerm::machine_integer_cast(
        MachineIntegerType::UInt32,
        MachineIntegerType::UInt64,
        read,
    );
    let indices = [wide, OldMachineTerm::uint64_constant(9)];
    let offsets = indices.clone().map(|index| {
        AddressOffset::scaled_int64_node(index, 4, true)
            .shared()
            .clone()
    });
    let proposition = Proposition::condition_is(
        StoredConditionTerm::from_root(KernelTerm::address_offset_equal_raw(offsets)).unwrap(),
        true,
    );
    let raised = synthesize_surface_proposition(&proposition, ParameterBinding::default(), &state)
        .expect("an unsigned wide offset equality has a Surface form");
    let SyntaxProposition::Comparison {
        operator: ComparisonOperator::Equal,
        ..
    } = &raised
    else {
        panic!("expected an index comparison: {raised:?}");
    };
    let relowered = relower_written_proposition(&raised, &state).expect("lower the raised indices");
    let Proposition::ConditionIs(comparison, true) = &relowered else {
        panic!("expected an index comparison: {relowered:?}");
    };
    let (_, CompareRelation::Equal, lowered) = comparison.producer_view().comparison().unwrap()
    else {
        panic!("expected equal indices: {relowered:?}");
    };
    // The comparison lowers to the widened read and the literal it raised
    // from, in either order.
    let mut lowered = lowered.map(|index| index.written_predicate_operand().into_owned());
    if lowered[0] != indices[0] {
        lowered.swap(0, 1);
    }
    assert_eq!(lowered, indices, "{relowered:?}");
}

/// An offset equality raises as the comparison of its indices only when
/// the two indices share one stride: `i * 1 == j * 4` is not `i == j`, and
/// raising it so would lower back to a different fact. Equal strides still
/// raise.
#[test]
fn an_offset_equality_of_two_strides_does_not_raise_as_its_index_comparison() {
    use crate::kernel::{
        KernelTerm, LoadKind, LocalBindingId, LocalFunctionId, LocalStorageInstance,
    };

    let _session = crate::kernel::VerificationSession::enter();
    let state = ExecutionState::new().begin_function_entry_memory();
    let index = |ordinal, name: &str| {
        let binding = LocalBindingId::new(
            LocalFunctionId::new(None, "offset_strides".into()),
            false,
            ordinal,
            Some(name.into()),
        );
        binding.initialize_program_type(ProgramType::Int32);
        let local = Address::new(
            AddressBase::AutomaticLocal {
                binding,
                instance: LocalStorageInstance::Implicit,
            },
            AddressOffset::constant(0),
        );
        crate::kernel::canonical_form_of_load_at(&state.program_point(), local, LoadKind::Int32)
    };
    let (i, j) = (index(0, "i"), index(1, "j"));
    let raise = |left: i64, right: i64| {
        let offsets = [(i.clone(), left), (j.clone(), right)].map(|(index, width)| {
            AddressOffset::scaled_int32_node(index, width)
                .shared()
                .clone()
        });
        let proposition = Proposition::condition_is(
            StoredConditionTerm::from_root(KernelTerm::address_offset_equal_raw(offsets)).unwrap(),
            true,
        );
        synthesize_surface_proposition(&proposition, ParameterBinding::default(), &state)
    };
    assert!(raise(4, 4).is_some(), "equal strides raise as indices");
    assert!(raise(1, 1).is_some(), "equal strides raise as indices");
    assert_eq!(raise(1, 4), None, "`i * 1 == j * 4` is not `i == j`");
    assert_eq!(raise(4, 1), None, "`i * 4 == j * 1` is not `i == j`");
}

#[test]
fn declared_resource_raises_its_retained_pointer_argument_cold() {
    use crate::kernel::{
        ExecutionValue, KernelTerm, Pointer, ResourceArguments, ResourceFieldValue,
        StoredResourceField, VerificationSession,
    };

    let _session = VerificationSession::enter();
    let address = Address::symbolic(Variable(1_083_341));
    let at_base = ProgramValue::typed_pointer(address.clone(), ProgramType::Int32Pointer);
    let pointer = Pointer::new(
        address.with_offset(AddressOffset::constant(4)),
        ProgramType::Int32Pointer,
    );
    let root = KernelTerm::shared_pointer_value(pointer.shared().clone());
    let resource = Resource::Token {
        name: "entry".into(),
        arguments: ResourceArguments::from_stored([StoredResourceField::from_program(
            ExecutionValue::Shared(root.clone()),
        )]),
    };
    let parameters = [crate::languages::interface::ImportedParameter::new(
        InterfaceType::Int32Pointer,
        "p".into(),
        None,
    )];
    let arguments = [ProgramExpression::value(at_base.clone())];
    let binding = ParameterBinding::new(&parameters, &arguments);
    let state = ExecutionState::new().with_local("p", at_base);
    let names = BTreeMap::new();
    let expected = synthesize_surface_resource_argument(
        ResourceFieldValue::Program(&ProgramValue::Pointer(pointer)),
        binding,
        &state,
        &names,
    )
    .expect("the written displaced pointer should raise");
    assert!(!root.has_cached_native_argument());
    let Some(ResourceSubject::Declared {
        name, arguments, ..
    }) = synthesize_surface_resource_subject(&resource, binding, &state, &names)
    else {
        panic!("the retained displaced pointer should raise");
    };
    assert_eq!(name, "entry");
    assert_eq!(arguments, [expected]);
    assert!(!root.has_cached_native_argument());
}

#[test]
fn declared_resource_retained_pointer_keeps_proof_binder_provenance() {
    use crate::kernel::{
        ExecutionValue, KernelTerm, Pointer, Producer, ResourceArguments, StoredResourceField,
    };

    let _session = crate::kernel::VerificationSession::enter();
    let variable = Variable::produced(Producer::AlgebraicBinder, 1_083_342);
    let address = Address::symbolic(variable);
    let payload = Pointer::new(address.clone(), ProgramType::Int32Pointer);
    let parent = Pointer::new(
        Address::symbolic(Variable(1_083_343)),
        ProgramType::Int32Pointer,
    )
    .with_address(address);
    let roots = [&payload, &parent]
        .map(|pointer| KernelTerm::shared_pointer_value(pointer.shared().clone()));
    let resource =
        Resource::Token {
            name: "entry".into(),
            arguments: ResourceArguments::from_stored(roots.iter().map(|root| {
                StoredResourceField::from_program(ExecutionValue::Shared(root.clone()))
            })),
        };
    let parameters = [crate::languages::interface::ImportedParameter::new(
        InterfaceType::Int32Pointer,
        "parent".into(),
        None,
    )];
    let parent = ProgramValue::Pointer(parent);
    let state = ExecutionState::new().with_local("parent", parent.clone());
    let arguments = [ProgramExpression::value(parent)];
    let bindings = BTreeMap::from([(variable, SurfaceBinder::from("payload"))]);
    let Some(ResourceSubject::Declared { arguments, .. }) =
        with_proof_binder_names(bindings.clone().into(), || {
            synthesize_surface_resource_subject(
                &resource,
                ParameterBinding::new(&parameters, &arguments),
                &state,
                &BTreeMap::new(),
            )
        })
    else {
        panic!("both retained pointer arguments should raise");
    };
    assert_eq!(
        arguments,
        ["payload", "parent"].map(|name| {
            SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name.into()))
        })
    );
    assert!(!roots[0].has_cached_native_argument());
    assert!(
        with_proof_binder_names(bindings.into(), || {
            synthesize_surface_resource_subject(
                &resource,
                ParameterBinding::default(),
                &ExecutionState::new(),
                &BTreeMap::new(),
            )
        })
        .is_none(),
        "the second slot has no spelling without its exact local"
    );
    let unnamed = Resource::Token {
        name: "entry".into(),
        arguments: ResourceArguments::from_stored([StoredResourceField::from_program(
            ExecutionValue::Shared(roots[0].clone()),
        )]),
    };
    assert!(
        synthesize_surface_resource_subject(
            &unnamed,
            ParameterBinding::default(),
            &state,
            &BTreeMap::new(),
        )
        .is_none(),
        "a live name holding another pointer cannot name the unmapped binder"
    );
}

/// A raised cast or `byte_offset` is the node the parser builds for its
/// printed text: a C operand is kept in `lowered` as the parser keeps it,
/// and only an operand with no C form keeps the placeholder.
#[test]
fn raised_cast_and_byte_offset_are_the_nodes_their_text_parses_to() {
    let _session = crate::kernel::VerificationSession::enter();
    let local = || SyntaxTerm::ProgramExpression(ProgramExpression::Variable("x".into()));
    let cast = synthesize_observation_operand(local(), ProgramType::UInt32).unwrap();
    assert_eq!(
        cast,
        crate::surface::lowering::click_cast_term(local(), ProgramType::UInt32, false, false)
    );
    let Some(ProgramExpression::Cast { expression, .. }) =
        crate::surface::lowering::contract_expression_as_program_expression(&cast)
    else {
        panic!("a cast of a C operand has a C form: {cast:?}");
    };
    assert_eq!(*expression, ProgramExpression::Variable("x".into()));

    let pointer = || SyntaxTerm::ProgramExpression(ProgramExpression::Variable("p".into()));
    assert_eq!(
        synthesize_byte_offset(pointer(), 8).unwrap(),
        crate::surface::lowering::byte_offset_term(pointer(), 8)
    );

    // A cast of an operand with no C form keeps the operand and the cast,
    // and has no C form of its own.
    let call = || SyntaxTerm::Call {
        name: "depth".into(),
        arguments: vec![local()],
    };
    let cast = synthesize_observation_operand(call(), ProgramType::Int32).unwrap();
    let SyntaxTerm::CUnary {
        operand,
        op: CUnaryOp::Cast(_),
    } = &cast
    else {
        panic!("a cast raises as a C unary node");
    };
    assert_eq!(**operand, call());
    assert_eq!(
        crate::surface::lowering::contract_expression_as_program_expression(&cast),
        None
    );
}

/// Another program's `Cell<T>` has other fields. This program's size and
/// offset terms raise to the names it writes, `sizeof(Cell<T>)` and
/// `offsetof(Cell<T>, reads)`, and those lower back to this program's own
/// layout's terms, not the other's.
#[test]
fn a_colliding_layout_name_raises_and_lowers_to_its_own_terms() {
    use crate::languages::interface::{InterfaceType, RecordLayout};
    let _session = crate::kernel::VerificationSession::enter();
    let parameter = InterfaceType::Parameter(crate::kernel::TypeParameterName::intern("T"));
    let symbolic = |second: (&str, InterfaceType)| {
        RecordLayout::symbolic(
            "Cell<T>",
            vec![
                ("value".into(), parameter, None),
                (second.0.into(), second.1, None),
            ],
            8,
        )
        .expect("a symbolic layout")
    };
    let other = symbolic(("flag", InterfaceType::Int32));
    let own = symbolic(("reads", InterfaceType::UInt32));
    let crate::kernel::LayoutSize::Of(layout) = own.size() else {
        panic!("a symbolic layout's size is its term");
    };
    let crate::kernel::LayoutSize::Of(other_layout) = other.size() else {
        panic!("a symbolic layout's size is its term");
    };
    assert_ne!(layout, other_layout);
    let ProgramExpression::Value(size) = layout.size_expression() else {
        unreachable!()
    };
    let ProgramExpression::Value(offset) = layout.offset_program_expression(1) else {
        unreachable!()
    };
    let size_root = size.root().expect("typed layout query").clone();
    let offset_root = offset.root().expect("typed layout query").clone();
    let raise = |root| {
        diagnostics::describe_contract_expression(
            &raise_kernel_term(
                root,
                ParameterBinding::default(),
                &ExecutionState::new(),
                &BTreeMap::new(),
            )
            .expect("a layout term raises"),
        )
    };
    let size_source = raise(&size_root);
    let offset_source = raise(&offset_root);
    assert_eq!(size_source, "sizeof(Cell<T>)");
    assert_eq!(offset_source, "offsetof(Cell<T>, reads)");

    let file = crate::surface::parser::parse_with_layouts_and_aggregate_objects(
        &format!(
            "verifying \"cell.cpp\"; uint64 f(uint64 x) {{ \
             ensures result == {size_source}; ensures x == {offset_source}; }}"
        ),
        crate::surface::parser::ProgramLayouts {
            struct_layouts: [("Cell<T>".to_string(), own)].into(),
            ..Default::default()
        },
    )
    .expect("the raised spellings parse in the program that declares `Cell<T>`");
    let lowered = format!("{:?}", file.function_blocks()[0].ensures());
    let name = |term: OldMachineTerm| match term {
        OldMachineTerm::PureFunctionApplication { name, .. } => name,
        _ => unreachable!(),
    };
    for term in [layout.size_term(), layout.offset_term(1)] {
        assert!(lowered.contains(&name(term)), "{lowered}");
    }
    for term in [other_layout.size_term(), other_layout.offset_term(1)] {
        assert!(!lowered.contains(&name(term)), "{lowered}");
    }
}

/// Only Rust's `<<`/`>>` keep a narrow operand's width; C promotes it first.
/// An 8- or 16-bit shift raises to the Rust shift, which lowers back to the
/// same node, and a wider one keeps the C spelling.
#[test]
fn a_narrow_machine_shift_raises_to_the_rust_shift() {
    let operand = KernelTerm::int32_literal(1);
    let name = |_: &KernelTerm| {
        Some(SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
            "v".into(),
        )))
    };
    let raise = |format, operator| {
        raise_machine_binary(format, operator, &[operand.clone(), operand.clone()], name)
            .expect("both operands raise")
    };
    for format in [
        MachineIntegerType::UInt8,
        MachineIntegerType::Int8,
        MachineIntegerType::UInt16,
        MachineIntegerType::Int16,
    ] {
        assert!(matches!(
            raise(format, MachineBinaryOp::ShiftLeft),
            SyntaxTerm::RustShiftLeft(..)
        ));
        assert!(matches!(
            raise(format, MachineBinaryOp::ShiftRight),
            SyntaxTerm::RustShiftRight(..)
        ));
    }
    for format in [MachineIntegerType::UInt32, MachineIntegerType::Int64] {
        assert!(matches!(
            raise(format, MachineBinaryOp::ShiftLeft),
            SyntaxTerm::ShiftLeft(..)
        ));
        assert!(matches!(
            raise(format, MachineBinaryOp::ShiftRight),
            SyntaxTerm::ShiftRight(..)
        ));
    }
}

/// A proposition too large to open into `bool` conditionals declines with
/// the reason the conversion gives, so the audit records why it is unraised.
#[test]
fn a_bool_value_too_large_to_open_declines_with_its_reason() {
    let comparison = |value: usize| SyntaxProposition::Comparison {
        left: SyntaxTerm::IntegerLiteral(value.to_string()),
        operator: ComparisonOperator::Equal,
        right: SyntaxTerm::IntegerLiteral("0".into()),
    };
    let proposition = (1..400).fold(comparison(0), |left, value| {
        SyntaxProposition::Or(Box::new(left), Box::new(comparison(value)))
    });
    let (value, reasons) = crate::surface::proof::raise_lower_audit::collecting_reasons(|| {
        noted_bool_value(proposition)
    });
    assert!(value.is_err());
    assert!(
        reasons
            .starts_with("bool value: a proposition used as a `bool` value opens into more than"),
        "{reasons}"
    );
}

/// An integer read of a pointer raises from its typed address, as the
/// written `p as uint64` word it replaces did.
#[test]
fn an_integer_address_root_raises_as_its_pointer_cast() {
    let _session = crate::kernel::VerificationSession::enter();
    let address = Address::symbolic(Variable(910_301));
    let state = ExecutionState::new().with_local(
        "p",
        ProgramValue::typed_pointer(address.clone(), ProgramType::Int32Pointer),
    );
    let word =
        OldMachineTerm::IntegerAddress(Box::new(address), crate::kernel::AddressObjectClass::NONE);
    let root =
        crate::kernel::KernelTermImport::default().machine(MachineIntegerType::UInt64, &word);
    assert!(matches!(
        root.node(),
        crate::kernel::KernelTermNode::IntegerAddress { .. }
    ));
    let raised = raise_kernel_term(&root, ParameterBinding::default(), &state, &BTreeMap::new())
        .expect("the pointer is named");
    let written = raise_old_word(
        None,
        root.machine_conversion_leaf()
            .expect("written integer address"),
        ParameterBinding::default(),
        &state,
        &BTreeMap::new(),
    )
    .expect("the written word is named");
    assert_eq!(raised, written);
    assert!(
        matches!(
            &raised,
            SyntaxTerm::ProgramExpression(ProgramExpression::Cast { expression, target_type: ProgramType::UInt64, .. })
                if matches!(expression.as_ref(), ProgramExpression::Variable(name) if *name == "p".into())
        ),
        "{raised:?}"
    );
}

#[test]
fn a_load_through_a_displaced_integer_address_keeps_its_byte_offset() {
    let _session = crate::kernel::VerificationSession::enter();
    let address = Address::from_integer_address(OldMachineTerm::uint64_constant(32))
        .expect("an integer-derived address")
        .with_offset(AddressOffset::constant(8));
    let (load, ty) = synthesize_cell_place(
        &address,
        ProgramType::Int32,
        ParameterBinding::default(),
        &ExecutionState::new(),
        &BTreeMap::new(),
    )
    .expect("the load has a spelling");
    assert_eq!(ty, ProgramType::Int32);
    let SyntaxTerm::MemoryLoad { pointer, .. } = load else {
        panic!("expected a typed load, got {load:?}");
    };
    let Some(ProgramExpression::PointerOffsetBytes { pointer, bytes }) =
        crate::surface::lowering::contract_expression_as_program_expression(&pointer)
    else {
        panic!("expected a byte offset, got {pointer:?}");
    };
    assert_eq!(bytes, 8.into());
    assert!(matches!(
        *pointer,
        ProgramExpression::Cast {
            target_type: ProgramType::Pointer,
            ..
        }
    ));
}

/// A byte or element index read as a constant, or only checked to exist,
/// is the same answer from the shared index as from the native one.
#[test]
fn shared_element_index_answers_as_the_native_index_for_constant_and_existence_readers() {
    let _session = crate::kernel::VerificationSession::enter();
    let k = || {
        AddressOffset::scaled_int32_node(OldMachineTerm::var(crate::kernel::Variable(998_821)), 4)
    };
    let j = || {
        AddressOffset::scaled_int32_node(OldMachineTerm::var(crate::kernel::Variable(998_822)), 1)
    };
    let c = AddressOffset::constant;
    let add = AddressOffset::raw_add;
    let symbolic = |offset| Address::symbolic(crate::kernel::Variable(998_820)).with_offset(offset);
    let other = Address::symbolic(crate::kernel::Variable(998_823));
    let pairs = [
        (symbolic(c(0)), symbolic(c(0))),
        (symbolic(c(12)), symbolic(c(0))),
        (symbolic(c(13)), symbolic(c(0))),
        (symbolic(c(-8)), symbolic(c(0))),
        (symbolic(c(12)), symbolic(c(4))),
        (symbolic(add(c(8), k())), symbolic(c(8))),
        (symbolic(add(k(), c(8))), symbolic(c(8))),
        (symbolic(add(add(c(8), k()), c(4))), symbolic(c(8))),
        (symbolic(add(add(c(8), k()), c(-4))), symbolic(c(8))),
        (symbolic(add(c(8), j())), symbolic(c(8))),
        (symbolic(k()), symbolic(j())),
        (symbolic(add(k(), j())), symbolic(k())),
        (symbolic(c(4)), other.with_offset(c(0))),
    ];
    for (pointer, base) in &pairs {
        for width in [1, 4, 8] {
            let native = pointer.element_index_from_base_with_width(base, width);
            let shared = pointer.shared_element_index_from_base_with_width(base, width);
            assert_eq!(
                native.is_some(),
                shared.is_some(),
                "{pointer:?} from {base:?} at {width}"
            );
            assert_eq!(
                native.as_ref().and_then(OldMachineTerm::as_const),
                shared
                    .as_ref()
                    .and_then(|index| index.operand_view().word32_constant()),
                "{pointer:?} from {base:?} at {width}"
            );
        }
    }
}

/// A native-only offset's element index raises the same from its shared
/// index as from the native one it was read as before.
#[test]
fn native_offset_element_index_raises_the_same_from_its_shared_index() {
    let _session = crate::kernel::VerificationSession::enter();
    let (kv, jv) = (
        crate::kernel::Variable(998_841),
        crate::kernel::Variable(998_842),
    );
    let k = || AddressOffset::scaled_int32_node(OldMachineTerm::var(kv), 4);
    let j = || AddressOffset::scaled_int32_node(OldMachineTerm::var(jv), 1);
    let c = AddressOffset::constant;
    let add = AddressOffset::raw_add;
    let at = |offset| Address::symbolic(crate::kernel::Variable(998_840)).with_offset(offset);
    let names = BTreeMap::from([
        (kv, SurfaceBinder::from("k")),
        (jv, SurfaceBinder::from("j")),
    ]);
    let state = ExecutionState::new();
    let pairs = [
        (at(c(0)), at(c(0))),
        (at(c(12)), at(c(0))),
        (at(k()), at(c(0))),
        (at(add(c(8), k())), at(c(8))),
        (at(add(k(), c(8))), at(c(8))),
        (at(add(add(c(8), k()), c(4))), at(c(8))),
        (at(add(add(c(8), k()), c(-4))), at(c(8))),
        (at(add(c(8), j())), at(c(8))),
        (at(add(k(), j())), at(k())),
        (at(add(add(k(), c(16)), j())), at(add(k(), c(8)))),
        (at(k()), at(j())),
    ];
    let mut raised = 0;
    for (pointer, base) in &pairs {
        for width in [1, 4, 8] {
            let native = pointer.element_index_from_base_with_width(base, width);
            let shared = pointer.shared_element_index_from_base_with_width(base, width);
            assert_eq!(
                native.is_some(),
                shared.is_some(),
                "{pointer:?} from {base:?}"
            );
            let (Some(native), Some(shared)) = (native, shared) else {
                continue;
            };
            let shared = pointer_indices::SourceIndex::Shared(shared);
            let from_native = pointer_indices::raise(
                MachineOperandView::Old(&native),
                ParameterBinding::default(),
                &state,
                &names,
            );
            let from_shared = pointer_indices::raise(
                shared.operand_view(),
                ParameterBinding::default(),
                &state,
                &names,
            );
            raised += usize::from(from_native.is_some());
            assert_eq!(
                from_native, from_shared,
                "{pointer:?} from {base:?} at {width}"
            );
        }
    }
    assert!(raised >= pairs.len(), "{raised}");
}

#[test]
fn local_scalar_address_in_byte_view_keeps_cast() {
    let state = ExecutionState::new()
        .with_memory(SymbolicMemory::new().with_block("local:obj", 4))
        .with_local(
            "obj",
            ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
                OldMachineTerm::uint32_constant(0),
            )),
        );
    let slot = Address::new(
        AddressBase::Concrete("local:obj".into()),
        AddressOffset::constant(0),
    );
    let byte_view = synthesize_pointer_equality_address(
        &slot,
        ProgramType::UInt8Pointer,
        ParameterBinding::default(),
        &state,
        &BTreeMap::new(),
    )
    .expect("byte-viewed local scalar address should spell");
    assert_eq!(
        crate::surface::diagnostics::describe_contract_expression(&byte_view),
        "(&obj as (uint8 *))"
    );
    let native_view = synthesize_pointer_equality_address(
        &slot,
        ProgramType::UInt32Pointer,
        ParameterBinding::default(),
        &state,
        &BTreeMap::new(),
    )
    .expect("native-typed local scalar address should spell");
    assert_eq!(
        crate::surface::diagnostics::describe_contract_expression(&native_view),
        "&obj"
    );
}

/// A literal observed at a format of the other signedness is spelled at the
/// carrier it was written at, as its written word was: `0` written at
/// `int32` stays `0` beside a `uint32` operand, not `0u32`.
#[test]
fn a_literal_root_raises_at_its_written_carrier() {
    let _session = crate::kernel::VerificationSession::enter();
    let state = ExecutionState::new();
    let cases = [
        (OldMachineTerm::constant(0), MachineIntegerType::UInt32),
        (
            OldMachineTerm::constant(u32::MAX - 2),
            MachineIntegerType::UInt32,
        ),
        (
            OldMachineTerm::uint32_constant(7),
            MachineIntegerType::Int32,
        ),
        (
            OldMachineTerm::int64_constant(-5),
            MachineIntegerType::UInt64,
        ),
        (
            OldMachineTerm::uint64_constant(9),
            MachineIntegerType::Int64,
        ),
    ];
    for (word, observed) in cases {
        let root = crate::kernel::KernelTermImport::default().machine(observed, &word);
        assert!(
            matches!(
                root.node(),
                crate::kernel::KernelTermNode::MachineLiteral(_)
            ),
            "{word:?}"
        );
        let raised =
            raise_kernel_term(&root, ParameterBinding::default(), &state, &BTreeMap::new())
                .expect("a literal is spelled");
        let written = raise_old_word(
            None,
            &word,
            ParameterBinding::default(),
            &state,
            &BTreeMap::new(),
        )
        .expect("the written literal is spelled");
        assert_eq!(raised, written, "{word:?} at {observed:?}");
    }
}

/// A machine call is spelled from its callee's declared result type: the
/// call as written where the root reads it at that type, a cast where the
/// root reads its word at the other signedness, and no spelling where the
/// node retains no declaration.
#[test]
fn machine_call_raises_bare_at_its_declared_type_and_cast_at_the_other_signedness() {
    use crate::kernel::{KernelTerm, KernelType};
    let _session = crate::kernel::VerificationSession::enter();
    let state = ExecutionState::new();
    let names = BTreeMap::new();
    let raise = |term: &KernelTerm| {
        raise_kernel_term(term, ParameterBinding::default(), &state, &names)
            .map(|raised| diagnostics::describe_contract_expression(&raised))
    };
    let int32 = KernelType::Program(ProgramType::Int32);
    let declared = KernelTerm::declared_call(int32.clone(), "pick".into(), vec![], int32.clone());
    assert_eq!(raise(&declared).as_deref(), Some("pick()"));
    let reinterpreted = KernelTerm::declared_call(
        KernelType::Program(ProgramType::UInt32),
        "pick".into(),
        vec![],
        int32,
    );
    assert_eq!(raise(&reinterpreted).as_deref(), Some("(pick() as uint32)"));
    let undeclared = KernelTerm::signed_atom_key_call("pick".into(), vec![]);
    assert_eq!(raise(&undeclared), None);
}

#[test]
fn symbolic_pointer_with_checked_root_bounds_keeps_byte_view_cast() {
    let _session = crate::kernel::VerificationSession::enter();
    let address = Address::symbolic(Variable(983_001));
    let parameter = crate::languages::interface::ImportedParameter::new(
        crate::languages::interface::InterfaceType::Int32Pointer,
        "node".into(),
        None,
    );
    let opaque = crate::kernel::Pointer::new(address, ProgramType::Int32Pointer);
    assert!(!opaque.bounds_are_known());
    let parameters = [parameter];
    let arguments = [ProgramExpression::value(ProgramValue::Pointer(
        opaque.clone(),
    ))];
    let binding = ParameterBinding::new(&parameters, &arguments);
    let state = ExecutionState::new();
    let names = BTreeMap::new();
    let values = crate::surface::lowering::parameter_values(binding).expect("parameter values");
    let array_refs = BTreeMap::new();
    let env =
        crate::surface::ContractEnvironment::new(&values, &array_refs).with_parameters(binding);
    let eval_pointer = |expr: &ProgramExpression| {
        crate::surface::proof::evaluate_program_expression_through_kernel(
            expr,
            &PureFactContext::new(),
            env,
            &state,
            None,
        )
        .expect("cast expression evaluates")
        .pointer()
        .expect("pointer value")
        .clone()
    };
    let cast = |expr: ProgramExpression, target_type: ProgramType| ProgramExpression::Cast {
        expression: Box::new(expr),
        target_type,
        integer_mode: crate::kernel::IntegerCastMode::Standard,
        pointee_struct: None,
        pointee_struct_size: None,
        pointee_volatile: false,
        pointee_constant: false,
        explicit_qualification: false,
    };
    let byte_expr = cast(
        ProgramExpression::Variable("node".into()),
        ProgramType::UInt8Pointer,
    );
    let retagged_expr = cast(byte_expr.clone(), ProgramType::Int32Pointer);
    let byte_view = eval_pointer(&byte_expr);
    let retagged = eval_pointer(&retagged_expr);
    assert!(byte_view.bounds_are_known() && byte_view.bounds().is_none());
    assert!(retagged.bounds_are_known() && retagged.bounds().is_none());

    let opaque_spelled =
        synthesize_pointer_equality_operand(&opaque, binding, &state, &names, false)
            .expect("opaque parameter pointer should spell");
    assert_eq!(
        crate::surface::diagnostics::describe_contract_expression(&opaque_spelled),
        "node"
    );

    let byte_spelled =
        synthesize_pointer_equality_operand(&byte_view, binding, &state, &names, false)
            .expect("byte-viewed parameter pointer should spell");
    assert_eq!(
        crate::surface::diagnostics::describe_contract_expression(&byte_spelled),
        "(node as (uint8 *))"
    );
    let byte_roundtrip = eval_pointer(
        &crate::surface::lowering::contract_expression_as_program_expression(&byte_spelled)
            .expect("program expression"),
    );
    assert_eq!(byte_roundtrip, byte_view);

    let retagged_spelled =
        synthesize_pointer_equality_operand(&retagged, binding, &state, &names, false)
            .expect("retagged byte-viewed parameter pointer should spell");
    assert_eq!(
        crate::surface::diagnostics::describe_contract_expression(&retagged_spelled),
        "((node as (uint8 *)) as (int32 *))"
    );
    let retagged_roundtrip = eval_pointer(
        &crate::surface::lowering::contract_expression_as_program_expression(&retagged_spelled)
            .expect("program expression"),
    );
    assert_eq!(retagged_roundtrip, retagged);
}

#[test]
fn uint64_call_conditional_equality_keeps_unsigned_cast_on_arithmetic_arm() {
    let functions_source = r#"
        function g(v: int64) -> uint64 { 0u64 }
        function f(v: int64) -> uint64 {
            if v < 0 { 1u64 + g(v) } else { g(v) }
        }
    "#;
    let source = format!(
        "{functions_source}\n\
         theorem t(v: int64) {{\n\
             requires f(v) == ((if v < 0 {{ 1u64 + g(v) }} else {{ g(v) }}) as uint64);\n\
             ensures true;\n\
         }}"
    );
    let file = crate::surface::parser::parse(&source).expect("parses");
    let Requirement::Proposition(proposition) = &file.theorem_definitions()[0].requires()[0] else {
        panic!("expected proposition requirement");
    };
    let v = ProgramValue::Int64(crate::kernel::RetainedInt64::from_test_word(
        OldMachineTerm::var(Variable(999_801)),
    ));
    let state = ExecutionState::new().with_local("v", v.clone());
    let values = ProgramValueBindings::from([("v".to_string(), v)]);
    let empty = BTreeMap::new();
    let lower = |surface: &SyntaxProposition| {
        crate::surface::proof::fixed_state_proofs::lower_fixed_state_proposition_retaining_requirements(
            surface,
            &PureFactContext::new(),
            ContractEnvironment::new(&values, &empty),
            FixedStateFrame::new(&state, &state, None, &RecordedStates::new()),
            SpecDefinitions::new(
                &PredicateEnvironment::new(&[]),
                &ClickFunctionEnvironment::new(file.click_function_definitions()),
            ),
            FixedStateLoweringOptions::default(),
        )
        .unwrap()
        .0
    };
    let lowered = lower(proposition);
    let raised = synthesize_surface_proposition(&lowered, ParameterBinding::default(), &state)
        .expect("uint64 call == conditional equality raises");
    let text = crate::surface::printing::source_click_proposition(&raised);
    assert!(!text.ends_with("as int64)"), "{text}");
    assert!(text.ends_with("as uint64)"), "{text}");
    let reparsed = crate::surface::parser::parse(&format!(
        "{functions_source}\ntheorem t(v: int64) {{ requires {text}; ensures true; }}"
    ))
    .expect("raised proposition reparses");
    let Requirement::Proposition(written) = &reparsed.theorem_definitions()[0].requires()[0] else {
        panic!("expected proposition requirement");
    };
    assert_eq!(lower(written), lowered, "{text}");
}

#[test]
fn symbolic_field_offset_on_allocation_spells_without_temporary_local() {
    use crate::languages::interface::{InterfaceType, RecordLayout};
    let _session = crate::kernel::VerificationSession::enter();
    let parameter = InterfaceType::Parameter(crate::kernel::TypeParameterName::intern("T"));
    let node_layout = RecordLayout::symbolic(
        "Node<T>",
        vec![
            ("value".into(), parameter, None),
            ("next".into(), InterfaceType::UInt32, None),
        ],
        8,
    )
    .expect("a symbolic layout");
    let crate::kernel::LayoutSize::Of(layout) = node_layout.size() else {
        panic!("expected symbolic layout size");
    };
    let function =
        crate::languages::c::syntax::parse_function("void f() { void* p; p = malloc(8); p = 0; }")
            .unwrap();
    let source_layout =
        crate::surface::lowering::SourceExecutionLayout::for_function(&function).unwrap();
    let region = source_layout
        .source_path_region(&[SourcePathStep::Statement(1)], ProgramPointKind::Exit)
        .unwrap();
    let point = ProgramPointRef {
        region: CodeRegionRef::Region(region),
        kind: ProgramPointKind::Exit,
    };
    let allocation = Address::new(AddressBase::Heap(989_050), AddressOffset::constant(0));
    let other_heap = Address::new(AddressBase::Heap(989_051), AddressOffset::constant(0));
    let field_address = allocation.offset_by_layout(crate::kernel::LayoutOffset::Field(layout, 1));
    let other_field = other_heap.offset_by_layout(crate::kernel::LayoutOffset::Field(layout, 1));
    let temp_binding = crate::kernel::BindingName::Local(crate::kernel::LocalBindingId::new(
        crate::kernel::LocalFunctionId::new(None, "f".into()),
        true,
        0,
        None,
    ));
    let p_binding = crate::kernel::BindingName::Local(crate::kernel::LocalBindingId::new(
        crate::kernel::LocalFunctionId::new(None, "f".into()),
        false,
        0,
        Some("p".into()),
    ));
    let recorded_state = ExecutionState::new()
        .with_local(
            p_binding,
            ProgramValue::typed_pointer(allocation.clone(), ProgramType::VoidPointer),
        )
        .with_local(
            temp_binding.clone(),
            ProgramValue::typed_pointer(other_heap.clone(), ProgramType::VoidPointer),
        );
    let mut retained_states = RecordedStates::new().with_source_layout(source_layout);
    retained_states.insert(point.clone(), recorded_state);
    let current = ExecutionState::new().with_local(
        temp_binding,
        ProgramValue::typed_pointer(other_heap, ProgramType::VoidPointer),
    );
    let _points = SynthesisRecordedPointsScope::enter(&retained_states);
    let raised = synthesize_surface_pointer_expression(
        &field_address,
        ParameterBinding::default(),
        &current,
        &BTreeMap::new(),
    )
    .expect("symbolic field offset on allocation should raise");
    let text = diagnostics::describe_contract_expression(&raised);
    assert!(!text.contains("<temporary storage>"), "{text}");
    assert!(text.contains(".allocation"), "{text}");
    assert!(text.contains("offsetof(Node<T>, next)"), "{text}");

    let temp_only = synthesize_surface_pointer_expression(
        &other_field,
        ParameterBinding::default(),
        &current,
        &BTreeMap::new(),
    );
    assert!(
        temp_only.is_none(),
        "a temporary local must never spell a pointer: {:?}",
        temp_only.map(|term| diagnostics::describe_contract_expression(&term))
    );
}

/// The naming prologue's three kinds at a written call leaf, in their fixed
/// order: a local holding the value, then a running statement's call step
/// whose result it is, then the leaf's own provenance.
mod naming_prologue {
    use super::*;
    use crate::kernel::{ExecutionValue, KernelTerm, KernelTermExport, MachineOperandView};

    const X: Variable = Variable(1_055_001);

    fn call_word() -> OldMachineTerm {
        OldMachineTerm::PureFunctionApplication {
            name: "f".into(),
            arguments: vec![OldMachineTerm::var(X)],
        }
    }

    fn call_leaf() -> KernelTerm {
        let root = KernelTerm::written_machine_operand_view(
            MachineIntegerType::UInt32,
            MachineOperandView::Old(&call_word()),
        );
        assert!(matches!(
            root.node(),
            crate::kernel::KernelTermNode::WrittenMachine(_)
        ));
        root
    }

    fn bound() -> BTreeMap<Variable, SurfaceBinder> {
        BTreeMap::from([(X, SurfaceBinder::from("x"))])
    }

    fn held(word: OldMachineTerm) -> ProgramValue {
        ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(word))
    }

    fn raise(root: &KernelTerm, state: &ExecutionState) -> Option<String> {
        raise_kernel_term(root, ParameterBinding::default(), state, &bound())
            .map(|raised| diagnostics::describe_contract_expression(&raised))
    }

    /// Kind 3: a pure application no local holds and no call step returned
    /// raises structurally as `f(args)`, its arguments by their own names,
    /// even while the running statement has other call results.
    #[test]
    fn an_unheld_pure_call_raises_as_its_application() {
        let _session = crate::kernel::VerificationSession::enter();
        let _scope = SurfaceSynthesisScope::enter();
        let root = call_leaf();
        let other = ExecutionValue::from(held(OldMachineTerm::var(Variable(1_055_002))));
        for state in [
            ExecutionState::new(),
            ExecutionState::new().with_step_result(0, other),
        ] {
            let exports = KernelTermExport::machine_export_count();
            assert_eq!(raise(&root, &state).as_deref(), Some("f(x)"));
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }

    /// Kind 1 before kind 3: a local holding the call's value names it, even
    /// though its application would also raise.
    #[test]
    fn a_local_holding_a_written_call_names_it_first() {
        let _session = crate::kernel::VerificationSession::enter();
        let _scope = SurfaceSynthesisScope::enter();
        let root = call_leaf();
        let state = ExecutionState::new().with_local("r", held(call_word()));
        assert_eq!(raise(&root, &state).as_deref(), Some("r"));
    }

    /// Kind 2 is final: a running statement's call result is named by its
    /// call or refused. With no layout to spell `<call>.result` it is
    /// refused, not handed to the application route that would print `f(x)`.
    #[test]
    fn an_indexed_call_result_without_its_spelling_is_refused() {
        let _session = crate::kernel::VerificationSession::enter();
        let _scope = SurfaceSynthesisScope::enter();
        let root = call_leaf();
        let state = ExecutionState::new().with_step_result(3, ExecutionValue::Shared(root.clone()));
        assert_eq!(raise(&root, &state), None);
        // The same leaf, with the step result ended, raises structurally.
        assert_eq!(
            raise(&root, &ExecutionState::new()).as_deref(),
            Some("f(x)")
        );
    }

    /// Kind 1 before kind 2: a local that holds a call result names it.
    #[test]
    fn a_local_holding_a_call_result_names_it_before_its_step() {
        let _session = crate::kernel::VerificationSession::enter();
        let _scope = SurfaceSynthesisScope::enter();
        let root = call_leaf();
        let state = ExecutionState::new()
            .with_step_result(3, ExecutionValue::Shared(root.clone()))
            .with_local("r", held(call_word()));
        assert_eq!(raise(&root, &state).as_deref(), Some("r"));
    }
}

/// A program variable no binder or live local names is raised by what
/// minted it; holdings name only an ordinary variable with no minting
/// provenance.
mod variable_provenance {
    use super::*;
    use crate::kernel::{KernelTerm, KernelTermNode, LoadKind, MachineOperandView};

    fn leaf(variable: Variable) -> KernelTerm {
        let root = KernelTerm::written_machine_operand_view(
            MachineIntegerType::Int32,
            MachineOperandView::Old(&OldMachineTerm::var(variable)),
        );
        assert!(
            matches!(root.node(), KernelTermNode::Variable(_)),
            "{root:?}"
        );
        root
    }

    /// Recorded states in which the local `saved` held `variable`.
    fn recorded_holding(variable: Variable) -> RecordedStates {
        let mut recorded = RecordedStates::new();
        recorded.insert(
            ProgramPointSelector::test_entry("held".into()),
            ExecutionState::new()
                .with_local("saved", crate::kernel::int32(OldMachineTerm::var(variable))),
        );
        recorded
    }

    fn raise(root: &KernelTerm) -> Option<String> {
        raise_kernel_term(
            root,
            ParameterBinding::default(),
            &ExecutionState::new(),
            &BTreeMap::new(),
        )
        .map(|raised| diagnostics::describe_contract_expression(&raised))
    }

    /// An ordinary variable held only in a local aggregate's field is named
    /// by that field at the recorded point whose memory put it there, at
    /// the cell that point recorded: `at(point, record->b)`. In a state
    /// with no recorded point no cell is named, so the aggregate locals are
    /// not looked through and the variable is refused.
    #[test]
    fn a_variable_held_in_a_local_aggregate_field_is_named_at_its_recorded_cell() {
        let _session = crate::kernel::VerificationSession::enter();
        let _scope = SurfaceSynthesisScope::enter();
        let variable = Variable(1_056_102);
        let slot = Address::new(
            AddressBase::Concrete("local:aggregate-holding".into()),
            AddressOffset::constant(0),
        );
        let layout = crate::kernel::AggregateLayout::new(
            8,
            4,
            vec![
                crate::kernel::AggregateField::new("a", 0, ProgramType::Int32),
                crate::kernel::AggregateField::new("b", 4, ProgramType::Int32),
            ],
        );
        let field = slot.with_offset(AddressOffset::constant(4));
        let entry = SymbolicMemory::new().with_block("local:aggregate-holding", 8);
        let held = entry
            .clone()
            .store(field, crate::kernel::int32(OldMachineTerm::var(variable)));
        let with_record = |memory: SymbolicMemory| {
            ExecutionState::new()
                .with_memory(memory)
                .with_aggregate_local("record", layout.clone(), slot.clone())
        };
        let raise = |state: &ExecutionState| {
            raise_kernel_term(
                &leaf(variable),
                ParameterBinding::default(),
                state,
                &BTreeMap::new(),
            )
            .map(|raised| diagnostics::describe_contract_expression(&raised))
        };
        let live = with_record(held.clone());
        assert_eq!(raise(&live), None);
        let point = |index| {
            ProgramPointSelector::from(ProgramPointRef {
                region: CodeRegionRef::Region(index),
                kind: ProgramPointKind::Exit,
            })
        };
        let mut recorded = RecordedStates::new();
        recorded.insert(point(0), with_record(entry));
        recorded.insert(point(1), live.clone());
        let _points = SynthesisRecordedPointsScope::enter(&recorded);
        assert_eq!(
            raise(&with_record(SymbolicMemory::new())).as_deref(),
            Some("at(region(1).exit, record->b)")
        );
    }

    /// Two fields of one recorded point holding the same variable: the
    /// cell the point recorded last for it (the highest address its changed
    /// cells give) names it, whichever order the stores ran in and in a
    /// clone of the recorded points. A later point that overwrites that
    /// field and stores the variable in the other field names the other.
    #[test]
    fn a_recorded_aggregate_holding_is_chosen_by_key_and_follows_overwrite() {
        let _session = crate::kernel::VerificationSession::enter();
        let _scope = SurfaceSynthesisScope::enter();
        let variable = Variable(1_056_103);
        let slot = Address::new(
            AddressBase::Concrete("local:aggregate-order".into()),
            AddressOffset::constant(0),
        );
        let layout = crate::kernel::AggregateLayout::new(
            8,
            4,
            vec![
                crate::kernel::AggregateField::new("a", 0, ProgramType::Int32),
                crate::kernel::AggregateField::new("b", 4, ProgramType::Int32),
            ],
        );
        let a = slot.clone();
        let b = slot.with_offset(AddressOffset::constant(4));
        let held = || crate::kernel::int32(OldMachineTerm::var(variable));
        let entry = SymbolicMemory::new().with_block("local:aggregate-order", 8);
        let state = |memory: SymbolicMemory| {
            ExecutionState::new()
                .with_memory(memory)
                .with_aggregate_local("record", layout.clone(), slot.clone())
        };
        let point = |index| {
            ProgramPointSelector::from(ProgramPointRef {
                region: CodeRegionRef::Region(index),
                kind: ProgramPointKind::Exit,
            })
        };
        let raise = |recorded: &RecordedStates| {
            let _points = SynthesisRecordedPointsScope::enter(recorded);
            raise_kernel_term(
                &leaf(variable),
                ParameterBinding::default(),
                &state(SymbolicMemory::new()),
                &BTreeMap::new(),
            )
            .map(|raised| diagnostics::describe_contract_expression(&raised))
        };
        let forward = entry
            .clone()
            .store(a.clone(), held())
            .store(b.clone(), held());
        let backward = entry
            .clone()
            .store(b.clone(), held())
            .store(a.clone(), held());
        for both in [forward.clone(), backward] {
            let mut recorded = RecordedStates::new();
            recorded.insert(point(0), state(entry.clone()));
            recorded.insert(point(1), state(both));
            let expected = Some("at(region(1).exit, record->b)");
            assert_eq!(raise(&recorded).as_deref(), expected);
            assert_eq!(raise(&recorded.clone()).as_deref(), expected);
        }
        let mut recorded = RecordedStates::new();
        recorded.insert(point(0), state(entry.clone()));
        let only_b = entry.clone().store(b.clone(), held());
        recorded.insert(point(1), state(only_b.clone()));
        let moved = only_b.store(b, crate::kernel::int32(9)).store(a, held());
        recorded.insert(point(2), state(moved));
        assert_eq!(
            raise(&recorded).as_deref(),
            Some("at(region(2).exit, record->a)")
        );
    }

    /// A load of a local aggregate's own cell, in a state with no recorded
    /// point, is named by that field: the load names its cell. A load of
    /// another block's cell holding the same value is not placed in the
    /// aggregate.
    #[test]
    fn a_load_of_a_local_aggregate_cell_is_named_by_its_field() {
        let _session = crate::kernel::VerificationSession::enter();
        let _scope = SurfaceSynthesisScope::enter();
        let slot = Address::new(
            AddressBase::Concrete("local:aggregate-load".into()),
            AddressOffset::constant(0),
        );
        let layout = crate::kernel::AggregateLayout::new(
            8,
            4,
            vec![
                crate::kernel::AggregateField::new("a", 0, ProgramType::Int32),
                crate::kernel::AggregateField::new("b", 4, ProgramType::Int32),
            ],
        );
        let b = slot.with_offset(AddressOffset::constant(4));
        let state = ExecutionState::new()
            .with_memory(
                SymbolicMemory::new()
                    .with_block("local:aggregate-load", 8)
                    .with_block("heap:aggregate-load", 4),
            )
            .with_aggregate_local("record", layout, slot);
        let heap = Address::new(
            AddressBase::Concrete("heap:aggregate-load".into()),
            AddressOffset::constant(0),
        );
        let read = |cell: &Address| {
            OldMachineTerm::read_named(
                state.program_point(),
                Box::new(cell.clone()),
                crate::kernel::LoadKind::Int32,
            )
        };
        let (of_b, of_heap) = (read(&b), read(&heap));
        let memory = state
            .memory()
            .clone()
            .store(b, crate::kernel::int32(of_b.clone()))
            .store(heap, crate::kernel::int32(of_heap.clone()));
        let state = state.with_memory(memory);
        let field = |term: &OldMachineTerm| {
            synthesize_local_aggregate_field(MachineOperandView::Old(term), &state)
                .map(|raised| diagnostics::describe_contract_expression(&raised))
        };
        assert_eq!(field(&of_b).as_deref(), Some("record->b"));
        assert_eq!(field(&of_heap), None);
    }

    /// An ordinary variable with no minting provenance is named by the
    /// recorded local that held it.
    #[test]
    fn an_unminted_variable_is_named_by_its_recorded_local() {
        let _session = crate::kernel::VerificationSession::enter();
        let _scope = SurfaceSynthesisScope::enter();
        let variable = Variable(1_056_101);
        let recorded = recorded_holding(variable);
        let _points = SynthesisRecordedPointsScope::enter(&recorded);
        let raised = raise(&leaf(variable));
        assert!(
            raised.as_deref().is_some_and(|text| text.contains("saved")),
            "{raised:?}"
        );
    }

    /// Membership selects: a variable a registered load minted is raised
    /// by its load or refused. Here its read is in no state this raise can
    /// see, so it is refused, although a recorded local held it and would
    /// name an unminted variable.
    #[test]
    fn a_load_minted_variable_whose_read_does_not_spell_is_refused() {
        let _session = crate::kernel::VerificationSession::enter();
        let _scope = SurfaceSynthesisScope::enter();
        let cell = Address::new(
            AddressBase::Concrete("provenance-cell".into()),
            AddressOffset::constant(0),
        );
        let memory = ExecutionState::new()
            .with_memory(SymbolicMemory::new().with_block("provenance-cell", 4));
        let site = memory.program_point();
        let variable = crate::kernel::load_variable_for_cell_with_origin(
            &site,
            &cell,
            LoadKind::Int32,
            4,
            &site,
        );
        assert!(crate::kernel::registered_load_for_variable(&variable).is_some());
        let recorded = recorded_holding(variable);
        let _points = SynthesisRecordedPointsScope::enter(&recorded);
        assert_eq!(raise(&leaf(variable)), None);
    }
}

/// A wide written read is named by the holding that holds it, each found
/// from the kernel term's own key, before its structure is spelled.
mod wide_written_holdings {
    use super::*;
    use crate::kernel::{KernelTerm, KernelTermNode, LoadKind, MachineOperandView};

    fn heap_cell(name: &str) -> Address {
        Address::new(
            AddressBase::Concrete(name.into()),
            AddressOffset::constant(0),
        )
    }

    /// The written read of `cell` at `state`'s point, and its wide root.
    fn wide_read(state: &ExecutionState, cell: &Address) -> (OldMachineTerm, KernelTerm) {
        let point = state
            .program_point()
            .point_for_read(cell, LoadKind::Int32)
            .expect("the cell's read");
        let word = crate::kernel::canonical_read_at(&point, cell, LoadKind::Int32).into_word();
        let root = KernelTerm::written_machine_operand_view(
            MachineIntegerType::Int32,
            MachineOperandView::Old(&word),
        );
        assert!(matches!(root.node(), KernelTermNode::WrittenMachine(_)));
        (word, root)
    }

    fn raise_at(root: &KernelTerm, state: &ExecutionState) -> Option<String> {
        raise_kernel_term(root, ParameterBinding::default(), state, &BTreeMap::new())
            .map(|raised| diagnostics::describe_contract_expression(&raised))
    }

    /// Function entry with `value` pointing at the argument cell, whose read
    /// spells as `load<int32>(value)` when no holding names it.
    fn entry_with(_block: &str) -> ExecutionState {
        ExecutionState::new()
            .with_local(
                "value",
                ProgramValue::typed_pointer(argument_cell(), ProgramType::Int32Pointer),
            )
            .begin_function_entry_memory()
    }

    fn argument_cell() -> Address {
        Address::new(AddressBase::ExternalArgument, AddressOffset::constant(0))
    }

    fn region_exit(index: usize) -> ProgramPointSelector {
        ProgramPointSelector::from(ProgramPointRef {
            region: CodeRegionRef::Region(index),
            kind: ProgramPointKind::Exit,
        })
    }

    /// A live local holding the read names it.
    #[test]
    fn a_wide_read_held_by_a_live_local_is_named_by_it() {
        let _session = crate::kernel::VerificationSession::enter();
        let _scope = SurfaceSynthesisScope::enter();
        let cell = argument_cell();
        let state = entry_with("wide-live");
        let (word, root) = wide_read(&state, &cell);
        let state = state.with_local("copy", crate::kernel::int32(word));
        assert_eq!(raise_at(&root, &state).as_deref(), Some("copy"));
    }

    /// A recorded local is found by the read's recorded-local key: the
    /// kernel term and the word it was written from query the index with
    /// one key, the read's load, so both routes find the same local.
    #[test]
    fn a_wide_read_queries_the_recorded_locals_by_its_load() {
        let _session = crate::kernel::VerificationSession::enter();
        let cell = argument_cell();
        let state = entry_with("wide-recorded-local");
        let (word, root) = wide_read(&state, &cell);
        let shared = crate::kernel::recorded_integer_of(MachineOperandView::Shared(&root));
        assert!(matches!(
            shared,
            Some(crate::kernel::RecordedInteger::Read(_, LoadKind::Int32))
        ));
        assert!(shared == crate::kernel::recorded_integer_of(MachineOperandView::Old(&word)));
    }

    /// The reference state's local holding the read names it at that state.
    #[test]
    fn a_wide_read_held_by_a_reference_state_local_is_named_there() {
        let _session = crate::kernel::VerificationSession::enter();
        let _scope = SurfaceSynthesisScope::enter();
        let cell = argument_cell();
        let state = entry_with("wide-reference");
        let (word, root) = wide_read(&state, &cell);
        let reference = state.clone().with_local("kept", crate::kernel::int32(word));
        let _reference = SynthesisReferenceStateScope(
            SYNTHESIS_REFERENCE_STATE.with(|slot| slot.replace(Some((reference, region_exit(2))))),
        );
        assert_eq!(
            raise_at(&root, &state).as_deref(),
            Some("at(region(2).exit, kept)")
        );
    }

    /// A local aggregate's field that a recorded point's memory put the read
    /// in names it at that point, at the cell the point recorded.
    #[test]
    fn a_wide_read_held_in_a_recorded_aggregate_field_is_named_at_its_cell() {
        let _session = crate::kernel::VerificationSession::enter();
        let _scope = SurfaceSynthesisScope::enter();
        let cell = heap_cell("wide-aggregate-source");
        let slot = Address::new(
            AddressBase::Concrete("local:wide-aggregate".into()),
            AddressOffset::constant(0),
        );
        let layout = crate::kernel::AggregateLayout::new(
            8,
            4,
            vec![
                crate::kernel::AggregateField::new("a", 0, ProgramType::Int32),
                crate::kernel::AggregateField::new("b", 4, ProgramType::Int32),
            ],
        );
        let entry = ExecutionState::new()
            .with_memory(
                SymbolicMemory::new()
                    .with_block("wide-aggregate-source", 4)
                    .with_block("local:wide-aggregate", 8),
            )
            .begin_function_entry_memory();
        let (word, root) = wide_read(&entry, &cell);
        let with_record = |memory: SymbolicMemory| {
            ExecutionState::new()
                .with_memory(memory)
                .with_aggregate_local("record", layout.clone(), slot.clone())
        };
        let held = entry.memory().clone().store(
            slot.with_offset(AddressOffset::constant(4)),
            crate::kernel::int32(word),
        );
        let mut recorded = RecordedStates::new();
        recorded.insert(region_exit(0), with_record(entry.memory().clone()));
        recorded.insert(region_exit(1), with_record(held));
        let _points = SynthesisRecordedPointsScope::enter(&recorded);
        assert_eq!(
            raise_at(&root, &with_record(SymbolicMemory::new())).as_deref(),
            Some("at(region(1).exit, record->b)")
        );
    }

    /// With no holding, the read is spelled as the read it is.
    #[test]
    fn an_unheld_wide_read_is_spelled_at_its_version_point() {
        let _session = crate::kernel::VerificationSession::enter();
        let _scope = SurfaceSynthesisScope::enter();
        let cell = argument_cell();
        let state = entry_with("wide-unheld");
        let (_, root) = wide_read(&state, &cell);
        assert_eq!(
            raise_at(&root, &state).as_deref(),
            Some("load<int32>(value)")
        );
    }
}

/// The written-slot arm's last fallback raises the slot's old word through
/// `raise_old_word`, which imports it again. That import never yields a
/// written slot, so raising ends instead of re-entering the same arm.
#[test]
fn a_written_slot_raises_its_old_word_without_reentering_itself() {
    let _session = crate::kernel::VerificationSession::enter();
    let _scope = SurfaceSynthesisScope::enter();
    let variable = Variable(1_017_301);
    let bound = BTreeMap::from([(variable, SurfaceBinder::from("x"))]);
    let format = MachineIntegerType::Int64;
    for word in [OldMachineTerm::PureFunctionApplication {
        name: "opaque_word".into(),
        arguments: vec![OldMachineTerm::var(variable)],
    }] {
        let slot = crate::kernel::KernelTerm::written_machine_operand_view(
            format,
            MachineOperandView::Old(&word),
        );
        assert!(
            matches!(
                slot.node(),
                crate::kernel::KernelTermNode::WrittenMachine(_)
            ),
            "{word:?} is held in a written slot"
        );
        let imported = crate::kernel::KernelTermImport::default().machine(format, &word);
        assert!(!matches!(
            imported.node(),
            crate::kernel::KernelTermNode::WrittenMachine(_)
        ));
        let raised = raise_kernel_term(
            &slot,
            ParameterBinding::default(),
            &ExecutionState::new(),
            &bound,
        );
        assert!(raised.is_some(), "{word:?} raises from its written slot");
        assert_eq!(
            raise_old_word(
                Some(format),
                &word,
                ParameterBinding::default(),
                &ExecutionState::new(),
                &bound
            ),
            raised
        );
    }
}

/// An unbound boolean variable is spelled only by a holding of its byte.
/// Its byte cast imports to the kernel cast of the same variable, which
/// raises back through the boolean branch; with no holding, both routes
/// refuse instead of re-entering each other.
#[test]
fn an_unbound_boolean_variable_without_a_holding_is_refused_without_reentering() {
    let _session = crate::kernel::VerificationSession::enter();
    let _scope = SurfaceSynthesisScope::enter();
    let variable = Variable(0);
    let condition = StoredConditionTerm::variable(variable);
    let state = ExecutionState::new();
    let unbound = BTreeMap::new();
    assert_eq!(
        synthesize_surface_bool(
            condition.operand_view(),
            ParameterBinding::default(),
            &state,
            &unbound
        ),
        None
    );
    let byte = OldMachineTerm::bool_cast_stored(MachineIntegerType::UInt8, condition.clone());
    assert_eq!(
        raise_old_word(
            Some(MachineIntegerType::UInt8),
            &byte,
            ParameterBinding::default(),
            &state,
            &unbound
        ),
        None
    );
    let bound = BTreeMap::from([(variable, SurfaceBinder::from("flag"))]);
    assert!(
        synthesize_surface_bool(
            condition.operand_view(),
            ParameterBinding::default(),
            &state,
            &bound
        )
        .is_some()
    );
}
