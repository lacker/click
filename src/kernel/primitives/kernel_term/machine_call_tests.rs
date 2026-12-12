use super::*;

/// Builds the exact and indexed widened mixed calls of
/// `cast_of_equal_mixed_calls_keeps_each_written_array_read` in a fresh
/// session and returns their cast roots.
fn widened_exact_mixed_call_roots() -> [KernelTerm; 2] {
    let point = ProgramPoint::starting_at(&SymbolicMemory::new());
    let address = Address::symbolic(Variable(995_805));
    [point.clone().for_exact_read(), point.for_indexed_cell_read()].map(|at| {
        let call = SharedMachineIntegerTerm::intern(
            MachineIntegerType::Int32,
            OldMachineTerm::ClickFunctionApplication {
                name: "fingerprinted_array_element".into(),
                arguments: vec![
                    PureFunctionArgument::Integer(IntegerTerm::constant_i64(4).into()),
                    PureFunctionArgument::ArrayRef {
                        point: Some(at),
                        pointer: ProgramValue::Pointer(Pointer::new(
                            address.clone(),
                            ProgramType::Int32Pointer,
                        )),
                        element_type: ProgramType::Int32,
                    },
                ], declared: crate::kernel::DeclaredResultType::int32(),
            },
        );
        call.cast_operand(MachineIntegerType::Int64)
            .shared_operand()
            .expect("retained cast root")
            .clone()
    })
}

#[test]
fn exact_producer_fingerprints_do_not_depend_on_allocation_addresses() {
    let first = {
        let _session = crate::kernel::VerificationSession::enter();
        widened_exact_mixed_call_roots()
    };
    // The first session's producers stay alive, so the second session's
    // producers are new allocations at other addresses.
    let _session = crate::kernel::VerificationSession::enter();
    let second = widened_exact_mixed_call_roots();
    let producer = |root: &KernelTerm| {
        let (_, _, _, MachineOperandView::Shared(operand)) =
            MachineOperandView::Shared(root).cast().expect("retained cast")
        else {
            panic!("retained cast operand");
        };
        let KernelTermNode::MachineObservationInput {
            observation,
            exact: true,
            ..
        } = operand.node()
        else {
            panic!("exact mixed call observation");
        };
        observation.captured_machine_application().unwrap().payload_id()
    };
    assert_ne!(producer(&first[0]), producer(&second[0]));
    assert_ne!(first[0], second[0]);
    assert_eq!(
        first.each_ref().map(KernelTerm::fingerprint),
        second.each_ref().map(KernelTerm::fingerprint),
        "a fingerprint depends on content and creation order, never on an address"
    );
}

#[test]
fn cast_of_equal_mixed_calls_keeps_each_written_array_read() {
    let _session = crate::kernel::VerificationSession::enter();
    let format = MachineIntegerType::Int32;
    let destination = MachineIntegerType::Int64;
    let point = ProgramPoint::starting_at(&SymbolicMemory::new());
    let address = Address::symbolic(Variable(995_804));
    let make = |at| {
        SharedMachineIntegerTerm::intern(
            format,
            OldMachineTerm::ClickFunctionApplication {
                name: "cast_observed_array_element".into(),
                arguments: vec![
                    PureFunctionArgument::Integer(IntegerTerm::constant_i64(4).into()),
                    PureFunctionArgument::ArrayRef {
                        point: Some(at),
                        pointer: ProgramValue::Pointer(Pointer::new(
                            address.clone(),
                            ProgramType::Int32Pointer,
                        )),
                        element_type: ProgramType::Int32,
                    },
                ], declared: crate::kernel::DeclaredResultType::int32(),
            },
        )
    };
    let points = [
        point.clone().for_exact_read(),
        point.for_indexed_cell_read(),
    ];
    let calls = points.each_ref().map(|point| make(point.clone()));
    assert_eq!(calls[0], calls[1]);
    let exports = KernelTermExport::machine_export_count();
    let casts = calls.each_ref().map(|call| call.cast_operand(destination));
    let numeric = casts.each_ref().map(|cast| {
        let root = cast.shared_operand().expect("retained cast root");
        SharedMachineIntegerTerm::observe_shared(destination, root.clone()).unwrap()
    });
    assert_eq!(numeric[0], numeric[1]);
    for ((call, cast), point) in calls.iter().zip(&casts).zip(&points) {
        let (_, from, to, MachineOperandView::Shared(operand)) =
            cast.operand_view().cast().unwrap()
        else {
            panic!("retained cast");
        };
        assert_eq!((from, to), (format, destination));
        let KernelTermNode::MachineObservationInput {
            observation,
            exact: true,
            ..
        } = operand.node()
        else {
            panic!("exact mixed call observation");
        };
        let producer = observation.captured_machine_application().unwrap();
        assert!(std::ptr::eq(
            producer,
            call.captured_machine_application().unwrap()
        ));
        assert_eq!(producer.name(), "cast_observed_array_element");
        let PureFunctionArgument::ArrayRef {
            point: Some(selected),
            pointer: ProgramValue::Pointer(pointer),
            element_type,
        } = producer.argument(1)
        else {
            panic!("selected array descriptor");
        };
        assert!(selected.written_read_key() == point.written_read_key());
        assert_eq!(pointer.address(), &address);
        assert_eq!(*element_type, ProgramType::Int32);
        assert!(!producer.has_native_call_output());
    }
    assert_eq!(KernelTermExport::machine_export_count(), exports);
    for (cast, point) in casts.iter().zip(&points) {
        let OldMachineTerm::Cast { value, .. } = cast.value() else {
            panic!("written widening cast");
        };
        let OldMachineTerm::ClickFunctionApplication { name, arguments, .. } = value.as_ref() else {
            panic!("written mixed call");
        };
        assert_eq!(name, "cast_observed_array_element");
        let PureFunctionArgument::ArrayRef {
            point: Some(selected),
            ..
        } = &arguments[1]
        else {
            panic!("written array descriptor");
        };
        assert!(selected.written_read_key() == point.written_read_key());
    }
}

#[test]
fn machine_call_roots_preserve_types_arguments_and_native_roundtrips() {
    let _session = crate::kernel::VerificationSession::enter();
    let input = KernelTerm::variable(KernelType::Program(ProgramType::UInt32), Variable(995800));
    let native = SharedPureApplication::intern_fixture(
        "f".into(),
        vec![PureFunctionArgument::Value(ProgramValue::UInt32(
            crate::kernel::RetainedUInt32::from_written_word(OldMachineTerm::var(Variable(995800))),
        ))],
    );
    let retained = SharedPureApplication::intern_fixture(
        "f".into(),
        vec![PureFunctionArgument::SharedMachine(
            SharedMachineIntegerTerm::from_shared(MachineIntegerType::UInt32, input.clone())
                .unwrap(),
        )],
    );
    let mut roots = Vec::new();
    for format in [
        MachineIntegerType::Int8,
        MachineIntegerType::UInt8,
        MachineIntegerType::Int16,
        MachineIntegerType::UInt16,
        MachineIntegerType::Int32,
        MachineIntegerType::UInt32,
        MachineIntegerType::Int64,
        MachineIntegerType::UInt64,
        MachineIntegerType::Int128,
        MachineIntegerType::UInt128,
    ] {
        let exports = KernelTermExport::machine_export_count();
        let root = KernelTermImport::default().machine_call(format, &native);
        assert_eq!(
            root,
            KernelTermImport::default().machine_call(format, &retained)
        );
        assert_eq!(root.ty(), &KernelType::Program(format.program_type()));
        assert_eq!(root.children(), std::slice::from_ref(&input));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert_eq!(
            KernelTermExport::machine(&root).unwrap(),
            OldMachineTerm::ClickFunctionApplication {
                name: "f".into(),
                arguments: native.arguments().to_vec(), declared: crate::kernel::DeclaredResultType::int32(),
            }
        );
        assert!(root.is_shared_machine_operand());
        roots.push(root);
    }
    for (i, a) in roots.iter().enumerate() {
        for b in &roots[i + 1..] {
            assert_ne!(a, b);
        }
    }
    let other = SharedPureApplication::intern_fixture("g".into(), native.arguments().to_vec());
    assert_ne!(
        roots[4],
        KernelTermImport::default().machine_call(MachineIntegerType::Int32, &other)
    );
}

#[test]
fn mixed_call_construction_reuses_retained_match_arguments() {
    let _session = crate::kernel::VerificationSession::enter();
    let result = MachineIntegerType::Int32;
    for format in [
        MachineIntegerType::Int32,
        MachineIntegerType::Int128,
        MachineIntegerType::UInt128,
    ] {
        let scrutinee = KernelMatch::test_scrutinee(vec![]);
        let written = OldMachineTerm::AlgebraicMatch {
            scrutinee: Box::new(scrutinee),
            arms: vec![AlgebraicBitvectorMatchArm {
                variant: "Arm".into(),
                bindings: vec![],
                binding_names: Default::default(),
                body: OldMachineTerm::var(Variable(996_108)),
            }],
        };
        let arguments = vec![
            PureFunctionArgument::Value(
                format
                    .value_from_term(written)
                    .expect("test value admits its written operand"),
            ),
            PureFunctionArgument::Integer(IntegerTerm::constant_i64(7).into()),
        ];
        let application = SharedPureApplication::intern_fixture("use_match".into(), arguments.clone());
        let producer = application
            .written_machine_argument(0)
            .unwrap()
            .root()
            .unwrap();
        let before = (
            KernelTermExport::machine_export_count(),
            KernelMatch::scalar_output_count(),
        );
        let normal = KernelTermImport::default().machine_call(result, &application);
        let exact = KernelTermImport::for_exact_field_inputs().machine_call(result, &application);
        assert_eq!(normal.children()[0], *producer);
        assert_eq!(exact.children()[0], *producer);
        assert!(!application.has_native_call_output());
        assert_eq!(
            (
                KernelTermExport::machine_export_count(),
                KernelMatch::scalar_output_count()
            ),
            before
        );
        for call in [normal, exact] {
            assert_eq!(
                KernelTermExport::machine(&call).unwrap(),
                OldMachineTerm::ClickFunctionApplication {
                    name: "use_match".into(),
                    arguments: arguments.clone(), declared: crate::kernel::DeclaredResultType::int32(),
                }
            );
        }
    }
}

#[test]
fn mixed_call_construction_borrows_boxed_word_call_producers() {
    let _session = crate::kernel::VerificationSession::enter();
    let result = MachineIntegerType::UInt64;
    let snapshot = ProgramPoint::starting_at(&SymbolicMemory::new()).for_exact_read();
    let cell = Address::symbolic(Variable(996_109));
    let source = OldMachineTerm::read_named(snapshot.clone(), cell.clone(), LoadKind::UInt16);
    let bare = Variable(996_110);
    let nested = OldMachineTerm::PureFunctionApplication {
        name: "unsized_child".into(),
        arguments: vec![OldMachineTerm::var(bare), source.clone()],
    };
    let literal = OldMachineTerm::narrow_constant(MachineIntegerType::UInt16, 6);
    for (words, has_unsized_child) in [(vec![literal], false), (vec![nested, source], true)] {
        let word = OldMachineTerm::PureFunctionApplication {
            name: "boxed_word_call".into(),
            arguments: words,
        };
        let arguments = vec![
            PureFunctionArgument::Value(crate::kernel::int32(word)),
            PureFunctionArgument::Integer(IntegerTerm::constant_i64(7).into()),
        ];
        let application = SharedPureApplication::intern_fixture("mixed_caller".into(), arguments.clone());
        let producer = application
            .written_machine_argument(0)
            .unwrap()
            .root()
            .unwrap();
        let exports = KernelTermExport::machine_export_count();
        let normal = KernelTermImport::default().machine_call(result, &application);
        let exact = KernelTermImport::for_exact_field_inputs().machine_call(result, &application);
        for call in [&normal, &exact] {
            let arg = &call.children()[0];
            assert_eq!(arg, producer);
            assert_eq!(arg.ty(), &KernelType::Program(ProgramType::Int32));
            let (name, slots) = MachineOperandView::Shared(arg).word_call().unwrap();
            assert_eq!(name, "boxed_word_call");
            if has_unsized_child {
                let (carrier, selected) = slots.argument(1).unwrap();
                assert_eq!(carrier, None);
                let (point, address, kind) = selected.written_read_point().unwrap();
                assert!(point.written_read_key() == snapshot.written_read_key());
                assert_eq!((address, kind), (cell.clone(), LoadKind::UInt16));
                let (format, nested_name, children) = slots.nested_call(0).unwrap();
                assert_eq!((format, nested_name), (None, "unsized_child"));
                let (format, variable) = children.argument(0).unwrap();
                assert_eq!((format, variable.variable()), (None, Some(&bare)));
                let MachineCallWords::Written(written) = &slots else {
                    panic!("written slots of the unsized child");
                };
                let WrittenWordSlot::Call(nested) = &written[0] else {
                    panic!("unsized child call");
                };
                let (_, [_, WrittenWordSlot::Read(_, read_output)]) = nested.parts() else {
                    panic!("bare argument and a read sibling");
                };
                assert!(!nested.has_native_output());
                assert!(read_output.get().is_none());
            } else {
                let (format, argument) = slots.argument(0).unwrap();
                assert_eq!(format, Some(MachineIntegerType::UInt16));
                assert_eq!(
                    argument.written_literal_bits(),
                    Some((MachineIntegerType::UInt16, 6))
                );
            }
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(!application.has_native_call_output());
        assert!(!application.has_written_scalar_argument_output(0));
        for call in [normal, exact] {
            assert_eq!(
                KernelTermExport::machine(&call).unwrap(),
                OldMachineTerm::ClickFunctionApplication {
                    name: application.name().into(),
                    arguments: arguments.clone(), declared: crate::kernel::DeclaredResultType::int32(),
                }
            );
        }
    }
}

#[test]
fn machine_call_roots_preserve_opaque_producer_payloads() {
    let _session = crate::kernel::VerificationSession::enter();
    let pointer = Pointer::new(
        Address::symbolic(Variable(995801)),
        ProgramType::VoidPointer,
    );
    let application = SharedPureApplication::intern_fixture(
        "pointer_arg".into(),
        vec![PureFunctionArgument::Value(ProgramValue::Pointer(
            pointer.clone(),
        ))],
    );
    let format = MachineIntegerType::Int32;
    let root = KernelTermImport::default().machine_call(format, &application);
    assert_eq!(
        root,
        KernelTermImport::default().machine_call(format, &application)
    );
    let class = crate::kernel::effective_type::CAccessClass::Scalar(
        crate::kernel::effective_type::CScalarClass::Long,
    );
    let second = SharedPureApplication::intern_fixture(
        application.name().into(),
        vec![PureFunctionArgument::Value(ProgramValue::Pointer(
            pointer
                .clone()
                .with_declared_object_class(Some(class.clone())),
        ))],
    );
    assert_eq!(application, second, "semantic identity");
    assert_ne!(
        root,
        KernelTermImport::default().machine_call(format, &second),
        "distinct exact producer payloads"
    );
    let second_root = KernelTermImport::default().machine_call(format, &second);
    for (call, producer) in [(&root, &application), (&second_root, &second)] {
        assert!(std::ptr::eq(
            call.machine_conversion_leaf().unwrap(),
            producer.native_call(),
        ));
    }
    for (call, expected) in [(&root, None), (&second_root, Some(class))] {
        let OldMachineTerm::ClickFunctionApplication { arguments, .. } =
            KernelTermExport::machine(call).unwrap()
        else {
            panic!()
        };
        let PureFunctionArgument::Value(ProgramValue::Pointer(pointer)) = &arguments[0] else {
            panic!()
        };
        assert_eq!(pointer.object_class(), expected);
    }
    drop(application);
    let OldMachineTerm::ClickFunctionApplication { arguments, .. } =
        KernelTermExport::machine(&root).unwrap()
    else {
        panic!()
    };
    assert_eq!(
        arguments,
        vec![PureFunctionArgument::Value(ProgramValue::Pointer(pointer))]
    );
}

#[test]
fn machine_call_argument_order_and_read_states_remain_distinct() {
    let _session = crate::kernel::VerificationSession::enter();
    let pointer = Address::symbolic(Variable(995802));
    let before = crate::kernel::intern_memory(SymbolicMemory::new());
    let after = crate::kernel::intern_memory(
        SymbolicMemory::new().store(pointer.clone(), ProgramValue::Int32(crate::kernel::RetainedInt32::from_written_word(7u32.into()))),
    );
    let calls = [before, after].map(|memory| {
        SharedPureApplication::intern_fixture(
            "read_arg".into(),
            vec![PureFunctionArgument::Value(crate::kernel::int32(
                OldMachineTerm::read_named(
                    ProgramPoint::at(&memory),
                    Box::new(pointer.clone()),
                    LoadKind::Int32,
                ),
            ))],
        )
    });
    let roots = calls
        .map(|call| KernelTermImport::default().machine_call(MachineIntegerType::Int32, &call));
    assert_ne!(roots[0], roots[1]);
    let args = [1u32, 2].map(|x| PureFunctionArgument::Value(ProgramValue::Int32(crate::kernel::RetainedInt32::from_written_word(x.into()))));
    let a = SharedPureApplication::intern_fixture("ordered".into(), args.to_vec());
    let b = SharedPureApplication::intern_fixture("ordered".into(), args.into_iter().rev().collect());
    assert_ne!(
        KernelTermImport::default().machine_call(MachineIntegerType::Int32, &a),
        KernelTermImport::default().machine_call(MachineIntegerType::Int32, &b)
    );
}

mod scaling_tests {
    include!("../../../scaling_tests/kernel/primitives/kernel_term_machine_calls.rs");
}

#[test]
fn common_call_numeric_identity_matches_native_without_changing_payloads() {
    let _session = crate::kernel::VerificationSession::enter();
    for format in [
        MachineIntegerType::Int8,
        MachineIntegerType::UInt8,
        MachineIntegerType::Int16,
        MachineIntegerType::UInt16,
        MachineIntegerType::Int32,
        MachineIntegerType::UInt32,
        MachineIntegerType::Int64,
        MachineIntegerType::UInt64,
        MachineIntegerType::Int128,
        MachineIntegerType::UInt128,
    ] {
        let application = SharedPureApplication::intern_fixture(
            "numeric_call".into(),
            vec![PureFunctionArgument::Value(ProgramValue::UInt32(
                crate::kernel::RetainedUInt32::from_written_word(OldMachineTerm::var(Variable(995820))),
            ))],
        );
        let root = KernelTermImport::default().machine_call(format, &application);
        let native = OldMachineTerm::ClickFunctionApplication {
            name: application.name().into(),
            arguments: application.arguments().to_vec(), declared: crate::kernel::DeclaredResultType::int32(),
        };
        let exports = KernelTermExport::machine_export_count();
        assert_eq!(
            SharedMachineIntegerTerm::observe_shared(format, root.clone()).unwrap(),
            SharedMachineIntegerTerm::intern(format, native.clone())
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(matches!(root.node(), KernelTermNode::Call { .. }));
        assert_eq!(KernelTermExport::machine(&root).unwrap(), native);
    }
}

#[test]
fn native_call_import_before_shared_production_keeps_argument_handles() {
    for warm in [false, true] {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let argument = crate::kernel::binary_node!(
            Int32,
            Add,
            OldMachineTerm::var(Variable(995942)),
            OldMachineTerm::constant(1)
        );
        let application = SharedPureApplication::intern_fixture(
            "native_then_shared".into(),
            vec![PureFunctionArgument::Value(crate::kernel::int32(argument))],
        );
        let imported = KernelTermImport::default().machine_call(format, &application);
        if warm {
            imported.machine_conversion_leaf().unwrap();
        }
        let child = imported.children()[0].clone();
        let retained = SharedPureApplication::intern_fixture(
            application.name().into(),
            vec![PureFunctionArgument::SharedMachine(
                SharedMachineIntegerTerm::from_shared(format, child.clone()).unwrap(),
            )],
        );
        let exports = KernelTermExport::machine_export_count();
        let produced = KernelTermImport::default().machine_call(format, &retained);
        assert_eq!(imported, produced);
        let OldMachineTerm::ClickFunctionApplication { arguments, .. } =
            produced.machine_conversion_leaf().unwrap()
        else {
            panic!()
        };
        let [PureFunctionArgument::SharedMachine(argument)] = arguments.as_slice() else {
            panic!("an earlier native input must not materialize a retained prefix");
        };
        assert_eq!(argument.shared_operand(), Some(&child));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}

#[test]
fn call_argument_fingerprints_do_not_depend_on_producer_addresses() {
    let build = || {
        let application = SharedPureApplication::intern_fixture(
            "fingerprinted_argument".into(),
            vec![PureFunctionArgument::Value(ProgramValue::UInt32(
                crate::kernel::RetainedUInt32::from_written_word(OldMachineTerm::var(Variable(
                    995_806,
                ))),
            ))],
        );
        let argument = KernelTerm::written_call_argument(&application, 0);
        (application, argument)
    };
    let first = {
        let _session = crate::kernel::VerificationSession::enter();
        build()
    };
    // The first producer stays alive, so the second is a new allocation.
    let _session = crate::kernel::VerificationSession::enter();
    let second = build();
    assert_ne!(first.0.payload_id(), second.0.payload_id());
    assert_ne!(first.1, second.1, "each producer's argument stays distinct");
    assert_eq!(
        first.1.fingerprint(),
        second.1.fingerprint(),
        "a fingerprint depends on content and creation order, never on an address"
    );
}

#[test]
fn address_index_fingerprints_do_not_depend_on_index_addresses() {
    let build = || {
        let index = SharedMachineIntegerTerm::intern(
            MachineIntegerType::Int32,
            OldMachineTerm::var(Variable(995_807)),
        );
        // The node an offset retains for an index without a shared root.
        let root = KernelTerm::intern(
            KernelType::Program(ProgramType::Int32),
            KernelTermNode::WrittenMachine(KernelWrittenMachine {
                format: MachineIntegerType::Int32,
                source: WrittenMachineSource::AddressIndex(index),
            }),
        );
        root.fingerprint()
    };
    let first = {
        let _session = crate::kernel::VerificationSession::enter();
        build()
    };
    // The first index is gone; hold unrelated allocations so the same
    // content is interned again at another address.
    let _session = crate::kernel::VerificationSession::enter();
    let ballast = (0..4096u64)
        .map(|value| (Arc::new([value; 4]), Arc::new([value; 16]), Arc::new([value; 64])))
        .collect::<Vec<_>>();
    assert_eq!(
        first,
        build(),
        "a fingerprint depends on content, never on an address"
    );
    drop(ballast);
}

#[test]
fn exact_imports_and_native_descriptors_hash_creation_order_not_addresses() {
    let build = || {
        let import = KernelTerm::owned_imported_scalar(
            ProgramType::Int32,
            OldMachineTerm::var(Variable(995_808)),
        );
        let descriptor = KernelTerm::native_descriptor(PureFunctionArgument::Integer(
            IntegerTerm::constant_i64(7).into(),
        ));
        (import, descriptor)
    };
    let first = {
        let _session = crate::kernel::VerificationSession::enter();
        build()
    };
    // The first session's inputs stay alive, so the second session's inputs
    // are new allocations at other addresses.
    let _session = crate::kernel::VerificationSession::enter();
    let second = build();
    assert!(matches!(first.0.node(), KernelTermNode::ImportedScalar(_)));
    assert!(matches!(first.1.node(), KernelTermNode::NativeDescriptor(_)));
    assert_ne!(first.0, second.0, "each exact import stays distinct");
    assert_ne!(first.1, second.1, "each descriptor stays distinct");
    assert_eq!(
        [first.0.fingerprint(), first.1.fingerprint()],
        [second.0.fingerprint(), second.1.fingerprint()],
        "a fingerprint depends on content and creation order, never on an address"
    );
}

#[test]
fn held_count_fingerprints_follow_creation_order_not_addresses() {
    let build = || {
        let application = SharedPureApplication::intern_fixture(
            "fingerprinted_count".into(),
            vec![PureFunctionArgument::Integer(
                IntegerTerm::constant_i64(3).into(),
            )],
        );
        let count = OldMachineTerm::PureApplicationCount(application.clone());
        let fingerprint = crate::kernel::primitives::memory_state::held_term_fingerprint(&count);
        (application, fingerprint)
    };
    let first = {
        let _session = crate::kernel::VerificationSession::enter();
        build()
    };
    // The first producer stays alive, so the second is a new allocation.
    let _session = crate::kernel::VerificationSession::enter();
    let second = build();
    assert_ne!(first.0.payload_id(), second.0.payload_id());
    assert_eq!(
        first.1, second.1,
        "a held count's bucket depends on creation order, never on an address"
    );
}

#[test]
fn pointer_value_fingerprints_follow_creation_order_not_addresses() {
    let build = || {
        let pointer = Pointer::new(
            Address::symbolic(Variable(995_809)),
            ProgramType::Int32Pointer,
        );
        KernelTerm::shared_pointer_value(pointer.into_shared())
    };
    let first = {
        let _session = crate::kernel::VerificationSession::enter();
        build()
    };
    // The first pointer stays alive, so the second is a new allocation.
    let _session = crate::kernel::VerificationSession::enter();
    let second = build();
    assert!(matches!(first.node(), KernelTermNode::Pointer(_)));
    assert_ne!(first, second, "each pointer value stays distinct");
    assert_eq!(
        first.fingerprint(),
        second.fingerprint(),
        "a pointer value's fingerprint depends on creation order, never on an address"
    );
}

#[test]
fn load_based_read_hashes_follow_load_ids_not_addresses() {
    use std::hash::{Hash, Hasher};
    let build = || {
        let point = ProgramPoint::starting_at(&SymbolicMemory::new()).for_exact_read();
        let load = Load::at(point.clone(), &Address::symbolic(Variable(995_810)));
        let read = KernelMemoryRead::at(point, &load.address());
        // The read's hash less its point's key: a legacy point's key holds
        // its arena's token, which counts sessions, not addresses.
        let (_, address) = read.parts();
        let mut hasher = std::collections::hash_map::DefaultHasher::new();
        address.hash(&mut hasher);
        address.atom().hash_block_payload(&mut hasher);
        (load, hasher.finish())
    };
    let first = {
        let _session = crate::kernel::VerificationSession::enter();
        build()
    };
    // The first load stays alive, so the second is a new allocation.
    let _session = crate::kernel::VerificationSession::enter();
    let second = build();
    assert_ne!(first.0.payload_id(), second.0.payload_id());
    assert_eq!(
        first.1, second.1,
        "a load-based read's address hashes its load's id, never an address"
    );
}

/// Click call roots over the exact and indexed selections of one array
/// argument, and a written scalar read, built in the current session.
fn session_built_read_roots() -> [KernelTerm; 3] {
    let point = ProgramPoint::starting_at(&SymbolicMemory::new());
    let address = Address::symbolic(Variable(995_806));
    let [exact, indexed] =
        [point.clone().for_exact_read(), point.clone().for_indexed_cell_read()].map(|at| {
            let application = SharedPureApplication::intern_carried(
                "session_fingerprinted_element".into(),
                vec![
                    PureFunctionArgument::Integer(IntegerTerm::constant_i64(4).into()),
                    PureFunctionArgument::ArrayRef {
                        point: Some(at),
                        pointer: ProgramValue::Pointer(Pointer::new(
                            address.clone(),
                            ProgramType::Int32Pointer,
                        )),
                        element_type: ProgramType::Int32,
                    },
                ],
                crate::kernel::DeclaredResultType::int32(),
            );
            KernelTermImport::default().machine_call(MachineIntegerType::Int32, &application)
        });
    let load = KernelTerm::scalar_read_descriptor(
        MachineIntegerType::Int32,
        &ProgramPoint::at(&crate::kernel::intern_memory(SymbolicMemory::new())),
        &Address::symbolic(Variable(995_807)),
        LoadKind::Int32,
    )
    .expect("written scalar read");
    assert!(matches!(load.node(), KernelTermNode::MemoryLoad { .. }));
    [exact, indexed, load]
}

/// 50 Click call roots that share nothing with [`session_built_read_roots`].
fn unrelated_call_roots() -> Vec<KernelTerm> {
    (0..50)
        .map(|index| {
            KernelTermImport::default().machine_call(
                MachineIntegerType::Int32,
                &SharedPureApplication::intern_carried(
                    format!("unrelated_{index}"),
                    vec![PureFunctionArgument::Integer(
                        IntegerTerm::constant_i64(index).into(),
                    )],
                    crate::kernel::DeclaredResultType::int32(),
                ),
            )
        })
        .collect()
}

#[test]
fn read_root_fingerprints_do_not_depend_on_earlier_sessions() {
    let fingerprints = |roots: &[KernelTerm; 3]| roots.each_ref().map(KernelTerm::fingerprint);
    let first = {
        let _session = crate::kernel::VerificationSession::enter();
        session_built_read_roots()
    };
    assert!(matches!(first[0].node(), KernelTermNode::Call { .. }));
    // The same construction in a later session, while the first session's
    // roots stay alive.
    let second = {
        let _session = crate::kernel::VerificationSession::enter();
        session_built_read_roots()
    };
    assert_eq!(
        fingerprints(&first),
        fingerprints(&second),
        "a fingerprint depends on content and creation order, never on an earlier session"
    );
    // A session that built unrelated roots advances every arena token.
    let _unrelated = {
        let _session = crate::kernel::VerificationSession::enter();
        unrelated_call_roots()
    };
    let _session = crate::kernel::VerificationSession::enter();
    assert_eq!(fingerprints(&first), fingerprints(&session_built_read_roots()));
    // A written read hashes no creation number, so unrelated roots built
    // earlier in its own session leave its fingerprint unchanged.
    let _keep = unrelated_call_roots();
    assert_eq!(session_built_read_roots()[2].fingerprint(), first[2].fingerprint());
}
