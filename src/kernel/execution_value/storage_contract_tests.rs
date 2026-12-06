use super::*;
use crate::kernel::VerificationSession;
use std::hash::{Hash, Hasher};

fn hash(value: &impl Hash) -> u64 {
    let mut state = std::collections::hash_map::DefaultHasher::new();
    value.hash(&mut state);
    state.finish()
}

#[test]
fn captured_machine_call_keys_leave_each_complete_written_output_cold() {
    for exact_first in [false, true] {
        let _session = VerificationSession::enter();
        let point = ExecutionState::new()
            .begin_function_entry_memory()
            .program_point();
        let pointer = ProgramValue::Pointer(Pointer::new(
            Address::symbolic(Variable(998915)),
            ProgramType::Int32Pointer,
        ));
        let keys = [exact_first, !exact_first].map(|exact| {
            let point = if exact {
                point.clone().for_exact_read()
            } else {
                point.clone().for_indexed_cell_read()
            };
            let arguments = vec![
                PureFunctionArgument::Value(ProgramValue::Float64(
                    OldMachineTerm::uint64_constant(0x7ff8_0000_0000_0021),
                )),
                PureFunctionArgument::ArrayRef {
                    point: Some(point.clone()),
                    pointer: pointer.clone(),
                    element_type: ProgramType::Int32,
                },
            ];
            let application =
                SharedPureApplication::intern("stored_capture".into(), arguments.clone());
            let root =
                KernelTermImport::default().machine_call(MachineIntegerType::Int32, &application);
            assert_eq!(
                root.captured_machine_application().unwrap().payload_id(),
                application.payload_id()
            );
            let key = storage_keys::ProgramStorageKey::for_value(&ExecutionValue::from(root));
            let expected = storage_keys::ProgramStorageKey::native(&ProgramValue::Int32(
                OldMachineTerm::ClickFunctionApplication {
                    name: "stored_capture".into(),
                    arguments,
                },
            ));
            assert_eq!(key.cmp(&expected), std::cmp::Ordering::Equal);
            assert_eq!(hash(&key), hash(&expected));
            let (output, work) =
                crate::instrumentation::measure_deterministic_work(|| application.native_call());
            assert!(
                work > 0,
                "construct the complete output only on explicit request"
            );
            let OldMachineTerm::ClickFunctionApplication { arguments, .. } = output else {
                panic!("written machine call");
            };
            let PureFunctionArgument::ArrayRef {
                point: Some(selected),
                ..
            } = &arguments[1]
            else {
                panic!("selected array read");
            };
            assert!(selected.written_read_key() == point.written_read_key());
            key
        });
        assert_eq!(keys[0], keys[1]);
    }
}

#[test]
fn stored_float_words_keep_exact_literal_bits_and_the_selected_operation() {
    let _session = VerificationSession::enter();
    for (format, carrier, bits) in [
        (
            KernelFloatType::Float32,
            MachineIntegerType::UInt32,
            0x7fc0_0001u128,
        ),
        (
            KernelFloatType::Float64,
            MachineIntegerType::UInt64,
            0x7ff8_0000_0000_0001,
        ),
    ] {
        let literal = OldMachineTerm::literal_word(carrier, bits);
        let operation = format.written_negate(&literal);
        let OldMachineTerm::FloatArithmetic(selected) = &operation else {
            panic!("float operation")
        };
        let root = selected.root();
        for word in [operation, literal, OldMachineTerm::var(Variable(997550))] {
            let original = match format {
                KernelFloatType::Float32 => ProgramValue::Float32(word),
                KernelFloatType::Float64 => ProgramValue::Float64(word),
            };
            let stored = RetainedProgramValue::from(original.clone());
            let recorded = stored.root().expect("typed float producer");
            if matches!(recorded.node(), KernelTermNode::FloatNegate { .. }) {
                assert_eq!(recorded.id(), root.id());
            }
            assert_eq!(stored.storage_key(), &ProgramStorageKey::native(&original));
            assert_eq!(stored.old_form(), &original);
        }
    }
}

#[test]
fn opaque_float_storage_keys_keep_the_selected_conditional_read() {
    for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
        for exact_first in [false, true] {
            let _session = VerificationSession::enter();
            let point = ExecutionState::new()
                .begin_function_entry_memory()
                .program_point();
            let source = Address::symbolic(Variable(998956));
            let target = Address::symbolic(Variable(998957));
            let extra = Address::symbolic(Variable(998958));
            let guard = crate::kernel::StoredConditionTerm::variable(Variable(998959));
            let same_bits = match format {
                KernelFloatType::Float32 => OldMachineTerm::uint32_constant(0x7fc0_0041),
                KernelFloatType::Float64 => OldMachineTerm::uint64_constant(0x7ff8_0000_0000_0041),
            };
            let words = [exact_first, !exact_first].map(|exact| {
                let point = if exact {
                    point.clone().for_exact_read()
                } else {
                    point.clone().for_indexed_cell_read()
                };
                format.value(OldMachineTerm::If {
                    condition: guard.clone(),
                    then_term: Box::new(OldMachineTerm::read_named(
                        point,
                        source.clone(),
                        format.load_kind(),
                    )),
                    else_term: Box::new(same_bits.clone()),
                })
            });
            let cells = words.each_ref().map(|word| {
                let cell = StoredMemoryValue::from(word.clone());
                let root = cell
                    .0
                    .value
                    .root()
                    .expect("retained opaque floating producer");
                assert!(matches!(root.node(), KernelTermNode::ImportedScalar(_)));
                assert_eq!(cell.identity(), &ProgramStorageKey::native(word));
                assert!(cell.0.word_output.get().is_none());
                let mut locals = crate::kernel::LocalEnvironment::new();
                locals.set("float_choice", word.clone());
                let local = locals.get("float_choice").expect("stored floating local");
                assert_eq!(local.program_type(), format.program_type());
                assert_eq!(local.native_payload(), Some(word));
                cell
            });
            assert!(cells[0] == cells[1]);
            assert_eq!(cells[0].cmp(&cells[1]), std::cmp::Ordering::Equal);
            assert_eq!(hash(&cells[0]), hash(&cells[1]));

            let base = SymbolicMemory::new();
            let [first, sibling] = words.map(|word| base.clone().store(target.clone(), word));
            assert_eq!(first, sibling);
            let sibling = sibling.store(extra, ProgramValue::Int32(OldMachineTerm::constant(0)));
            for (branch, exact) in [(&sibling, !exact_first), (&first, exact_first)] {
                let point = ProgramPoint::starting_at(branch);
                let seen_memory = point.seen_memory();
                let stored = seen_memory
                    .memory()
                    .indexed_stored_value(&target)
                    .expect("stored conditional");
                let Some(FloatOperandView::Native(
                    _,
                    OldMachineTerm::If {
                        condition,
                        then_term,
                        else_term,
                    },
                )) = FloatOperandView::from_value(stored)
                else {
                    panic!("the written floating conditional");
                };
                assert_eq!(condition, &guard);
                let OldMachineTerm::MemoryLoad(read, address, kind) = then_term.as_ref() else {
                    panic!("the branch's selected read");
                };
                assert_eq!(read.is_exact_read(), exact);
                assert_eq!(address.address(), &source);
                assert_eq!(*kind, format.load_kind());
                assert_eq!(else_term.as_ref(), &same_bits);
            }
        }
    }
}

fn retained(value: &ProgramValue) -> StoredExecutionValue {
    let root = KernelTermImport::default().argument(&PureFunctionArgument::Value(value.clone()));
    ExecutionValue::Shared(root).into()
}

#[test]
fn stored_integer_conversion_keeps_its_operand_destination_and_outer_carrier() {
    let _session = VerificationSession::enter();
    let operand = KernelTerm::variable(KernelType::Integer, Variable(997549));
    let make = |destination| {
        ProgramValue::UInt64(OldMachineTerm::IntegerToMachine {
            value: SharedIntegerTerm::from_root(operand.clone()),
            destination,
        })
    };
    let destinations = [MachineIntegerType::Int32, MachineIntegerType::UInt32];
    let [signed, unsigned] = destinations.map(|destination| {
        let original = make(destination);
        let stored = RetainedProgramValue::from(original.clone());
        let root = stored.producer_root().expect("stored typed conversion");
        let KernelTermNode::IntegerToMachine {
            operand: selected,
            destination: written,
        } = root.node()
        else {
            panic!("integer conversion");
        };
        assert_eq!(root.ty(), &KernelType::Program(ProgramType::UInt64));
        assert_eq!(selected.id(), operand.id());
        assert_eq!(*written, destination);
        assert_eq!(stored.storage_key(), &ProgramStorageKey::native(&original));
        assert!(stored.0.word_output.get().is_none());
        assert_eq!(stored.old_form(), &original);
        stored
    });
    assert_ne!(signed.storage_key(), unsigned.storage_key());
}

#[test]
fn stored_read_views_borrow_their_own_selected_point_without_boxing_a_word() {
    use crate::kernel::StoredMachineTerm;

    for exact_first in [false, true] {
        let _session = VerificationSession::enter();
        let point = ExecutionState::new()
            .begin_function_entry_memory()
            .program_point();
        let address = Address::symbolic(Variable(997_573));
        let points = [exact_first, !exact_first].map(|exact| {
            if exact {
                point.clone().for_exact_read()
            } else {
                point.clone().for_indexed_cell_read()
            }
        });
        let format = MachineIntegerType::Int32;
        let stored = points.each_ref().map(|point| {
            StoredMachineTerm::new(
                format,
                OldMachineTerm::read_named(point.clone(), address.clone(), LoadKind::Int32),
            )
        });
        assert_eq!(stored[0].storage_key(), stored[1].storage_key());
        assert_eq!(hash(stored[0].storage_key()), hash(stored[1].storage_key()));
        for (word, expected) in stored.iter().zip(&points).rev() {
            let MachineOperandView::Shared(root) = word.operand_view() else {
                panic!("retained read operand");
            };
            let (point, cell, kind) = MachineOperandView::Shared(root).read_point().unwrap();
            assert!(point.written_read_key() == expected.written_read_key());
            assert_eq!(cell, &address);
            assert_eq!(kind, LoadKind::Int32);
            assert_eq!(word.producer_root().as_ref(), Some(root));
            assert!(!word.has_written_output());
        }
    }
}

#[test]
fn complete_pointer_words_keep_the_selected_numeric_read_and_native_hash() {
    for exact_first in [false, true] {
        let _session = VerificationSession::enter();
        let point = ExecutionState::new()
            .begin_function_entry_memory()
            .program_point();
        let source = Address::symbolic(Variable(997569));
        let identity = Address::symbolic(Variable(997570));
        let target = Address::symbolic(Variable(997571));
        let words = [exact_first, !exact_first].map(|exact| {
            let point = if exact {
                point.clone().for_exact_read()
            } else {
                point.clone().for_indexed_cell_read()
            };
            ProgramValue::UInt64(OldMachineTerm::read_named(
                point,
                source.clone(),
                LoadKind::Bits64,
            ))
            .complete_word(identity.clone())
        });
        let cells = words.each_ref().map(|word| {
            let cell = StoredMemoryValue::from(word.clone());
            assert_eq!(cell.identity(), &ProgramStorageKey::native(word));
            assert_eq!(hash(&cell), hash(word));
            let mut locals = crate::kernel::LocalEnvironment::new();
            locals.set("pointer_word", word.clone());
            let local = locals.get("pointer_word").expect("selected local");
            assert!(local.matches_native(word));
            let StoredProgramPayload::PointerInteger { output, .. } = &local.0.value else {
                panic!("retained complete local word");
            };
            assert!(output.get().is_none());
            assert_eq!(local.native_payload(), Some(word));
            let application = SharedPureApplication::intern(
                "complete_pointer_argument".into(),
                vec![PureFunctionArgument::Value(word.clone())],
            );
            let argument = application
                .written_scalar_argument(0)
                .expect("complete argument");
            assert_eq!(argument.storage_key(), cell.identity());
            assert!(application.written_machine_argument(0).is_none());
            let PureFunctionArgument::Value(written) = application.argument(0) else {
                panic!("complete written argument");
            };
            let (
                ProgramValue::UInt64(OldMachineTerm::MemoryLoad(selected, _, _)),
                ProgramValue::UInt64(OldMachineTerm::MemoryLoad(original, _, _)),
            ) = (written.numeric_value(), word.numeric_value())
            else {
                panic!("numeric argument read");
            };
            assert!(selected.point().written_read_key() == original.point().written_read_key());
            let StoredProgramPayload::PointerInteger { output, .. } = &cell.0.value else {
                panic!("retained complete word");
            };
            assert!(output.get().is_none());
            cell
        });
        assert_eq!(cells[0], cells[1]);
        assert!(cells[0].cmp(&cells[1]).is_eq());
        let other = words[0]
            .numeric_value()
            .clone()
            .complete_word(source.clone());
        assert_ne!(cells[0], StoredMemoryValue::from(other));

        let base = SymbolicMemory::new();
        let [first, second] = words.map(|word| base.clone().store(target.clone(), word));
        assert_eq!(first, second);
        let second = second.store(
            source,
            ProgramValue::UInt64(OldMachineTerm::uint64_constant(0)),
        );
        for (branch, exact) in [(&second, !exact_first), (&first, exact_first)] {
            let point = ProgramPoint::starting_at(branch);
            let seen_memory = point.seen_memory();
            let Some(value @ ProgramValue::PointerInteger(_)) =
                seen_memory.memory().indexed_stored_value(&target)
            else {
                panic!("stored complete pointer word");
            };
            let ProgramValue::UInt64(OldMachineTerm::MemoryLoad(selected, _, LoadKind::Bits64)) =
                value.numeric_value()
            else {
                panic!("selected numeric read");
            };
            assert_eq!(selected.is_exact_read(), exact);
        }
    }
}

#[test]
fn compound_machine_descriptors_keep_each_written_read() {
    for exact_first in [false, true] {
        let _session = VerificationSession::enter();
        let point = ExecutionState::new()
            .begin_function_entry_memory()
            .program_point();
        let source = Address::symbolic(Variable(997584));
        let operands = [exact_first, !exact_first].map(|exact| {
            let point = if exact {
                point.clone().for_exact_read()
            } else {
                point.clone().for_indexed_cell_read()
            };
            OldMachineTerm::written_unary(
                MachineIntegerType::Int32,
                MachineUnaryOp::BitwiseNot,
                OldMachineTerm::read_named(point, source.clone(), LoadKind::Int32),
            )
        });
        let terms =
            operands.map(|operand| StoredMachineTerm::new(MachineIntegerType::Int32, operand));
        assert_eq!(terms[0], terms[1]);
        assert!(terms[0].cmp(&terms[1]).is_eq());
        assert_eq!(hash(&terms[0]), hash(&terms[1]));
        for (term, exact) in [(&terms[1], !exact_first), (&terms[0], exact_first)] {
            let OldMachineTerm::RetainedUnary(unary) = term.old_form() else {
                panic!("written complement");
            };
            let OldMachineTerm::MemoryLoad(point, _, _) = unary.written_child() else {
                panic!("selected read");
            };
            assert_eq!(point.is_exact_read(), exact);
        }
    }
}

#[test]
fn compound_memory_words_keep_the_written_read_with_cold_keys() {
    for exact_first in [false, true] {
        let _session = VerificationSession::enter();
        let point = ExecutionState::new()
            .begin_function_entry_memory()
            .program_point();
        let address = Address::symbolic(Variable(997560));
        let words = [exact_first, !exact_first].map(|exact| {
            let point = if exact {
                point.clone().for_exact_read()
            } else {
                point.clone().for_indexed_cell_read()
            };
            ProgramValue::Int32(OldMachineTerm::written_unary(
                MachineIntegerType::Int32,
                MachineUnaryOp::BitwiseNot,
                OldMachineTerm::read_named(point, address.clone(), LoadKind::Int32),
            ))
        });
        let cells = words.each_ref().map(|word| {
            let key = ProgramStorageKey::native(word);
            let cell = StoredMemoryValue::from(word.clone());
            assert_eq!(cell.identity(), &key);
            cell
        });
        assert_eq!(cells[0], cells[1]);
        assert_eq!(cells[0].cmp(&cells[1]), std::cmp::Ordering::Equal);
        assert_eq!(hash(&cells[0]), hash(&cells[1]));
        for (cell, exact) in [(&cells[1], !exact_first), (&cells[0], exact_first)] {
            let StoredProgramPayload::Value(ExecutionValue::Shared(root)) = &cell.0.value else {
                panic!("retained unary producer");
            };
            let KernelTermNode::MachineUnary { operand, .. } = root.node() else {
                panic!("written complement");
            };
            assert!(!root.has_cached_native_argument());
            assert!(!operand.has_cached_native_argument());
            let ProgramValue::Int32(OldMachineTerm::RetainedUnary(unary)) = cell.native() else {
                panic!("written complement");
            };
            let OldMachineTerm::MemoryLoad(point, _, _) = unary.written_child() else {
                panic!("written read");
            };
            assert_eq!(point.is_exact_read(), exact);
        }

        let target = Address::symbolic(Variable(997562));
        let unrelated = Address::symbolic(Variable(997563));
        let base = SymbolicMemory::new();
        let [first, second] = words.map(|word| base.clone().store(target.clone(), word));
        assert_eq!(first, second);
        let second = second.store(
            unrelated,
            ProgramValue::UInt32(OldMachineTerm::uint32_constant(1)),
        );
        for (branch, exact) in [(&second, !exact_first), (&first, exact_first)] {
            let point = ProgramPoint::starting_at(branch);
            let seen_memory = point.seen_memory();
            let Some(ProgramValue::Int32(OldMachineTerm::RetainedUnary(unary))) =
                seen_memory.memory().indexed_stored_value(&target)
            else {
                panic!("written branch complement");
            };
            let OldMachineTerm::MemoryLoad(selected, _, _) = unary.written_child() else {
                panic!("branch's written read");
            };
            assert_eq!(selected.is_exact_read(), exact);
        }
    }
}

#[test]
fn stored_binary_values_keep_the_operation_format_and_the_written_bits_of_each_leaf() {
    let _session = VerificationSession::enter();
    let literal = OldMachineTerm::literal_word(MachineIntegerType::UInt8, 0x101);
    let variable = OldMachineTerm::var(Variable(997551));
    for [left, right] in [[literal.clone(), variable.clone()], [variable, literal]] {
        let word = OldMachineTerm::written_binary(
            MachineIntegerType::Int32,
            crate::kernel::MachineBinaryOp::Subtract,
            left,
            right,
        );
        let original = ProgramValue::UInt32(word);
        let stored = RetainedProgramValue::from(original.clone());
        let StoredProgramPayload::Machine {
            carrier: MachineIntegerType::UInt32,
            written:
                WrittenMachineProducer::Binary(WrittenLeafBinary {
                    format: MachineIntegerType::Int32,
                    ..
                }),
            output,
        } = &stored.0.value
        else {
            panic!("stored binary");
        };
        let exports = KernelTermExport::machine_export_count();
        assert_eq!(stored.storage_key(), &ProgramStorageKey::native(&original));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        let cell = StoredMemoryValue::from(original.clone());
        assert_eq!(hash(&cell), hash(&original));
        let StoredProgramPayload::Machine {
            output: cell_output,
            ..
        } = &cell.0.value
        else {
            panic!("stored binary cell");
        };
        assert!(cell_output.get().is_none());
        assert!(output.get().is_none());
        assert_eq!(stored.old_form(), &original);
    }
}

fn memory_matrix(values: &[ProgramValue]) {
    let native: Vec<_> = values
        .iter()
        .cloned()
        .map(StoredMemoryValue::from)
        .collect();
    let shared: Vec<_> = values
        .iter()
        .map(|value| {
            let root = match value {
                ProgramValue::Parameter(value) => KernelTermImport::default().algebraic(value),
                ProgramValue::Pointer(value) => {
                    KernelTerm::shared_pointer_value(value.shared().clone())
                }
                _ => KernelTermImport::default()
                    .argument(&PureFunctionArgument::Value(value.clone())),
            };
            StoredMemoryValue::from(ExecutionValue::Shared(root))
        })
        .collect();
    for i in 0..values.len() {
        assert_eq!(hash(&native[i]), hash(&shared[i]));
        for j in 0..values.len() {
            let order = values[i].cmp(&values[j]);
            for left in [&native[i], &shared[i]] {
                for right in [&native[j], &shared[j]] {
                    assert_eq!(left.cmp(right), order, "memory {i}/{j}");
                    assert_eq!(left == right, order.is_eq());
                    if left == right {
                        assert_eq!(hash(left), hash(right));
                    }
                }
            }
            assert_eq!(shared[i] == values[j], order.is_eq());
            assert_eq!(values[j] == shared[i], order.is_eq());
        }
    }
}

#[test]
fn descriptor_leaf_keys_do_not_materialize_written_outputs() {
    fn output_ready(
        payload: &StoredProgramPayload,
        word_output: &std::sync::OnceLock<Box<ProgramValue>>,
    ) -> bool {
        match payload {
            StoredProgramPayload::Machine { output, .. } => output.get().is_some(),
            StoredProgramPayload::Value(ExecutionValue::Shared(_)) => word_output.get().is_some(),
            _ => panic!("expected a written machine producer"),
        }
    }

    let _session = VerificationSession::enter();
    for word in [
        OldMachineTerm::constant(19),
        OldMachineTerm::uint64_constant(19),
        OldMachineTerm::var(Variable(998845)),
    ] {
        let native = ProgramValue::UInt64(word.clone());
        let stored = RetainedProgramValue::from(native.clone());
        let root =
            KernelTermImport::for_exact_field_inputs().machine(MachineIntegerType::UInt64, &word);
        let typed = RetainedProgramValue::from(ExecutionValue::Shared(root));
        assert_eq!(stored, typed);
        assert_eq!(
            stored.storage_key().cmp(typed.storage_key()),
            std::cmp::Ordering::Equal
        );
        assert_eq!(hash(stored.storage_key()), hash(typed.storage_key()));
        let source = crate::kernel::StoredProgramValue::from(stored.clone());
        assert_eq!(source.producer_root().as_ref(), typed.root());
        let exports = KernelTermExport::machine_export_count();
        assert_eq!(
            source.machine_literal(),
            MachineIntegerType::UInt64.constant_from_term(&word)
        );
        let paths = crate::kernel::eval::evaluate_expression_value_paths(
            &ExecutionState::new(),
            &ProgramExpression::Value(source),
            &PureFactContext::new(),
            &mut ExecutionBudget::new(),
        )
        .unwrap();
        assert!(
            matches!(&paths[0].outcome, ExpressionOutcome::Value(value) if value.shared() == typed.root())
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(!output_ready(&stored.0.value, &stored.0.word_output));
        let cell = StoredMemoryValue::from(native.clone());
        let shared_cell = StoredMemoryValue::from(typed.value().clone());
        assert_eq!(hash(&cell), hash(&native));
        assert_eq!(hash(&cell), hash(&shared_cell));
        assert_eq!(cell.cmp(&shared_cell), std::cmp::Ordering::Equal);
        assert_eq!(cell, native);
        assert!(!output_ready(&cell.0.value, &cell.0.word_output));
        assert_eq!(cell.native(), &native);
        assert!(output_ready(&cell.0.value, &cell.0.word_output));
        assert_eq!(stored.old_form(), &native);
        assert!(output_ready(&stored.0.value, &stored.0.word_output));
    }
}

#[test]
fn scalar_atom_keys_find_native_and_typed_entries_in_either_direction() {
    use std::collections::{BTreeMap, HashMap};
    let _session = VerificationSession::enter();
    let format = MachineIntegerType::UInt64;
    let mut words = vec![
        OldMachineTerm::constant(7),
        OldMachineTerm::uint32_constant(7),
        OldMachineTerm::int64_constant(-1),
        OldMachineTerm::uint64_constant(u64::MAX),
        OldMachineTerm::literal_word(MachineIntegerType::UInt128, 1 << 100),
        OldMachineTerm::uint64_constant(7),
        OldMachineTerm::uint64_constant(8),
        OldMachineTerm::var(Variable(998801)),
        OldMachineTerm::var(Variable(998802)),
        KernelTerm::thread_handle(ThreadHandleId(7))
            .retained_machine_leaf()
            .unwrap(),
        KernelTerm::thread_handle(ThreadHandleId(8))
            .retained_machine_leaf()
            .unwrap(),
        OldMachineTerm::PureApplicationCount(SharedPureApplication::intern(
            "bytes_of".into(),
            vec![PureFunctionArgument::Value(ProgramValue::Int32(
                OldMachineTerm::constant(8),
            ))],
        )),
    ];
    let point = ProgramPoint::at(&intern_memory(SymbolicMemory::new()));
    for kind in [LoadKind::Int32, LoadKind::Bits64] {
        words.push(OldMachineTerm::read_named(
            point.clone(),
            Box::new(Address::symbolic(Variable(998803))),
            kind,
        ));
    }
    let native = words
        .iter()
        .cloned()
        .map(|v| StoredMemoryValue::from(ProgramValue::UInt64(v)))
        .collect::<Vec<_>>();
    let typed = words
        .iter()
        .map(|v| {
            let root = KernelTermImport::for_exact_field_inputs().machine(format, v);
            StoredMemoryValue::from(ExecutionValue::Shared(root))
        })
        .collect::<Vec<_>>();
    for (insert, lookup) in [(&native, &typed), (&typed, &native)] {
        let ordered = insert.iter().cloned().zip(0..).collect::<BTreeMap<_, _>>();
        let hashed = insert.iter().cloned().zip(0..).collect::<HashMap<_, _>>();
        for (i, key) in lookup.iter().enumerate() {
            assert_eq!(ordered.get(key), Some(&i));
            assert_eq!(hashed.get(key), Some(&i));
            assert_eq!(hash(key), hash(&ProgramValue::UInt64(words[i].clone())));
            for (j, other) in insert.iter().enumerate() {
                assert_eq!(key.cmp(other), words[i].cmp(&words[j]));
            }
        }
    }
}

#[test]
fn selecting_a_shared_read_key_leaves_the_exact_read_output_cold() {
    let _session = VerificationSession::enter();
    let point = ExecutionState::new()
        .begin_function_entry_memory()
        .program_point();
    let address = Address::symbolic(Variable(998893));
    for kind in [LoadKind::Int32, LoadKind::UInt32, LoadKind::Bits64] {
        let native =
            OldMachineTerm::read_named(point.clone().for_exact_read(), address.clone(), kind);
        let root = KernelTerm::shared_scalar_read_descriptor(
            MachineIntegerType::UInt64,
            &point.clone().for_indexed_cell_read(),
            address.shared(),
            kind,
        );
        assert!(!root.has_cached_machine_leaf());
        let key = root.scalar_storage_key();
        let supplied = storage_keys::ScalarStorageKey::native(&native);
        assert_eq!(key.cmp(&supplied), std::cmp::Ordering::Equal);
        assert_eq!(hash(&key), hash(&supplied));
        assert!(!root.has_cached_machine_leaf());
    }
}

#[test]
fn hashing_an_integer_address_keeps_each_cells_declaration_cold() {
    use crate::kernel::effective_type::{CAccessClass, CScalarClass};
    for classes in [
        [CScalarClass::Char, CScalarClass::Int],
        [CScalarClass::Int, CScalarClass::Char],
    ] {
        let _session = VerificationSession::enter();
        let address = Address::symbolic(Variable(998897));
        let cells = classes.map(|class| {
            StoredMemoryValue::from(ProgramValue::UInt64(OldMachineTerm::IntegerAddress(
                Box::new(address.clone()),
                AddressObjectClass::new(Some(CAccessClass::Scalar(class))),
            )))
        });
        assert_eq!(cells[0], cells[1]);
        assert_eq!(hash(&cells[0]), hash(&cells[1]));
        for (cell, class) in cells.iter().zip(classes) {
            let StoredProgramPayload::Machine { output, .. } = &cell.0.value else {
                panic!("stored address")
            };
            assert!(output.get().is_none());
            let ProgramValue::UInt64(OldMachineTerm::IntegerAddress(selected, declaration)) =
                cell.native()
            else {
                panic!("written address")
            };
            assert_eq!(selected.as_ref(), &address);
            assert_eq!(declaration.class(), Some(CAccessClass::Scalar(class)));
        }
    }
}

#[test]
fn equal_stored_choices_keep_the_written_declaration_of_each_selected_arm() {
    use crate::kernel::effective_type::{CAccessClass, CScalarClass};
    for classes in [
        [CScalarClass::Int, CScalarClass::Char],
        [CScalarClass::Char, CScalarClass::Int],
    ] {
        let _session = VerificationSession::enter();
        let address = Address::symbolic(Variable(998951));
        let branch = |class| {
            OldMachineTerm::IntegerAddress(
                Box::new(address.clone()),
                AddressObjectClass::new(Some(CAccessClass::Scalar(class))),
            )
        };
        let inputs = [classes, [classes[1], classes[0]]].map(|[yes, no]| {
            ProgramValue::UInt64(OldMachineTerm::If {
                condition: StoredConditionTerm::variable(Variable(998952)),
                then_term: Box::new(branch(yes)),
                else_term: Box::new(branch(no)),
            })
        });
        let stored = inputs.clone().map(RetainedProgramValue::from);
        assert_eq!(stored[0].storage_key(), stored[1].storage_key());
        for i in [1, 0] {
            let root = stored[i].root().expect("stored choice");
            assert!(matches!(root.node(), KernelTermNode::MachineIf { .. }));
            assert_eq!(
                stored[i].storage_key(),
                &ProgramStorageKey::native(&inputs[i])
            );
            let ProgramValue::UInt64(OldMachineTerm::If {
                then_term,
                else_term,
                ..
            }) = stored[i].old_form()
            else {
                panic!("written choice");
            };
            let expected = if i == 0 {
                classes
            } else {
                [classes[1], classes[0]]
            };
            for (word, class) in [then_term, else_term].into_iter().zip(expected) {
                let OldMachineTerm::IntegerAddress(selected, annotation) = word.as_ref() else {
                    panic!("written address");
                };
                assert_eq!(selected.as_ref(), &address);
                assert_eq!(annotation.class(), Some(CAccessClass::Scalar(class)));
            }
        }
    }
}

#[test]
fn equal_match_keys_recover_each_arms_written_binding_name() {
    for names in [["field", "value"], ["value", "field"]] {
        let _session = VerificationSession::enter();
        let scrutinee = KernelMatch::test_scrutinee(vec![AlgebraicValueType::Integer]);
        let binding = IntegerTerm::Variable(Variable(998939));
        let make = |name: &str| {
            ProgramValue::UInt32(OldMachineTerm::AlgebraicMatch {
                scrutinee: Box::new(scrutinee.clone()),
                arms: vec![AlgebraicBitvectorMatchArm {
                    variant: "Arm".into(),
                    bindings: vec![AlgebraicValue::Integer(binding.clone())],
                    body: OldMachineTerm::var(Variable(998940)),
                    binding_names: BindingNames::written(&[name.to_owned()]),
                }],
            })
        };
        let address = Address::symbolic(Variable(998941));
        let base = SymbolicMemory::new();
        let [first, second] = names.map(|name| base.clone().store(address.clone(), make(name)));
        assert_eq!(first, second);
        assert!(base.known_value(&address).is_none());
        let expected_key = ProgramStorageKey::native(&make(names[0]));
        let other_address = Address::symbolic(Variable(998950));
        let second = second.store(
            other_address,
            ProgramValue::UInt32(OldMachineTerm::uint32_constant(8)),
        );
        for (branch, name) in [(&second, names[1]), (&first, names[0])] {
            let point = ProgramPoint::starting_at(branch);
            let value = point
                .seen_memory()
                .memory()
                .known_retained_value(&address)
                .expect("stored match");
            let root = value.shared().expect("retained match");
            let KernelTermNode::Match(matched) = root.node() else {
                panic!("retained match");
            };
            assert_eq!(matched.arms[0].binding_names.get(0), Some(name));
            assert_eq!(ProgramStorageKey::shared(root), expected_key);
            let seen_memory = point.seen_memory();
            let Some(ProgramValue::UInt32(OldMachineTerm::AlgebraicMatch {
                scrutinee: selected,
                arms,
            })) = seen_memory.memory().indexed_stored_value(&address)
            else {
                panic!("written match");
            };
            assert_eq!(**selected, scrutinee);
            assert_eq!(arms[0].bindings, [AlgebraicValue::Integer(binding.clone())]);
            assert_eq!(arms[0].binding_names.get(0), Some(name));
        }
    }
}

#[test]
fn stored_range_folds_keep_each_bounds_read_point_and_body_declaration() {
    use crate::kernel::effective_type::{CAccessClass, CScalarClass};
    for first_exact in [false, true] {
        let _session = VerificationSession::enter();
        let point = ExecutionState::new()
            .begin_function_entry_memory()
            .program_point();
        let address = Address::symbolic(Variable(998936));
        let accumulator = Variable(998937);
        let item = Variable(998938);
        let make = |exact| {
            let (point, class) = if exact {
                (point.clone().for_exact_read(), CScalarClass::Int)
            } else {
                (point.clone().for_indexed_cell_read(), CScalarClass::Char)
            };
            ProgramValue::UInt64(OldMachineTerm::RangeFold {
                start: Box::new(OldMachineTerm::read_named(
                    point,
                    address.clone(),
                    LoadKind::Int32,
                )),
                end: Box::new(OldMachineTerm::var(item)),
                initial: Box::new(OldMachineTerm::constant(0)),
                accumulator,
                item,
                body: Box::new(OldMachineTerm::IntegerAddress(
                    Box::new(address.clone()),
                    AddressObjectClass::new(Some(CAccessClass::Scalar(class))),
                )),
            })
        };
        let [first, second] =
            [first_exact, !first_exact].map(|exact| RetainedProgramValue::from(make(exact)));
        assert_eq!(first, second);
        for (stored, exact) in [(&second, !first_exact), (&first, first_exact)] {
            let root = stored.root().expect("retained fold");
            assert!(matches!(root.node(), KernelTermNode::Fold(_)));
            assert_eq!(
                stored.storage_key(),
                &ProgramStorageKey::native(&make(exact))
            );
            let ProgramValue::UInt64(OldMachineTerm::RangeFold {
                start,
                end,
                initial,
                accumulator: a,
                item: i,
                body,
            }) = stored.old_form()
            else {
                panic!("written fold");
            };
            assert_eq!((*a, *i), (accumulator, item));
            assert_eq!(**end, OldMachineTerm::var(item));
            assert_eq!(**initial, OldMachineTerm::constant(0));
            let OldMachineTerm::MemoryLoad(selected, _, _) = start.as_ref() else {
                panic!("bound read")
            };
            assert_eq!(selected.is_exact_read(), exact);
            let OldMachineTerm::IntegerAddress(_, class) = body.as_ref() else {
                panic!("body address")
            };
            assert_eq!(
                class.class(),
                Some(CAccessClass::Scalar(if exact {
                    CScalarClass::Int
                } else {
                    CScalarClass::Char
                }))
            );
        }
    }
}

#[test]
fn equal_memory_keys_keep_each_branch_read_and_address_declaration() {
    use crate::kernel::effective_type::{CAccessClass, CScalarClass};

    for exact_first in [false, true] {
        let _session = VerificationSession::enter();
        let point = ExecutionState::new()
            .begin_function_entry_memory()
            .program_point();
        let read_address = Address::symbolic(Variable(998956));
        let address_cell = Address::symbolic(Variable(998957));
        let read_cell = Address::symbolic(Variable(998958));
        let unrelated_cell = Address::symbolic(Variable(998959));
        let class = |exact| {
            CAccessClass::Scalar(if exact {
                CScalarClass::Int
            } else {
                CScalarClass::Char
            })
        };
        let base = SymbolicMemory::new();
        let [first, second] = [exact_first, !exact_first].map(|exact| {
            let selected = if exact {
                point.clone().for_exact_read()
            } else {
                point.clone().for_indexed_cell_read()
            };
            base.clone()
                .store(
                    read_cell.clone(),
                    ProgramValue::UInt64(OldMachineTerm::read_named(
                        selected,
                        read_address.clone(),
                        LoadKind::Bits64,
                    )),
                )
                .store(
                    address_cell.clone(),
                    ProgramValue::UInt64(OldMachineTerm::IntegerAddress(
                        Box::new(read_address.clone()),
                        AddressObjectClass::new(Some(class(exact))),
                    )),
                )
        });
        assert_eq!(first, second);
        let second = second.store(
            unrelated_cell.clone(),
            ProgramValue::UInt32(OldMachineTerm::uint32_constant(1)),
        );
        for (branch, exact) in [(&second, !exact_first), (&first, exact_first)] {
            let point = ProgramPoint::starting_at(branch);
            let seen_memory = point.seen_memory();
            let Some(ProgramValue::UInt64(OldMachineTerm::MemoryLoad(producer, _, _))) =
                seen_memory.memory().indexed_stored_value(&read_cell)
            else {
                panic!("written read");
            };
            assert_eq!(producer.is_exact_read(), exact);
            let seen_memory = point.seen_memory();
            let Some(ProgramValue::UInt64(OldMachineTerm::IntegerAddress(address, declaration))) =
                seen_memory.memory().indexed_stored_value(&address_cell)
            else {
                panic!("written address");
            };
            assert_eq!(address.as_ref(), &read_address);
            assert_eq!(declaration.class(), Some(class(exact)));
        }
        assert!(first.known_value(&unrelated_cell).is_none());
    }
}

#[test]
fn storing_imported_exact_reads_reuses_the_selected_load_without_export() {
    use crate::kernel::eval::{
        capture_load_variable_registry, restore_load_variable_registry,
        scalar_read_for_exact_cell_at, written_read_observation,
    };

    let _session = VerificationSession::enter();
    let state = ExecutionState::new().begin_function_entry_memory();
    let point = state.program_point().for_exact_read();
    let source = Address::symbolic(Variable(998911));
    let destination = Address::symbolic(Variable(998912));
    let kind = LoadKind::Bits64;
    let empty = capture_load_variable_registry();
    let empty_loads = crate::kernel::interned_load_contents();
    let first = scalar_read_for_exact_cell_at(&point, &source, kind, 8);
    let second = scalar_read_for_exact_cell_at(&point, &destination, kind, 8);
    let registered = capture_load_variable_registry();
    let registered_loads = crate::kernel::interned_load_contents();
    assert_ne!(registered_loads, empty_loads);

    let expected_first = StoredMemoryValue::from(ProgramValue::UInt64(first.clone()));
    let expected_second = StoredMemoryValue::from(ProgramValue::UInt64(second));
    let root = KernelTerm::owned_imported_scalar(ProgramType::UInt64, first);
    let KernelTermNode::ImportedScalar(input) = root.node() else {
        panic!("exact imported read");
    };
    let (_, original) = input.exact_machine_read().expect("written read descriptor");
    let exports = KernelTermExport::machine_export_count();
    for (registry, loads, has_observation) in [
        (&empty, &empty_loads, false),
        (&registered, &registered_loads, true),
    ] {
        restore_load_variable_registry(registry);
        let memory = state
            .memory()
            .clone()
            .store_retained(destination.clone(), root.clone().into());
        let stored = memory
            .cells
            .concrete()
            .get(&destination)
            .expect("stored cell");
        let canonical = crate::kernel::memory_history::canonical_memory_deep(&memory);
        let preserved = canonical
            .cells
            .concrete()
            .get(&destination)
            .expect("canonical stored cell");
        assert!(std::sync::Arc::ptr_eq(&stored.0, &preserved.0));
        let stored = preserved;
        assert!(stored == &expected_first);
        assert_eq!(stored.cmp(&expected_first), std::cmp::Ordering::Equal);
        assert_eq!(
            stored.cmp(&expected_second),
            expected_first.cmp(&expected_second)
        );
        assert_eq!(hash(stored), hash(&expected_first));
        let StoredProgramPayload::Machine {
            carrier,
            written: WrittenMachineProducer::Read { read, .. },
            output,
        } = &stored.0.value
        else {
            panic!("stored read descriptor");
        };
        assert_eq!(*carrier, MachineIntegerType::UInt64);
        assert_eq!(read.identity(), original.identity());
        let (selected, address, actual_kind) = read.written_read_parts();
        assert!(selected.written_read_key() == point.written_read_key());
        assert_eq!((address, actual_kind), (&source, kind));
        assert!(output.get().is_none());
        assert!(!input.has_cached_exact_read_word());
        assert!(!root.has_cached_native_argument());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert_eq!(&crate::kernel::interned_load_contents(), loads);
        if has_observation {
            let observation = written_read_observation(read);
            assert_eq!(observation.bytes, 8);
            assert!(observation.origin.is_some());
        }
    }
}

#[test]
fn indexed_store_version_checks_keep_its_written_read_cold() {
    use crate::kernel::eval::scalar_read_for_exact_cell_at;

    let _session = VerificationSession::enter();
    let destination = SymbolicMemory::local_pointer("indexed_store_read");
    let state = ExecutionState::new()
        .with_memory(SymbolicMemory::new().with_block(destination.base.clone(), 8))
        .begin_function_entry_memory();
    let point = state.program_point().for_exact_read();
    let source = Address::symbolic(Variable(997_091));
    let kind = LoadKind::of_type(ProgramType::UInt64).unwrap();
    let word = scalar_read_for_exact_cell_at(&point, &source, kind, 8);
    let root = KernelTerm::owned_imported_scalar(ProgramType::UInt64, word);
    let memory = state
        .memory()
        .clone()
        .store_retained(destination.clone(), root.into());
    let after = state.with_memory(memory);
    let stored = after.memory().cells.concrete().get(&destination).unwrap();
    let StoredProgramPayload::Machine { output, .. } = &stored.0.value else {
        panic!("stored written read");
    };
    assert!(output.get().is_none());

    let point = after.program_point();
    let loads = crate::kernel::interned_load_contents();
    let version = point
        .indexed_integer_version(&destination, kind)
        .expect("defining integer store");
    let detached = ProgramPoint::detached(&version.seen_memory());
    assert!(version.names_detached_store_read(&detached, &destination, kind));
    assert!(!version.names_detached_store_read(&detached, &destination, LoadKind::UInt32));
    assert!(
        point
            .indexed_integer_version(&destination, LoadKind::UInt32)
            .is_none()
    );

    let selected = version.indexed_stored_value_for_cell(&destination).unwrap();
    assert!(std::sync::Arc::ptr_eq(&stored.0, &selected.0));
    assert!(output.get().is_none());
    assert_eq!(crate::kernel::interned_load_contents(), loads);
}

#[test]
fn canonical_read_chain_keeps_the_stored_exact_uint64_producer_cold() {
    use crate::kernel::eval::{scalar_read_for_exact_cell_at, written_read_observation};

    let _session = VerificationSession::enter();
    let destination = SymbolicMemory::local_pointer("canonical_indexed_store");
    let state = ExecutionState::new()
        .with_memory(SymbolicMemory::new().with_block(destination.base.clone(), 8))
        .begin_function_entry_memory();
    let selected = state.program_point().for_exact_read();
    let source = Address::symbolic(Variable(997_110));
    let kind = LoadKind::of_type(ProgramType::UInt64).unwrap();
    let witness = scalar_read_for_exact_cell_at(&selected, &source, kind, 8);
    let root = KernelTerm::owned_imported_scalar(ProgramType::UInt64, witness.clone());
    let memory = state
        .memory()
        .clone()
        .store_retained(destination.clone(), root.clone().into());
    let state = state.with_memory(memory);
    let stored = state.memory().cells.concrete().get(&destination).unwrap();
    let StoredProgramPayload::Machine {
        carrier,
        written: WrittenMachineProducer::Read { read, .. },
        output,
    } = &stored.0.value
    else {
        panic!("owned exact read after #5898");
    };
    assert_eq!(*carrier, MachineIntegerType::UInt64);
    assert!(output.get().is_none());

    // The landed UInt64 admission can own this complete descriptor.
    let held = StoredMachineTerm::from_uint64_read(read.clone());
    assert_eq!(held.format(), *carrier);
    assert!(!held.has_written_output());
    assert_eq!(written_read_observation(read).bytes, 8);

    let indexed = state
        .program_point()
        .indexed_integer_version(&destination, kind)
        .expect("defining indexed store");
    let check_result = |canonical| {
        let canonical = WrittenMachineRead::from_word(canonical).expect("selected source read");
        let (point, address, actual_kind) = canonical.written_read_parts();
        assert!(point.written_read_key() == selected.written_read_key());
        assert_eq!((address, actual_kind), (&source, kind));
        assert_eq!(canonical.identity(), read.identity());
        assert_eq!(written_read_observation(&canonical).bytes, 8);
        assert!(
            output.get().is_none(),
            "full read canonicalization must leave the source cell's native output cold"
        );
    };
    for point in [indexed, state.program_point().for_exact_read()] {
        let input = OldMachineTerm::read_named(point, destination.clone(), kind);
        check_result(crate::kernel::memory_history::canonicalize_atomic_loads(
            &input,
        ));
        assert!(crate::kernel::memory_history::atomic_canonicalization_keeps_owned_uint64(&input));
        check_result(crate::kernel::memory_history::canonicalize_atomic_loads(
            &input,
        ));
    }
}

#[test]
fn canonical_slice_count_keeps_its_own_checked_read_after_registry_restore() {
    use crate::kernel::eval::{
        capture_load_variable_registry, observed_scalar_read_width, restore_load_variable_registry,
        scalar_read_for_exact_cell_at, written_read_observation,
    };
    use crate::kernel::memory_history::{
        atomic_canonicalization_keeps_owned_uint64, canonicalize_atomic_loads,
        clear_canonical_form_caches,
    };

    let _session = VerificationSession::enter();
    let empty = capture_load_variable_registry();
    let empty_loads = crate::kernel::interned_load_contents();
    let slice_cell = SymbolicMemory::local_pointer("whole_slice_source");
    let destination = SymbolicMemory::local_pointer("whole_slice_destination");
    let unrelated_cell = SymbolicMemory::local_pointer("thin_pointer_destination");
    let data = Pointer::new(
        Address::symbolic(Variable(997_113)),
        ProgramType::UInt8Pointer,
    );
    let kind = LoadKind::SliceCount;
    let bytes = crate::kernel::WIDE_POINTER_BYTE_WIDTH;
    let state = ExecutionState::new()
        .with_memory(
            SymbolicMemory::new()
                .with_block(destination.base.clone(), bytes)
                .with_block(
                    unrelated_cell.base.clone(),
                    crate::kernel::C_POINTER_BYTE_WIDTH,
                )
                .store(unrelated_cell.clone(), ProgramValue::Pointer(data.clone())),
        )
        .begin_function_entry_memory();
    let point = state.program_point().for_exact_read();
    let source = scalar_read_for_exact_cell_at(&point, &slice_cell, kind, bytes);
    let count = KernelTerm::owned_imported_scalar(ProgramType::UInt64, source);
    let KernelTermNode::ImportedScalar(input) = count.node() else {
        panic!("exact imported count");
    };
    let (carrier, source) = input.exact_machine_read().expect("written count read");
    assert_eq!(carrier, MachineIntegerType::UInt64);
    let whole = KernelTerm::shared_pointer_value(data.shared().with_element_count(count.clone()));
    let memory = state
        .memory()
        .clone()
        .store_retained(destination.clone(), whole.clone().into());
    let after = state.with_memory(memory);
    let exact = after.program_point().for_exact_read();
    let read = scalar_read_for_exact_cell_at(&exact, &destination, kind, bytes);
    let thin = scalar_read_for_exact_cell_at(&exact, &unrelated_cell, kind, bytes);
    let scalar = scalar_read_for_exact_cell_at(&exact, &destination, LoadKind::Bits64, 8);
    let registered = capture_load_variable_registry();
    let registered_loads = crate::kernel::interned_load_contents();
    assert!(
        !input.has_cached_exact_read_word(),
        "the store keeps the count cold"
    );
    let exports = KernelTermExport::machine_export_count();

    for (registry, loads, recorded_width) in [
        (&empty, &empty_loads, None),
        (&registered, &registered_loads, Some(bytes)),
    ] {
        restore_load_variable_registry(registry);
        clear_canonical_form_caches();
        let selected = WrittenMachineRead::from_word(canonicalize_atomic_loads(&read))
            .expect("selected stored count");
        let (selected_point, selected_cell, selected_kind) = selected.written_read_parts();
        assert!(selected_point.written_read_key() == point.written_read_key());
        assert_eq!((selected_cell, selected_kind), (&slice_cell, kind));
        assert_eq!(selected.identity(), source.identity());
        assert!(atomic_canonicalization_keeps_owned_uint64(&read));
        let observation = written_read_observation(&selected);
        assert_eq!(observation.bytes, bytes);
        assert_eq!(
            observed_scalar_read_width(selected_point, selected_cell, selected_kind),
            recorded_width
        );
        assert!(!input.has_cached_exact_read_word());
        assert!(!count.has_cached_native_argument());
        assert!(!whole.has_cached_native_argument());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert_eq!(&crate::kernel::interned_load_contents(), loads);
    }

    // A scalar read cannot use the slice's count, and a thin cell has none.
    assert_eq!(canonicalize_atomic_loads(&scalar), scalar);
    assert_eq!(canonicalize_atomic_loads(&thin), thin);
    assert!(!atomic_canonicalization_keeps_owned_uint64(&scalar));
    assert!(!atomic_canonicalization_keeps_owned_uint64(&thin));
}

#[test]
fn exact_written_read_borrows_only_a_held_registration() {
    let _session = VerificationSession::enter();
    let point = ExecutionState::new()
        .begin_function_entry_memory()
        .program_point()
        .for_exact_read();
    let address = Address::symbolic(Variable(997_114));
    let cell = crate::kernel::KernelMemoryRead::at(point, &address);
    let format = MachineIntegerType::UInt64;
    let kind = LoadKind::Bits64;
    let bare = cell.scalar_operand(format, kind);
    let descriptor = StoredMachineTerm::from_root(bare.clone()).unwrap();
    let held = cell.written_read(kind);
    let owned = StoredMachineTerm::from_uint64_read(held.clone());
    let loads = crate::kernel::interned_load_contents();
    let exports = KernelTermExport::machine_export_count();
    assert!(descriptor.exact_written_read().is_none());
    assert!(!bare.has_cached_machine_leaf());
    let (carrier, read) = owned.exact_written_read().expect("held load");
    assert_eq!(carrier, format);
    assert_eq!(read.identity(), held.identity());
    assert!(!owned.has_written_output());
    assert_eq!(crate::kernel::interned_load_contents(), loads);
    assert_eq!(KernelTermExport::machine_export_count(), exports);
    bare.machine_read_leaf().expect("compatibility leaf");
    assert!(descriptor.exact_written_read().is_none());
}

#[test]
fn union_read_canonicalization_reuses_the_cold_owned_memo_result() {
    use crate::kernel::eval::{scalar_read_for_exact_cell_at, written_read_observation};
    use crate::kernel::memory_history::{
        atomic_canonicalization_keeps_owned_uint64, atomic_canonicalization_term_visits,
        canonical_memory_deep, reset_atomic_canonicalization_term_visits,
    };

    let _session = VerificationSession::enter();
    let kind = LoadKind::Bits64;
    let source = Address::symbolic(Variable(997_115));
    let intermediate = SymbolicMemory::local_pointer("union_count_source");
    let initial = ExecutionState::new()
        .with_memory(SymbolicMemory::new().with_block(intermediate.base.clone(), 8))
        .begin_function_entry_memory();
    let selected = initial.program_point().for_exact_read();
    let source_word = scalar_read_for_exact_cell_at(&selected, &source, kind, 8);
    let expected_read = WrittenMachineRead::from_word(source_word.clone()).unwrap();
    let initial_memory = initial.memory().clone().store_retained(
        intermediate.clone(),
        KernelTerm::owned_imported_scalar(ProgramType::UInt64, source_word.clone()).into(),
    );
    let state = initial.with_memory(initial_memory);
    let input = scalar_read_for_exact_cell_at(&state.program_point(), &intermediate, kind, 8);
    let root = KernelTerm::owned_imported_scalar(ProgramType::UInt64, input.clone());
    let make_union = |name, observed| {
        let cell = SymbolicMemory::local_pointer(name);
        let mut memory = SymbolicMemory::new().store_retained_union_views(
            cell.clone(),
            8,
            vec![(cell.clone(), ProgramType::UInt64, root.clone().into())],
        );
        let key = (cell, ProgramType::UInt64);
        if observed {
            std::sync::Arc::make_mut(&mut memory.union_cells)
                .insert(key.clone(), StoredMemoryValue::observed(root.clone()));
        }
        (memory, key)
    };
    let first = make_union("union_first", false);
    let second = make_union("union_second", true);
    let exports = KernelTermExport::machine_export_count();
    let loads = crate::kernel::interned_load_contents();
    reset_atomic_canonicalization_term_visits();
    for (index, (memory, key)) in [first, second].into_iter().enumerate() {
        let original = memory.union_cells.get(&key).unwrap();
        let canonical = canonical_memory_deep(&memory);
        let actual = canonical.union_cells.get(&key).unwrap();
        let read = actual.written_machine_read().expect("checked union view");
        let (point, address, read_kind) = read.written_read_parts();
        assert!(point.written_read_key() == selected.written_read_key());
        assert_eq!((address, read_kind), (&source, kind));
        assert_eq!(read.identity(), expected_read.identity());
        assert_eq!(written_read_observation(read).bytes, 8);
        assert_eq!(actual.program_type(), ProgramType::UInt64);
        assert_eq!(actual.is_observed(), index == 1);
        let expected = ProgramValue::UInt64(source_word.clone());
        let expected = if index == 1 {
            StoredMemoryValue::observed(expected)
        } else {
            StoredMemoryValue::from(expected)
        };
        assert_eq!(actual.cmp(&expected), std::cmp::Ordering::Equal);
        assert_eq!(hash(actual), hash(&expected));
        for value in [original, actual] {
            let StoredProgramPayload::Machine { output, .. } = &value.0.value else {
                panic!("owned read");
            };
            assert!(output.get().is_none());
            assert!(value.0.word_output.get().is_none());
        }
        assert!(atomic_canonicalization_keeps_owned_uint64(&input));
        assert_eq!(atomic_canonicalization_term_visits(), 1);
    }
    assert_eq!(KernelTermExport::machine_export_count(), exports);
    assert_eq!(crate::kernel::interned_load_contents(), loads);
}

#[test]
fn deep_canonicalization_keeps_distinct_written_reads_of_equal_memories() {
    for exact_first in [false, true] {
        let _session = VerificationSession::enter();
        let state = ExecutionState::new().begin_function_entry_memory();
        let point = state.program_point();
        let source = Address::symbolic(Variable(998913));
        let destination = Address::symbolic(Variable(998914));
        let memories = [exact_first, !exact_first].map(|exact| {
            let point = if exact {
                point.clone().for_exact_read()
            } else {
                point.clone().for_indexed_cell_read()
            };
            let word = OldMachineTerm::read_named(point, source.clone(), LoadKind::Bits64);
            state
                .memory()
                .clone()
                .store(destination.clone(), ProgramValue::UInt64(word))
        });
        assert!(memories[0] == memories[1]);
        for (memory, exact) in memories.iter().zip([exact_first, !exact_first]) {
            let canonical = crate::kernel::memory_history::canonical_memory_deep(memory);
            let cell = canonical.cells.concrete().get(&destination).unwrap();
            let original = memory.cells.concrete().get(&destination).unwrap();
            assert!(std::sync::Arc::ptr_eq(&cell.0, &original.0));
            let read = cell.written_machine_read().unwrap();
            let (point, address, kind) = read.written_read_parts();
            assert_eq!(
                (point.is_exact_read(), address, kind),
                (exact, &source, LoadKind::Bits64)
            );
        }
    }
}

#[test]
fn stored_reads_keep_the_selected_point_when_their_keys_agree() {
    for exact_first in [false, true] {
        let _session = VerificationSession::enter();
        let point = ExecutionState::new()
            .begin_function_entry_memory()
            .program_point();
        let address = Address::symbolic(Variable(998894));
        let word = |exact| {
            let selected = if exact {
                point.clone().for_exact_read()
            } else {
                point.clone().for_indexed_cell_read()
            };
            ProgramValue::UInt64(OldMachineTerm::read_named(
                selected,
                address.clone(),
                LoadKind::Bits64,
            ))
        };
        let first = StoredMemoryValue::from(word(exact_first));
        let second = StoredMemoryValue::from(word(!exact_first));
        assert_eq!(first, second);
        assert_eq!(hash(&first), hash(&second));
        for (cell, expected) in [(second, !exact_first), (first, exact_first)] {
            let StoredProgramPayload::Machine { output, .. } = &cell.0.value else {
                panic!("stored read")
            };
            let source = RetainedProgramValue::from(word(expected));
            let exports = KernelTermExport::machine_export_count();
            let root = source.numeric_value().producer_root().unwrap();
            let StoredProgramPayload::Machine {
                output: source_output,
                ..
            } = &source.0.value
            else {
                panic!("retained read")
            };
            assert!(source_output.get().is_none());
            let (written, source_cell, kind) = MachineOperandView::Shared(&root)
                .written_read_parts()
                .unwrap();
            assert_eq!(
                (written.is_exact_read(), source_cell, kind),
                (expected, &address, LoadKind::Bits64)
            );
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            let StoredProgramPayload::Machine {
                output: source_output,
                ..
            } = &source.0.value
            else {
                panic!("stored source read")
            };
            assert!(source_output.get().is_none());
            assert!(output.get().is_none());
            let ProgramValue::UInt64(OldMachineTerm::MemoryLoad(selected, cell, LoadKind::Bits64)) =
                cell.native()
            else {
                panic!("written read")
            };
            assert_eq!(selected.is_exact_read(), expected);
            assert_eq!(cell.address(), &address);
        }
    }
}

#[test]
fn word_call_storage_borrows_unsized_arguments_and_their_exact_read_points() {
    let _session = VerificationSession::enter();
    let variable = Variable(998895);
    let point = ExecutionState::new()
        .begin_function_entry_memory()
        .program_point();
    let address = Address::symbolic(Variable(998896));
    for exact_first in [false, true] {
        let cell = |exact| {
            let selected = if exact {
                point.clone().for_exact_read()
            } else {
                point.clone().for_indexed_cell_read()
            };
            let read =
                OldMachineTerm::read_named(selected.clone(), address.clone(), LoadKind::Bits64);
            let OldMachineTerm::MemoryLoad(_, written_cell, _) = &read else {
                unreachable!()
            };
            let load = written_cell.load().clone();
            let call = OldMachineTerm::PureFunctionApplication {
                name: "word_source".into(),
                arguments: vec![OldMachineTerm::var(variable), read],
            };
            (
                StoredMemoryValue::from(ProgramValue::UInt8(call)),
                selected,
                load,
            )
        };
        let first = cell(exact_first);
        let second = cell(!exact_first);
        assert_eq!(first.0, second.0);
        let exports = KernelTermExport::machine_export_count();
        for (cell, point, load) in [second, first] {
            let stored = StoredMachineTerm::from_value(cell.into_value()).unwrap();
            let root = stored.root().expect("retained call spelling");
            assert_eq!(root.ty(), &KernelType::Program(ProgramType::UInt8));
            let (name, slots) = stored.operand_view().word_call().unwrap();
            assert_eq!(name, "word_source");
            assert_eq!(
                slots.get(0).and_then(MachineOperandView::variable),
                Some(&variable)
            );
            let Some(MachineOperandView::Old(OldMachineTerm::MemoryLoad(
                selected,
                cell,
                LoadKind::Bits64,
            ))) = slots.get(1)
            else {
                panic!("written read argument");
            };
            assert_eq!(selected.is_exact_read(), point.is_exact_read());
            assert_eq!(selected.read_version_id(), point.read_version_id());
            assert_eq!(cell.load(), &load);
            assert_eq!(cell.address(), &address);
            assert!(slots.get(2).is_none());
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}

#[test]
fn program_bool_storage_keys_use_the_written_call_slots() {
    let _session = VerificationSession::enter();
    let value = ProgramValue::Bool(OldMachineTerm::PureFunctionApplication {
        name: "boolean_storage_input".into(),
        arguments: vec![
            OldMachineTerm::var(Variable(998697)),
            OldMachineTerm::literal_word(MachineIntegerType::UInt8, 1),
        ],
    });
    let root = KernelTermImport::default().argument(&PureFunctionArgument::Value(value.clone()));
    assert!(root.node().written_word_slots().is_some());
    assert!(!root.node().written_call_has_native_output());

    let stored = StoredExecutionValue::from(ExecutionValue::Shared(root.clone()));
    assert_eq!(stored, StoredExecutionValue::from(value.clone()));
    let cell = StoredMemoryValue::from(ExecutionValue::Shared(root.clone()));
    assert_eq!(cell, StoredMemoryValue::from(value));
    assert!(!root.node().written_call_has_native_output());
}

#[test]
fn nonnumeric_storage_keys_preserve_native_pairwise_order_and_hash_classes() {
    let _session = VerificationSession::enter();
    let mut values = vec![ProgramValue::Void];
    for word in [
        crate::kernel::KernelTerm::thread_handle(crate::kernel::primitives::ThreadHandleId(998696))
            .retained_machine_leaf()
            .unwrap(),
        OldMachineTerm::literal_word(MachineIntegerType::UInt8, 1),
        OldMachineTerm::BoolCast {
            to: MachineIntegerType::UInt8,
            value: crate::kernel::StoredConditionTerm::constant(true),
        },
        OldMachineTerm::written_binary(
            MachineIntegerType::UInt8,
            MachineBinaryOp::BitwiseAnd,
            OldMachineTerm::var(Variable(998601)),
            OldMachineTerm::literal_word(MachineIntegerType::UInt8, 1),
        ),
        OldMachineTerm::literal_word(MachineIntegerType::UInt8, 2),
        OldMachineTerm::var(Variable(998601)),
        OldMachineTerm::bool_cast_stored(
            MachineIntegerType::UInt8,
            crate::kernel::StoredConditionTerm::variable(Variable(998602)),
        ),
    ] {
        values.push(ProgramValue::Bool(word));
    }
    for bits in [0, 0x80000000, 0x7fc00001, 0x7fc00002] {
        values.push(ProgramValue::Float32(OldMachineTerm::uint32_constant(bits)));
    }
    for bits in [0, 0x8000000000000000, 0x7ff8000000000001] {
        values.push(ProgramValue::Float64(OldMachineTerm::uint64_constant(bits)));
    }
    values.push(ProgramValue::Pointer(Pointer::new(
        Address::symbolic(Variable(998603)),
        ProgramType::Int32Pointer,
    )));
    for left in &values {
        for right in &values {
            let expected = left.cmp(right);
            for a in [StoredExecutionValue::from(left.clone()), retained(left)] {
                for b in [StoredExecutionValue::from(right.clone()), retained(right)] {
                    assert_eq!(a.cmp(&b), expected, "{left:?} vs {right:?}");
                    assert_eq!(a == b, left == right);
                    if a == b {
                        assert_eq!(hash(&a), hash(&b));
                    }
                }
            }
            let a = StoredMemoryValue::from(left.clone());
            let b = StoredMemoryValue::from(right.clone());
            assert_eq!(a.cmp(&b), expected);
            let shared = StoredMemoryValue::from(retained(left).into_value());
            assert_eq!(
                hash(&a),
                hash(&shared),
                "equal memory carriers hash equally"
            );
            assert_eq!(a == b, left == right);
            if a == b {
                assert_eq!(hash(&a), hash(&b));
            }
        }
    }
    memory_matrix(&values);
}

#[test]
fn float_storage_preserves_exact_call_argument_carrier_distinctions() {
    let _session = VerificationSession::enter();
    let word = OldMachineTerm::var(Variable(998610));
    let arguments = [
        PureFunctionArgument::Value(ProgramValue::UInt32(word.clone())),
        PureFunctionArgument::SharedMachine(SharedMachineIntegerTerm::intern(
            MachineIntegerType::UInt32,
            word,
        )),
    ];
    let values = arguments.map(|argument| {
        ProgramValue::Float32(OldMachineTerm::ClickFunctionApplication {
            name: "storage_contract".into(),
            arguments: vec![argument],
        })
    });
    assert_ne!(values[0], values[1]);
    for a in &values {
        for b in &values {
            let left = retained(a);
            let right = retained(b);
            assert_eq!(left == right, a == b);
            assert_eq!(left.cmp(&right), a.cmp(b));
            assert_eq!(left.same_native_value(&right), a == b);
            let memory_left = StoredMemoryValue::from(a.clone());
            let memory_right = StoredMemoryValue::from(b.clone());
            assert_eq!(memory_left.cmp(&memory_right), a.cmp(b));
            let mut native_key = std::collections::hash_map::DefaultHasher::new();
            ProgramStorageKey::native(a).hash_memory(&mut native_key);
            assert_eq!(hash(&memory_left), std::hash::Hasher::finish(&native_key));
            assert_eq!(memory_left.native(), a);
        }
    }
}

#[test]
fn stored_float_calls_keep_their_selected_argument_read_point() {
    for exact_first in [false, true] {
        let _session = VerificationSession::enter();
        let point = ExecutionState::new()
            .begin_function_entry_memory()
            .program_point();
        let address = Address::symbolic(Variable(998_613));
        let inputs = [exact_first, !exact_first].map(|exact| {
            let point = if exact {
                point.clone().for_exact_read()
            } else {
                point.clone().for_indexed_cell_read()
            };
            let word = OldMachineTerm::read_named(point, address.clone(), LoadKind::Float64);
            ProgramValue::Float64(OldMachineTerm::ClickFunctionApplication {
                name: "stored_float_argument".into(),
                arguments: vec![PureFunctionArgument::Value(ProgramValue::Float64(word))],
            })
        });
        let exports = KernelTermExport::float_export_count();
        let cells = [exact_first, !exact_first]
            .into_iter()
            .zip(&inputs)
            .map(|(exact, value)| {
                let local = StoredExecutionValue::from(value.clone());
                let cell = StoredMemoryValue::from(value.clone());
                let Some(KernelTermNode::FloatCall(call)) =
                    cell.value().shared().map(KernelTerm::node)
                else {
                    panic!("retained float call");
                };
                let KernelTermNode::FloatRead(read) = call.arguments[0].node() else {
                    panic!("retained float argument");
                };
                assert_eq!(read.parts().0.is_exact_read(), exact);
                assert_eq!(local.shared(), cell.value().shared());
                cell
            })
            .collect::<Vec<_>>();
        assert_eq!(cells[0], cells[1]);
        assert_eq!(cells[0].cmp(&cells[1]), std::cmp::Ordering::Equal);
        assert_eq!(hash(&cells[0]), hash(&cells[1]));
        assert_eq!(KernelTermExport::float_export_count(), exports);
        let location = Address::symbolic(Variable(998_614));
        let unrelated = Address::symbolic(Variable(998_615));
        let base = SymbolicMemory::new();
        let [first, second] = inputs.map(|value| base.clone().store(location.clone(), value));
        let second = second.store(unrelated, ProgramValue::Int32(OldMachineTerm::constant(1)));
        for (branch, expected) in [(&second, !exact_first), (&first, exact_first)] {
            let point = ProgramPoint::starting_at(branch);
            let seen_memory = point.seen_memory();
            let Some(ProgramValue::Float64(OldMachineTerm::ClickFunctionApplication {
                arguments,
                ..
            })) = seen_memory.memory().indexed_stored_value(&location)
            else {
                panic!("stored Float64 call");
            };
            let [
                PureFunctionArgument::Value(ProgramValue::Float64(OldMachineTerm::MemoryLoad(
                    read,
                    cell,
                    LoadKind::Float64,
                ))),
            ] = arguments.as_slice()
            else {
                panic!("stored call's float argument");
            };
            assert_eq!(read.is_exact_read(), expected);
            assert_eq!(cell.address(), &address);
        }
    }
}

#[test]
fn stored_float_conversions_keep_their_selected_operand_read_point() {
    for exact_first in [false, true] {
        let _session = VerificationSession::enter();
        let point = ExecutionState::new()
            .begin_function_entry_memory()
            .program_point();
        let source = Address::symbolic(Variable(998_616));
        let target = Address::symbolic(Variable(998_617));
        let words = [exact_first, !exact_first].map(|exact| {
            let point = if exact {
                point.clone().for_exact_read()
            } else {
                point.clone().for_indexed_cell_read()
            };
            ProgramValue::Float64(OldMachineTerm::PureFunctionApplication {
                name: "c_float32_to_float64".into(),
                arguments: vec![OldMachineTerm::read_named(
                    point,
                    source.clone(),
                    LoadKind::Float32,
                )],
            })
        });
        let keys = words.each_ref().map(|word| {
            let expected = ProgramStorageKey::native(word);
            let local = StoredExecutionValue::from(word.clone());
            let root = local.shared().expect("retained conversion");
            assert!(matches!(root.node(), KernelTermNode::FloatConvert { .. }));
            assert_eq!(ProgramStorageKey::shared(root), expected);
            expected
        });
        assert_eq!(keys[0], keys[1]);
        assert_eq!(keys[0].cmp(&keys[1]), std::cmp::Ordering::Equal);
        assert_eq!(hash(&keys[0]), hash(&keys[1]));
        let base = SymbolicMemory::new();
        let [first, second] = words.map(|word| base.clone().store(target.clone(), word));
        assert_eq!(first, second);
        for (branch, exact) in [(&second, !exact_first), (&first, exact_first)] {
            let point = ProgramPoint::starting_at(branch);
            let seen_memory = point.seen_memory();
            let Some(ProgramValue::Float64(OldMachineTerm::PureFunctionApplication {
                name,
                arguments,
            })) = seen_memory.memory().indexed_stored_value(&target)
            else {
                panic!("stored conversion");
            };
            assert_eq!(name, "c_float32_to_float64");
            let [OldMachineTerm::MemoryLoad(read, cell, LoadKind::Float32)] = arguments.as_slice()
            else {
                panic!("stored conversion operand");
            };
            assert_eq!(read.is_exact_read(), exact);
            assert_eq!(cell.address(), &source);
        }
    }
}

#[test]
fn boolean_connective_keys_keep_native_condition_identity_and_order() {
    let _session = VerificationSession::enter();
    let a = crate::kernel::StoredConditionTerm::variable(Variable(998670));
    let b = crate::kernel::StoredConditionTerm::variable(Variable(998671));
    let cases = [
        crate::kernel::StoredConditionTerm::constant(false),
        a.clone(),
    ];
    let roots = cases
        .iter()
        .map(|term| term.kernel_operand())
        .chain([
            crate::kernel::StoredConditionTerm::boolean_if_raw(a.clone(), b.clone(), a.clone())
                .kernel_operand(),
            crate::kernel::StoredConditionTerm::boolean_equal_raw(a, b).kernel_operand(),
            KernelTerm::checked_call(KernelType::Bool, "key_bool".into(), vec![]),
        ])
        .collect::<Vec<_>>();
    let native = roots
        .iter()
        .map(|root| ExecutionValue::Shared(root.clone()).into_native())
        .collect::<Vec<_>>();
    for (i, a) in roots.iter().enumerate() {
        for (j, b) in roots.iter().enumerate() {
            let left = StoredExecutionValue::from(ExecutionValue::Shared(a.clone()));
            let right = StoredExecutionValue::from(ExecutionValue::Shared(b.clone()));
            assert_eq!(left.cmp(&right), native[i].cmp(&native[j]));
            assert_eq!(left == right, native[i] == native[j]);
            let legacy = StoredExecutionValue::from(native[i].clone());
            assert_eq!(left, legacy);
            assert_eq!(hash(&left), hash(&legacy));
        }
    }
    memory_matrix(&native);
}

#[test]
fn integer_condition_storage_keys_preserve_written_order_and_hash() {
    use crate::kernel::{IntegerComparisonOperator as Op, IntegerTerm, SharedIntegerTerm};
    let _session = VerificationSession::enter();
    let left: SharedIntegerTerm = IntegerTerm::Variable(Variable(998672)).into();
    let right: SharedIntegerTerm = IntegerTerm::constant_i64(3).into();
    let mut cases = Vec::new();
    for (rank, operator) in [
        Op::LessThan,
        Op::LessEqual,
        Op::GreaterThan,
        Op::GreaterEqual,
        Op::Equal,
        Op::NotEqual,
    ]
    .into_iter()
    .enumerate()
    {
        for (a, b) in [(&left, &right), (&right, &left)] {
            let root = operator.written(a.clone(), b.clone()).kernel_operand();
            let key = root.condition_storage_key();

            let restored = KernelTermExport::stored_condition(&root).unwrap();
            let restored_key = restored.kernel_operand().condition_storage_key();
            assert_eq!(key, restored_key);
            assert_eq!(hash(&key), hash(&restored_key));
            cases.push((key, (rank, a.id(), b.id())));
        }
    }
    for (key, written) in &cases {
        for (other_key, other_written) in &cases {
            assert_eq!(key.cmp(other_key), written.cmp(other_written));
        }
    }
}

#[test]
fn stored_float_guards_enter_propositions_and_boolean_arguments_as_cold_roots() {
    use crate::kernel::{FloatClassification, FloatCondition, KernelFloatType};
    let _session = VerificationSession::enter();
    let word = OldMachineTerm::var(Variable(998699));
    for (format, classification) in [
        (KernelFloatType::Float32, FloatClassification::Nan),
        (KernelFloatType::Float64, FloatClassification::Finite),
    ] {
        let field = format.written_predicate(&FloatCondition::Classification {
            classification,
            value: Box::new(format.written_negate(&word)),
        });
        let root = field.root().unwrap();
        let Proposition::ConditionIs(proposition_guard, false) =
            Proposition::condition_is(field.clone(), false)
        else {
            panic!("expected the written false proposition");
        };
        assert_eq!(proposition_guard.root(), Some(root));
        let conditional = OldMachineTerm::If {
            condition: field.clone(),
            then_term: Box::new(OldMachineTerm::constant(3)),
            else_term: Box::new(OldMachineTerm::constant(4)),
        };
        let conditional = KernelTermImport::for_exact_field_inputs()
            .machine(MachineIntegerType::Int32, &conditional);
        let KernelTermNode::MachineIf { arguments } = conditional.node() else {
            panic!("expected a symbolic machine conditional");
        };
        assert_eq!(&arguments[0], root);
        let PureFunctionArgument::Value(ProgramValue::Bool(OldMachineTerm::BoolCast {
            value, ..
        })) = KernelTermExport::default().argument(root).unwrap()
        else {
            panic!("expected a symbolic Boolean argument");
        };
        assert_eq!(value.root(), Some(root));
    }
}

#[test]
fn boolean_address_predicate_owners_keep_the_root_after_rendering() {
    for warm in [false, true] {
        let weak = {
            let _session = VerificationSession::enter();
            let left = Address::symbolic(Variable(998697));
            let right = Address::symbolic(Variable(998698));
            let root =
                KernelTerm::address_equal_raw([left.shared().clone(), right.shared().clone()]);
            if warm {
                let _ = format!("{:?}", BooleanOperandView::Shared(&root));
            }
            let execution = ExecutionValue::Shared(root.clone());
            let local = StoredExecutionValue::from(execution.clone());
            let memory = StoredMemoryValue::from(execution);
            let PureFunctionArgument::Value(argument) =
                KernelTermExport::default().argument(&root).unwrap()
            else {
                panic!("expected a Boolean argument");
            };
            for value in [local.native_payload().unwrap(), memory.native(), &argument] {
                let ProgramValue::Bool(OldMachineTerm::BoolCast {
                    to: MachineIntegerType::UInt8,
                    value,
                }) = value
                else {
                    panic!("expected a C Boolean");
                };
                assert_eq!(value.root(), Some(&root));
            }
            root.downgrade()
        };
        assert!(weak.upgrade().is_none());
    }
}

#[test]
fn boolean_value_owners_retain_and_release_the_machine_comparison_root() {
    use crate::kernel::{CompareRelation, StoredConditionTerm};
    for warm in [false, true] {
        let weak = {
            let _session = VerificationSession::enter();
            let format = MachineIntegerType::Int32;
            let left = OldMachineTerm::var(Variable(998677));
            let right = OldMachineTerm::constant(3);
            let field = StoredConditionTerm::written_machine_comparison(
                format,
                CompareRelation::GreaterThan,
                [&left, &right].map(MachineOperandView::Old),
            );
            let root = field.root().unwrap().clone();
            if warm {
                assert_eq!(
                    field.written_comparison_operands(),
                    Some((format, CompareRelation::GreaterThan, [&left, &right]))
                );
            }
            let execution = ExecutionValue::Shared(root.clone());
            let local = StoredExecutionValue::from(execution.clone());
            let memory = StoredMemoryValue::from(execution);
            let descriptor = KernelTermExport::default().argument(&root).unwrap();
            let PureFunctionArgument::Value(argument) = descriptor else {
                panic!("Boolean argument");
            };
            for value in [local.native_payload().unwrap(), memory.native(), &argument] {
                let ProgramValue::Bool(OldMachineTerm::BoolCast {
                    to: MachineIntegerType::UInt8,
                    value,
                }) = value
                else {
                    panic!("byte-sized Boolean word");
                };
                assert_eq!(value.root(), Some(&root));
            }

            assert_eq!(root.has_cached_machine_leaf(), warm);
            root.downgrade()
        };
        assert!(weak.upgrade().is_none());
    }
}

#[test]
fn deep_boolean_key_construction_and_drop_use_a_small_stack() {
    std::thread::Builder::new()
        .stack_size(256 << 10)
        .spawn(|| {
            let _session = VerificationSession::enter();
            let atom = KernelTerm::variable(KernelType::Bool, Variable(998675));
            let other = KernelTerm::variable(KernelType::Bool, Variable(998676));
            let mut root = atom.clone();
            for _ in 0..4096 {
                root = KernelTerm::boolean_if_raw([atom.clone(), root, other.clone()]);
            }
            let value = StoredExecutionValue::from(ExecutionValue::Shared(root.clone()));
            assert!(!root.has_cached_native_argument());
            let _ = hash(&value);
            assert!(!root.has_cached_native_argument());
            drop(root);
            drop(value);
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn float_operation_keys_preserve_native_order_and_payloads() {
    let _session = VerificationSession::enter();
    let mut roots = Vec::new();
    for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
        let atom =
            KernelTerm::variable(KernelType::Program(format.program_type()), Variable(998690));
        roots.push(atom.clone());
        roots.push(KernelTerm::float_negate(format, atom.clone()).unwrap());
        roots.push(
            KernelTerm::float_binary(
                format,
                FloatBinaryOperator::Add,
                [atom.clone(), atom.clone()],
            )
            .unwrap(),
        );
        roots.push(KernelTerm::float_call(
            format,
            "outer".into(),
            vec![(atom.clone(), None)],
        ));
        let integer =
            KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(998691));
        roots.push(KernelTerm::float_convert(format, ProgramType::Int32, integer).unwrap());
        // A newly added opaque native word keeps its identity and native
        // ordering even when carried by an unsupported legacy float input.
        roots.push(
            KernelTermImport::default().float(
                format,
                &crate::kernel::KernelTerm::thread_handle(
                    crate::kernel::primitives::ThreadHandleId(998696),
                )
                .retained_machine_leaf()
                .unwrap(),
            ),
        );
        let native = OldMachineTerm::If {
            condition: crate::kernel::StoredConditionTerm::variable(Variable(998692)),
            then_term: Box::new(OldMachineTerm::constant(1)),
            else_term: Box::new(OldMachineTerm::constant(2)),
        };
        roots.push(KernelTermImport::default().float(format, &native));
    }
    let values = roots
        .iter()
        .map(|root| ExecutionValue::Shared(root.clone()).into_native())
        .collect::<Vec<_>>();
    for (i, a) in roots.iter().enumerate() {
        let a = StoredExecutionValue::from(ExecutionValue::Shared(a.clone()));
        let native = StoredExecutionValue::from(values[i].clone());
        assert_eq!(a, native);
        assert_eq!(hash(&a), hash(&native));
        for (j, b) in roots.iter().enumerate() {
            let b = StoredExecutionValue::from(ExecutionValue::Shared(b.clone()));
            assert_eq!(a.cmp(&b), values[i].cmp(&values[j]));
            assert_eq!(a == b, values[i] == values[j]);
        }
    }
    memory_matrix(&values);
}

#[test]
fn deep_float_key_construction_and_drop_use_a_small_stack() {
    std::thread::Builder::new()
        .stack_size(256 << 10)
        .spawn(|| {
            let _session = VerificationSession::enter();
            let mut root =
                KernelTerm::variable(KernelType::Program(ProgramType::Float32), Variable(998695));
            for _ in 0..4096 {
                root = KernelTerm::float_negate(KernelFloatType::Float32, root).unwrap();
            }
            let stored = StoredExecutionValue::from(ExecutionValue::Shared(root.clone()));
            let exports = KernelTermExport::float_export_count();
            let _ = hash(&stored);
            assert_eq!(KernelTermExport::float_export_count(), exports);
            assert!(!root.has_cached_native_argument());
            drop(root);
            drop(stored);
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn algebraic_storage_keys_preserve_native_order_and_carrier_classes() {
    let _session = crate::kernel::VerificationSession::enter();
    let variable = KernelMatch::test_scrutinee(vec![]);
    let ty = variable.algebraic_type.clone();
    let make = |node| AlgebraicTerm {
        algebraic_type: ty.clone(),
        node,
    };
    let mut values = vec![variable.clone()];
    for name in ["A", "B"] {
        for fields in [
            vec![],
            vec![AlgebraicValue::Algebraic(variable.clone())],
            vec![AlgebraicValue::Program(ProgramValue::Parameter(Box::new(
                variable.clone(),
            )))],
            vec![AlgebraicValue::Integer(IntegerTerm::Variable(Variable(
                998733,
            )))],
            vec![AlgebraicValue::Program(ProgramValue::Bool(
                OldMachineTerm::var(Variable(998734)),
            ))],
        ] {
            values.push(make(AlgebraicTermNode::Constructor {
                variant: name.into(),
                fields,
            }));
        }
    }
    let word = OldMachineTerm::var(Variable(998735));
    for arg in [
        PureFunctionArgument::Value(ProgramValue::Int32(word.clone())),
        PureFunctionArgument::SharedMachine(SharedMachineIntegerTerm::intern(
            MachineIntegerType::Int32,
            word,
        )),
        PureFunctionArgument::algebraic(variable.clone()),
        PureFunctionArgument::Value(ProgramValue::Parameter(Box::new(variable.clone()))),
    ] {
        values.push(make(AlgebraicTermNode::PureFunctionApplication {
            name: "key_call".into(),
            arguments: vec![arg],
        }));
    }
    let pointer = Pointer::new(
        Address::symbolic(Variable(998737)),
        ProgramType::Int32Pointer,
    );
    for pointer in [pointer.clone(), pointer] {
        values.push(make(AlgebraicTermNode::Constructor {
            variant: "Pointer".into(),
            fields: vec![AlgebraicValue::Program(ProgramValue::Pointer(pointer))],
        }));
    }
    for address in [998738, 998739] {
        values.push(make(AlgebraicTermNode::MemoryLoad {
            point: crate::kernel::ProgramPoint::at(&intern_memory(SymbolicMemory::new())),
            pointer: Box::new(Address::symbolic(Variable(address))),
        }));
    }
    let condition = crate::kernel::StoredConditionTerm::variable(Variable(998736));
    let branches = values[..3].to_vec();
    for branch in branches {
        values.push(make(AlgebraicTermNode::If {
            condition: condition.clone(),
            then_term: Box::new(branch.clone()),
            else_term: Box::new(variable.clone()),
        }));
    }
    for binding in [
        AlgebraicValue::Algebraic(variable.clone()),
        AlgebraicValue::Program(ProgramValue::Parameter(Box::new(variable.clone()))),
    ] {
        values.push(make(AlgebraicTermNode::Match {
            scrutinee: Box::new(variable.clone()),
            arms: vec![AlgebraicResultMatchArm {
                variant: "Arm".into(),
                bindings: vec![binding],
                body: variable.clone(),
                binding_names: BindingNames::written(&["ignored".into()]),
            }],
        }));
    }
    let natives: Vec<_> = values
        .iter()
        .map(|value| ProgramValue::Parameter(Box::new(value.clone())))
        .collect();
    let shared: Vec<_> = values
        .iter()
        .map(|value| {
            StoredExecutionValue::from(ExecutionValue::Shared(
                KernelTermImport::default().algebraic(value),
            ))
        })
        .collect();
    let native: Vec<_> = natives
        .iter()
        .cloned()
        .map(StoredExecutionValue::from)
        .collect();
    let exports = KernelTermExport::algebraic_export_count();
    for i in 0..values.len() {
        for j in 0..values.len() {
            let expected = natives[i].cmp(&natives[j]);
            assert_eq!(shared[i].cmp(&shared[j]), expected, "shared {i}/{j}");
            assert_eq!(native[i].cmp(&shared[j]), expected, "mixed {i}/{j}");
            assert_eq!(native[i] == shared[j], expected.is_eq());
            if expected.is_eq() {
                assert_eq!(hash(&native[i]), hash(&shared[j]));
            }
        }
        assert!(!shared[i].shared().unwrap().has_cached_native_argument());
    }
    assert_eq!(KernelTermExport::algebraic_export_count(), exports);
    memory_matrix(&natives);
}

#[test]
fn deep_algebraic_storage_keys_use_a_small_stack() {
    std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(|| {
            let _session = crate::kernel::VerificationSession::enter();
            let native = KernelMatch::test_scrutinee(vec![]);
            let mut root = KernelTermImport::default().algebraic(&native);
            for _ in 0..4096 {
                root = KernelConstructor {
                    algebraic_type: native.algebraic_type.clone(),
                    variant: "Deep".into(),
                    fields: vec![root],
                }
                .into_term();
            }
            let stored = StoredExecutionValue::from(ExecutionValue::Shared(root));
            let _ = hash(&stored);
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn complete_word_keys_keep_numeric_carriers_provenance_and_tags() {
    use std::collections::{BTreeMap, HashMap};
    let _session = VerificationSession::enter();
    let address = Address::symbolic(Variable(998755));
    let pointer = Pointer::new(address, ProgramType::Int32Pointer);
    let word = OldMachineTerm::uint64_constant(17);
    let mut values = vec![ProgramValue::Void];
    for numeric in [
        ProgramValue::Int64(word.clone()),
        ProgramValue::UInt64(word),
    ] {
        for kind in [
            PointerIntegerKind::Exact,
            PointerIntegerKind::Tagged,
            PointerIntegerKind::unchanged_word(),
            PointerIntegerKind::Word {
                changed_bits: 8,
                unchecked: Vec::new(),
            },
        ] {
            for pointer in [
                pointer.clone(),
                pointer.clone().with_type(ProgramType::VoidPointer),
                pointer
                    .clone()
                    .with_provenance(Address::symbolic(Variable(998756))),
            ] {
                values.push(ProgramValue::PointerInteger(PointerIntegerValue {
                    numeric: Box::new(numeric.clone()),
                    pointer: Box::new(pointer),
                    kind: kind.clone(),
                }));
            }
        }
    }
    let native: Vec<_> = values.iter().map(ProgramStorageKey::native).collect();
    let retained: Vec<_> = values
        .iter()
        .map(|value| {
            let root =
                KernelTermImport::default().argument(&PureFunctionArgument::Value(value.clone()));
            ProgramStorageKey::shared(&root)
        })
        .collect();
    for (insert, probe) in [(&native, &retained), (&retained, &native)] {
        let ordered: BTreeMap<_, _> = insert.iter().zip(&values).collect();
        let hashed: HashMap<_, _> = insert.iter().zip(&values).collect();
        for (i, key) in probe.iter().enumerate() {
            assert_eq!(ordered.get(key), Some(&&values[i]));
            assert_eq!(hashed.get(key), Some(&&values[i]));
            for (j, other) in insert.iter().enumerate() {
                assert_eq!(key.cmp(other), values[i].cmp(&values[j]));
            }
            assert_eq!(
                hash(&StoredMemoryValue::from(values[i].clone())),
                hash(&values[i])
            );
        }
    }
}

#[test]
fn pointer_storage_keys_preserve_the_complete_native_identity_tuple() {
    let _session = VerificationSession::enter();
    let pointer = Pointer::new(
        Address::symbolic(Variable(998750)),
        ProgramType::Int32Pointer,
    );
    let other = Address::symbolic(Variable(998751));
    let mut values = vec![
        pointer.clone(),
        pointer.clone(),
        pointer.clone().with_type(ProgramType::VoidPointer),
        pointer.clone().with_provenance(other.clone()),
        pointer.clone().with_bounds_owner(Some(other.clone())),
        pointer.clone().with_root_bounds(),
        pointer
            .clone()
            .with_root_bounds()
            .with_bounds_owner(Some(other.clone())),
    ];
    for width in [0, 1, 8] {
        values.push(pointer.clone().with_bounds(Some(SubobjectBounds::new(
            other.clone(),
            OldMachineTerm::constant(width),
        ))));
    }
    for offset in [
        AddressOffset::constant(-1),
        AddressOffset::constant(0),
        AddressOffset::variable(Variable(998752)),
        AddressOffset::raw_add(
            AddressOffset::variable(Variable(998752)),
            AddressOffset::constant(1),
        ),
        AddressOffset::scaled_int32_node(OldMachineTerm::var(Variable(998753)), 4),
        AddressOffset::scaled_int64_node(OldMachineTerm::var(Variable(998754)), 8, false),
        AddressOffset::scaled_int64_node(OldMachineTerm::var(Variable(998754)), 8, true),
    ] {
        values.push(Pointer::new(
            other.with_offset(offset),
            ProgramType::Int32Pointer,
        ));
    }
    let natives: Vec<_> = values.iter().cloned().map(ProgramValue::Pointer).collect();
    let shared: Vec<_> = natives
        .iter()
        .cloned()
        .map(|value| StoredExecutionValue::from(ExecutionValue::retain_formed_pointer(value)))
        .collect();
    let stored: Vec<_> = natives
        .iter()
        .cloned()
        .map(StoredExecutionValue::from)
        .collect();
    let exports = KernelTermExport::machine_export_count();
    for i in 0..values.len() {
        for j in 0..values.len() {
            let expected = natives[i].cmp(&natives[j]);
            assert_eq!(shared[i].cmp(&shared[j]), expected, "shared {i}/{j}");
            assert_eq!(stored[i].cmp(&shared[j]), expected, "mixed {i}/{j}");
            assert_eq!(stored[i] == shared[j], expected.is_eq());
            if expected.is_eq() {
                assert_eq!(hash(&stored[i]), hash(&shared[j]));
            }
        }
        assert!(!shared[i].shared().unwrap().has_cached_native_argument());
    }
    // The selected scalar subobject widths use their explicit compatibility
    // reader; no enclosing pointer descriptor is produced.
    assert!(KernelTermExport::machine_export_count() - exports <= 3);
    memory_matrix(&natives);
}

#[test]
fn deep_pointer_storage_keys_use_a_small_stack() {
    std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(|| {
            use crate::kernel::{KernelAddressOffset, SharedAddress};
            let _session = VerificationSession::enter();
            let value = Pointer::new(
                Address::symbolic(Variable(998755)),
                ProgramType::Int32Pointer,
            )
            .into_shared();
            let mut payload = value.node().clone();
            let atom = KernelAddressOffset::Variable(Variable(998756))
                .into_shared()
                .unwrap();
            let mut offset = atom.clone();
            for _ in 0..4096 {
                offset = KernelAddressOffset::Add([offset, atom.clone()])
                    .into_shared()
                    .unwrap();
            }
            payload.address = SharedAddress::new(payload.address.block(), offset);
            payload.provenance = payload.address.clone();
            let stored = StoredExecutionValue::from(ExecutionValue::Shared(
                KernelTerm::shared_pointer_value(SharedPointer::new(payload)),
            ));
            let _ = hash(&stored);
            assert!(!stored.shared().unwrap().has_cached_native_argument());
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn memory_numeric_keys_keep_native_syntax_instead_of_local_observations() {
    let _session = VerificationSession::enter();
    let word = OldMachineTerm::var(Variable(998795));
    let call = |arg| {
        ProgramValue::UInt32(OldMachineTerm::ClickFunctionApplication {
            name: "memory_carrier_key".into(),
            arguments: vec![arg],
        })
    };
    let a = call(PureFunctionArgument::Value(ProgramValue::UInt32(
        word.clone(),
    )));
    let b = call(PureFunctionArgument::SharedMachine(
        SharedMachineIntegerTerm::intern(MachineIntegerType::UInt32, word),
    ));
    assert_ne!(a, b);
    assert_eq!(
        StoredExecutionValue::from(a.clone()),
        StoredExecutionValue::from(b.clone())
    );
    let cells = [
        StoredMemoryValue::from(a.clone()),
        StoredMemoryValue::from(b.clone()),
    ];
    assert_ne!(cells[0], cells[1]);
    assert_eq!(cells[0].cmp(&cells[1]), a.cmp(&b));
    let root = KernelTermImport::default().argument(&PureFunctionArgument::Value(b));
    let retained = StoredMemoryValue::from(ExecutionValue::Shared(root));
    assert_eq!(cells[1], retained);
    assert_eq!(hash(&cells[1]), hash(&retained));
}

#[test]
fn memory_hash_collisions_still_compare_values() {
    #[derive(Default)]
    struct Collision;
    impl Hasher for Collision {
        fn finish(&self) -> u64 {
            0
        }
        fn write(&mut self, _: &[u8]) {}
    }
    let _session = VerificationSession::enter();
    let values = [
        0,
        0x8000000000000000,
        0x7ff8000000000001,
        0x7ff8000000000002,
    ]
    .map(|bits| ProgramValue::Float64(OldMachineTerm::uint64_constant(bits)));
    let mut map = std::collections::HashMap::<
        StoredMemoryValue,
        usize,
        std::hash::BuildHasherDefault<Collision>,
    >::default();
    for (i, value) in values.iter().enumerate() {
        map.insert(StoredMemoryValue::from(value.clone()), i);
    }
    assert_eq!(map.len(), values.len());
    for (i, value) in values.iter().enumerate() {
        let root =
            KernelTermImport::default().argument(&PureFunctionArgument::Value(value.clone()));
        assert_eq!(
            map.get(&StoredMemoryValue::from(ExecutionValue::Shared(root))),
            Some(&i)
        );
    }
}

#[test]
fn mixed_call_storage_keys_keep_each_arguments_written_read() {
    let _session = VerificationSession::enter();
    let point = ExecutionState::new()
        .begin_function_entry_memory()
        .program_point();
    let address = Address::symbolic(Variable(998807));
    let store = |exact| {
        let point = if exact {
            point.clone().for_exact_read()
        } else {
            point.clone().for_indexed_cell_read()
        };
        let read = OldMachineTerm::read_named(point, address.clone(), LoadKind::Bits64);
        let call = OldMachineTerm::ClickFunctionApplication {
            name: "observe".into(),
            arguments: vec![PureFunctionArgument::Value(ProgramValue::UInt64(read))],
        };
        let value = ProgramValue::UInt8(call);
        let key = ProgramStorageKey::native(&value);
        let stored = RetainedProgramValue::from(value);
        assert_eq!(stored.storage_key(), &key);
        let StoredProgramPayload::Machine {
            written: WrittenMachineProducer::MixedCall(_),
            output,
            ..
        } = &stored.0.value
        else {
            panic!("selected mixed call")
        };
        assert!(output.get().is_none());
        stored
    };
    for first in [false, true] {
        let a = store(first);
        let b = store(!first);
        assert_eq!(a.storage_key(), b.storage_key());
        for (stored, exact) in [(b, !first), (a, first)] {
            let ProgramValue::UInt8(OldMachineTerm::ClickFunctionApplication { arguments, .. }) =
                stored.old_form()
            else {
                panic!("stored call")
            };
            let [
                PureFunctionArgument::Value(ProgramValue::UInt64(OldMachineTerm::MemoryLoad(
                    point,
                    _,
                    _,
                ))),
            ] = arguments.as_slice()
            else {
                panic!("written read")
            };
            assert_eq!(point.is_exact_read(), exact);
        }
    }
}
