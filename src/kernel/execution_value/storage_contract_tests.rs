use super::*;
use crate::kernel::VerificationSession;
use std::hash::{Hash, Hasher};

fn hash(value: &impl Hash) -> u64 {
    let mut state = std::collections::hash_map::DefaultHasher::new();
    value.hash(&mut state);
    state.finish()
}

fn retained(value: &ProgramValue) -> StoredExecutionValue {
    let root = KernelTermImport::default().argument(&PureFunctionArgument::Value(value.clone()));
    ExecutionValue::Shared(root).into()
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
fn nonnumeric_storage_keys_preserve_native_pairwise_order_and_hash_classes() {
    let _session = VerificationSession::enter();
    let mut values = vec![ProgramValue::Void];
    for word in [
        OldMachineTerm::ThreadHandle(crate::kernel::primitives::ThreadHandleId(998696)),
        OldMachineTerm::Constant {
            format: MachineIntegerType::UInt8,
            bits: 2,
        },
        OldMachineTerm::Variable(Variable(998601)),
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
    let word = OldMachineTerm::Variable(Variable(998610));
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
            assert!(root.cached_condition_output().is_none());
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
fn boolean_value_owners_retain_and_release_the_machine_comparison_root() {
    use crate::kernel::{CompareRelation, StoredConditionTerm};
    for warm in [false, true] {
        let weak = {
            let _session = VerificationSession::enter();
            let format = MachineIntegerType::Int32;
            let left = OldMachineTerm::Variable(Variable(998677));
            let right = OldMachineTerm::constant(3);
            let field = StoredConditionTerm::written_machine_comparison(
                format,
                CompareRelation::GreaterThan,
                [&left, &right].map(MachineOperandView::Old),
            );
            let root = field.root().unwrap().clone();
            if warm {
                root.retain_old_condition_output(OldConditionTerm::Compare {
                    format,
                    relation: CompareRelation::GreaterThan,
                    left: Box::new(left),
                    right: Box::new(right),
                });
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
                assert_eq!(value.available_written().is_some(), warm);
            }
            assert_eq!(root.cached_condition_output().is_some(), warm);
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
        roots.push(KernelTermImport::default().float(
            format,
            &OldMachineTerm::ThreadHandle(crate::kernel::primitives::ThreadHandleId(998696)),
        ));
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
                OldMachineTerm::Variable(Variable(998734)),
            ))],
        ] {
            values.push(make(AlgebraicTermNode::Constructor {
                variant: name.into(),
                fields,
            }));
        }
    }
    let word = OldMachineTerm::Variable(Variable(998735));
    for arg in [
        PureFunctionArgument::Value(ProgramValue::Int32(word.clone())),
        PureFunctionArgument::SharedMachine(SharedMachineIntegerTerm::intern(
            MachineIntegerType::Int32,
            word,
        )),
        PureFunctionArgument::Algebraic(variable.clone()),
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
        AddressOffset::scaled_int32_node(OldMachineTerm::Variable(Variable(998753)), 4),
        AddressOffset::scaled_int64_node(OldMachineTerm::Variable(Variable(998754)), 8, false),
        AddressOffset::scaled_int64_node(OldMachineTerm::Variable(Variable(998754)), 8, true),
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
    let word = OldMachineTerm::Variable(Variable(998795));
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
