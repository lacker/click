#[test]
fn loadable_count_production_retains_growing_bound_dags() {
    let mut baselines = [None, None];
    for size in [4, 16, 64, 256] {
        let _session = VerificationSession::enter();
        for wide in [false, true] {
            let format = if wide {
                MachineIntegerType::UInt64
            } else {
                MachineIntegerType::Int32
            };
            let zero = if wide {
                OldMachineTerm::uint64_constant(0)
            } else {
                OldMachineTerm::constant(0)
            };
            let mut end = KernelTerm::retained_machine_operand(
                format,
                MachineOperandView::Old(&OldMachineTerm::var(Variable(10993702))),
            );
            for _ in 0..size {
                end = KernelTerm::machine_binary_shared(
                    format,
                    MachineBinaryOp::Add,
                    [end.clone(), end],
                );
            }
            let mut range = if wide {
                MemoryRange::new_wide(Address::symbolic(Variable(10993703)), zero.clone(), zero, 1)
            } else {
                MemoryRange::new_with_element_width(
                    Address::symbolic(Variable(10993703)),
                    zero.clone(),
                    zero,
                    1,
                )
            };
            range.end_bound = StoredMachineTerm::from_value(end.clone().into()).unwrap();
            let exports = crate::kernel::KernelTermExport::machine_export_count();
            let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
                for _ in 0..32 {
                    let Proposition::MemoryLoadable { bytes, .. } =
                        range.loadable_fact(&SymbolicMemory::new(), Default::default())
                    else {
                        unreachable!()
                    };
                    assert_eq!(bytes.root(), Some(&end));
                }
            });
            assert_eq!(
                crate::kernel::KernelTermExport::machine_export_count(),
                exports
            );
            assert!(!end.has_cached_native_argument());
            assert_eq!(
                work,
                *baselines[usize::from(wide)].get_or_insert(work),
                "size={size}, wide={wide}"
            );
        }
    }
}

#[test]
fn virtual_interface_lookup_uses_one_method_key() {
    for size in [8, 32, 128, 512] {
        let mut environment = ExecutionEnvironment::new();
        for index in 0..size {
            let method = ProgramFunction::new(
                ProgramType::Void,
                format!("method_{index}"),
                vec![],
                ProgramStatement::Skip,
            )
            .with_contract(
                vec![],
                vec![],
                vec![],
                vec![FunctionContractClaim::body_safety()],
                true,
            );
            let rule = crate::kernel::program_external_function_rule(method).unwrap();
            environment = environment.with_cpp_virtual_rule(rule);
        }
        let name = format!("method_{}", size / 2);
        let ((hit, miss), work) = crate::instrumentation::measure_deterministic_work(|| {
            (
                environment.get_call_function(&name, CallDispatch::CppVirtual),
                environment.get_call_function("missing", CallDispatch::CppVirtual),
            )
        });
        assert_eq!(hit.unwrap().name(), name);
        assert!(miss.is_none());
        assert!(
            environment
                .get_call_function(&name, CallDispatch::Direct)
                .is_none()
        );
        assert_eq!(work, 2, "{size}: virtual interface lookup work");
    }
}

#[test]
fn reference_binding_rule_lookup_uses_one_conversion_key() {
    for size in [8, 32, 128, 512] {
        let mut environment = ExecutionEnvironment::new();
        let binding = |index| {
            ReferenceBindingContract::Rust(RustBindingContract {
                conversion: RustObjectConversion {
                    record: format!("Record{index}"),
                    trait_name: "Interface".into(),
                },
                kind: ReferenceBindingKind::AcquireShared,
            })
        };
        let descriptor = ProgramFunction::new(
            ProgramType::Void,
            "reference binding",
            vec![],
            ProgramStatement::Skip,
        )
        .with_contract(
            vec![],
            vec![],
            vec![],
            vec![FunctionContractClaim::body_safety()],
            true,
        );
        let rule = crate::kernel::program_external_function_rule(descriptor).unwrap();
        for index in 0..size {
            environment = environment.with_reference_binding_rule(binding(index), rule.clone());
            let cpp = ReferenceBindingContract::Cpp(CppBindingContract {
                conversion: CppObjectConversion::new(&format!("Record{index}"), "Interface"),
                kind: ReferenceBindingKind::AcquireShared,
            });
            environment = environment.with_reference_binding_rule(cpp, rule.clone());
        }
        let acquire = binding(size / 2);
        let release = acquire.release();
        let ((hit, miss), work) = crate::instrumentation::measure_deterministic_work(|| {
            (
                environment.get_reference_binding_rule(&acquire),
                environment.get_reference_binding_rule(&release),
            )
        });
        assert!(hit.is_some());
        assert!(miss.is_none());
        assert_eq!(work, 2, "{size}: binding contract lookup work");
    }
}

#[test]
fn a_loadability_fact_quotes_its_point_state_under_stacked_views() {
    // Each proof-only view names one more cell of the same entry state. A
    // fact at that point quotes the point's own memory, at the same cost
    // however many views are stacked on it.
    let mut work = Vec::new();
    for size in [1u64, 4, 16] {
        let _session = VerificationSession::enter();
        let entry = crate::kernel::ExecutionState::new().begin_function_entry_memory();
        let mut top = entry.clone();
        for index in 0..size {
            let named = top.memory().clone().materialize_named_cell(
                Address::new(
                    crate::kernel::AddressBase::ExternalArgument,
                    crate::kernel::AddressOffset::constant(4 * index as i64),
                ),
                ProgramValue::Int32(OldMachineTerm::constant(index as u32)),
            );
            top = top.with_materialized_memory_at_current_point(named);
        }
        assert_ne!(top.memory(), entry.memory());
        assert_eq!(top.memory_point().id(), entry.memory_point().id());
        let base = Address::new(
            crate::kernel::AddressBase::ExternalArgument,
            crate::kernel::AddressOffset::constant(0),
        );
        let (fact, units) = crate::instrumentation::measure_deterministic_work(|| {
            Proposition::memory_loadable(
                top.memory(),
                top.memory_point(),
                base.clone(),
                OldMachineTerm::constant(4).into(),
                false,
            )
        });
        let Proposition::MemoryLoadable { memory, .. } = &fact else {
            unreachable!()
        };
        assert_eq!(memory, entry.memory(), "{size} views");
        work.push(units);
    }
    assert!(work.iter().all(|units| *units == work[0]), "{work:?}");
}
