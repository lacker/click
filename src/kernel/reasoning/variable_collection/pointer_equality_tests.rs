use super::*;

#[derive(Debug, PartialEq)]
struct Variables {
    free: BTreeSet<Variable>,
    capture: BTreeSet<Variable>,
    integers: BTreeSet<Variable>,
    machines: BTreeSet<Variable>,
    maximum: u64,
}

fn collect(view: BooleanOperandView<'_>) -> Variables {
    let mut free = BTreeSet::new();
    collect_boolean_bitvector_variables(view, &mut free);
    let mut capture = BTreeSet::new();
    collect_condition_capture_variables(view, &mut capture, &mut SeenTerms::default());
    let (mut integers, mut machines) = Default::default();
    collect_condition_binder_variables(
        view,
        &mut integers,
        &mut machines,
        &mut SeenTerms::default(),
    );
    Variables {
        free,
        capture,
        integers,
        machines,
        maximum: collect_condition_scope_summary(view, &mut HashMap::new()).max,
    }
}

#[test]
fn stored_pointer_and_offset_equality_collect_fold_and_pointer_domains_under_a_binder() {
    let bound = QuantifierBinder::of_height(0);
    let free = Variable(991001);
    let acc = Variable(991010);
    let item = Variable(991011);
    let count = Variable(991002);
    let provenance = Variable(991003);
    let owner = Variable(991004);
    let start = Variable(991005);
    let width = Variable(991012);
    let declarations = [
        ("first", ProgramType::Int32),
        ("second", ProgramType::Int64),
    ];
    for order in [declarations, [declarations[1], declarations[0]]] {
        let _session = crate::kernel::VerificationSession::enter();
        let index = OldMachineTerm::RangeFold {
            start: OldMachineTerm::Variable(*bound).into(),
            end: OldMachineTerm::Variable(free).into(),
            initial: OldMachineTerm::constant(0).into(),
            accumulator: acc,
            item,
            body: OldMachineTerm::Variable(item).into(),
        };
        let offset = AddressOffset::scaled_int32_node(index, 4);
        let pointers = order.map(|(name, ty)| {
            let function = LocalFunctionId::new(None, "collected_pointer_equality".into());
            let binding = LocalBindingId::new(function, false, 0, Some(name.into()));
            binding.initialize_program_type(ty);
            let address = Address::new(
                AddressBase::AutomaticLocal {
                    binding,
                    instance: LocalStorageInstance::Implicit,
                },
                offset.clone(),
            );
            Pointer::new(address, ProgramType::Int32Pointer)
                .with_provenance(Address::symbolic(provenance))
                .with_bounds_owner(Some(Address::symbolic(owner)))
                .with_bounds(Some(SubobjectBounds::new(
                    Address::symbolic(start),
                    OldMachineTerm::Variable(width),
                )))
                .with_element_count(OldMachineTerm::Variable(count))
        });
        assert_eq!(pointers[0].address(), pointers[1].address());
        let [left, right] = pointers;
        let pointer_root =
            KernelTerm::pointer_equal_raw([left.shared().clone(), right.shared().clone()]);
        let offsets = [offset, AddressOffset::constant(3)];
        let offset_root =
            KernelTerm::address_offset_equal_raw(offsets.each_ref().map(|x| x.shared().clone()));
        let [a, b] = offsets;
        for (root, written, expected_free) in [
            (
                offset_root,
                OldConditionTerm::AddressOffsetEqual(a.into(), b.into()),
                BTreeSet::from([*bound, free]),
            ),
            (
                pointer_root,
                OldConditionTerm::PointerEqual(left.into(), right.into()),
                BTreeSet::from([*bound, free, provenance, owner, start, count]),
            ),
        ] {
            let condition = StoredConditionTerm::from_root(root.clone()).unwrap();
            let reference = collect(BooleanOperandView::Native(&written));
            assert_eq!(reference.free, expected_free);
            assert_eq!(reference.machines, BTreeSet::from([acc, item]));
            assert_eq!(reference.maximum, item.0);
            for cached in [false, true] {
                if cached {
                    condition.old_form();
                }
                let view = condition.variable_collection_view();
                assert!(matches!(view, BooleanOperandView::Shared(_)));
                assert_eq!(collect(view), reference);
                if let KernelTermNode::PointerEqual(pair) = root.node() {
                    for (pointer, (name, ty)) in pair.arguments().iter().zip(order) {
                        let AddressBase::AutomaticLocal { binding, .. } =
                            pointer.node().address.atom()
                        else {
                            panic!("expected local")
                        };
                        assert_eq!(
                            (binding.spelling(), binding.program_type()),
                            (Some(name), Some(ty))
                        );
                    }
                }
                let quantified = Proposition::ForAll {
                    name: BinderName::written("index"),
                    var: bound,
                    sort: Sort::ProgramInt32,
                    body: Proposition::condition_is(condition.clone(), true).into(),
                };
                let mut actual = BTreeSet::new();
                collect_proposition_bitvector_variables(&quantified, &mut actual);
                assert_eq!(
                    actual,
                    expected_free
                        .difference(&BTreeSet::from([*bound]))
                        .copied()
                        .collect()
                );
                let mut binders = BTreeSet::new();
                collect_proposition_bound_variables(&quantified, &mut binders);
                assert_eq!(binders, BTreeSet::from([*bound, acc, item]));
                assert_eq!(condition.available_written().is_some(), cached);
                crate::instrumentation::with_run_work_limit(2, || {
                    let _scope = crate::instrumentation::CheckedCollectionScope::new();
                    assert_eq!(
                        collect_condition_scope_summary(view, &mut HashMap::new()).max,
                        0
                    );
                    assert!(crate::instrumentation::checked_collection_exhausted());
                });
            }
        }
    }
}
