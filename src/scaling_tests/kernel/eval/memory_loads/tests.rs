use crate::kernel::assumptions::PointerDomain;
// Scaling tests of `src/kernel/eval/memory_loads.rs` (module `tests`): deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;

/// Naming a load after a call whose kept memory shares the load's block
/// asks whether the load's address is one of the kept ranges' bases. A
/// load through a pointer read out of memory registers that read, and the
/// reads its own address depends on, in the asking context's equality
/// graph. Naming walks are known-free, so they ask in one empty
/// context per session: each read is registered once, and naming the
/// load after each later call costs the same however deep the address's
/// chain of reads is. A fresh context per walk paid for the whole chain
/// again at every call, which made each call step slower in proportion
/// to how its arguments were reached.
#[test]
fn naming_a_load_after_a_call_is_flat_in_its_address_read_depth() {
    use crate::kernel::primitives::{CallKeptOwnership, CallKeptRanges};
    const CALLS: u64 = 8;
    let mut samples = Vec::new();
    for depth in [1_u64, 2, 4, 8, 16] {
        let _session = crate::kernel::VerificationSession::enter();
        let empty = PureFactContext::new();
        let base = SymbolicMemory::new();
        let read = |address: &Address| {
            let ProgramValue::Pointer(value) = canonicalized_symbolic_load_value_with_identity(
                &base,
                ReadContext::at(&ProgramPoint::of_memory(&base)),
                address,
                ProgramType::Int32Pointer,
                &mut Vec::new().into(),
                &empty,
                None,
                LoadPurpose::Logical,
            )
            .unwrap() else {
                panic!("expected a typed pointer read");
            };
            value.address().clone()
        };
        let mut array = Address::symbolic(Variable(992_000));
        for _ in 0..depth {
            array = read(&array);
        }
        let element =
            |index: u64| array.offset_by_elements(OldMachineTerm::var(Variable(index)), 4);
        let range = |start: Address| {
            MemoryRange::new(
                start,
                OldMachineTerm::constant(0),
                OldMachineTerm::constant(1),
            )
        };
        // The callee may write one element, and the caller keeps another,
        // each at an unrelated index: neither decides the cell.
        let written = [range(element(992_101))];
        let kept = CallKeptOwnership::new(
            ResourceContext::new(),
            CallKeptRanges::new(
                ResourceContext::new()
                    .unchecked_with_facts([ResourceFact::own_memory(range(element(992_102)))]),
                Vec::new(),
                None,
            ),
            &empty,
        );
        let cell = element(992_103);
        let mut memory = base.clone();
        let mut work = Vec::new();
        for call in 0..CALLS {
            memory = memory.with_call_memory_havoc(
                Variable(992_200 + call),
                &written,
                &empty,
                Some(&kept),
            );
            let load = OldMachineTerm::read_named(
                ProgramPoint::at(&(crate::kernel::intern_memory_ref(&memory))),
                Box::new(cell.clone()),
                LoadKind::Int32,
            );
            let (named, units) = crate::instrumentation::measure_deterministic_work(|| {
                load_variable_for_term(&load)
            });
            assert!(named.is_some(), "a load term has a name");
            work.push(units);
        }
        // The first call registers the chain; every later one is the
        // per-call cost being measured.
        let later = work[1..].iter().copied().max().unwrap();
        samples.push((depth, later));
    }
    eprintln!("naming after a call (address read depth, units): {samples:?}");
    let (_, shallow) = samples[0];
    for (depth, units) in &samples {
        assert!(
            *units <= shallow + 8,
            "naming after a call grew with address read depth {depth}: {samples:?}"
        );
    }
}

#[test]
fn pointer_read_observations_check_frames_scope_and_scaling() {
    let _session = crate::kernel::VerificationSession::enter();
    let address = Address::symbolic(Variable(960_000));
    let alias = Address::symbolic(Variable(960_001));
    let base = SymbolicMemory::new();
    let empty = PureFactContext::new();
    let facts = empty.clone().assume_condition_field(
        StoredConditionTerm::address_equal(&address.clone(), &alias.clone()),
        true,
    );
    let read = |memory: &SymbolicMemory, address: &Address, purpose| {
        let ProgramValue::Pointer(value) = canonicalized_symbolic_load_value_with_identity(
            memory,
            ReadContext::at(&ProgramPoint::of_memory(memory)),
            address,
            ProgramType::Int32Pointer,
            &mut Vec::new().into(),
            &empty,
            None,
            purpose,
        )
        .unwrap() else {
            panic!("expected a typed pointer read");
        };
        value.address().clone()
    };
    let left = read(&base, &address, LoadPurpose::Logical);
    let right = read(&base, &alias, LoadPurpose::Logical);
    let equal = |left: &Address, right: &Address, facts: &PureFactContext| {
        crate::kernel::memory_history::pointer_read_has_recorded_value(left, right, facts)
    };
    assert!(equal(&left, &right, &facts));
    assert!(!equal(&left, &right, &empty));
    let partial = base
        .clone()
        .store(address.offset_by_bytes(4), ProgramValue::Int32(0u32.into()));
    let changed = read(&partial, &address, LoadPurpose::Logical);
    assert!(!equal(&left, &changed, &facts));
    let replaced = base.clone().store(
        address.clone(),
        ProgramValue::typed_pointer(Address::null(), ProgramType::Int32Pointer),
    );
    let changed = read(&replaced, &address, LoadPurpose::Logical);
    assert!(!equal(&left, &changed, &facts));
    let mut previous = None;
    for count in [16_u64, 64, 256, 1024] {
        for index in 0..count {
            read(
                &base,
                &Address::symbolic(Variable(970_000 + index)),
                LoadPurpose::Logical,
            );
        }
        let (proved, work) =
            crate::instrumentation::measure_deterministic_work(|| equal(&left, &right, &facts));
        assert!(proved);
        if let Some(previous) = previous {
            assert!(work <= previous + 16, "{count}: {work} after {previous}");
        }
        previous = Some(work);
    }
    // A typed read is named by its definition: the name decodes to the read
    // itself, not to a per-epoch observation of it.
    let decode = |value: &Address| {
        value
            .as_loaded_value()
            .map(|read| (read.point.seen_memory().arena_id(), read.defining_address))
    };
    let original = decode(&left).unwrap();
    assert_eq!(original.1, address);
    let saved = capture_load_variable_registry();
    begin_load_origin_epoch();
    // A volatile read, and a scalar load of the same cell, are not pointer
    // reads of it and prove nothing about one.
    let volatile = read(&base, &address, LoadPurpose::VolatileProgram);
    assert!(latest_pointer_read_observation(&volatile).is_none());
    assert!(decode(&volatile).is_none());
    assert!(!equal(&left, &volatile, &facts));
    let scalar = OldMachineTerm::read_named(
        ProgramPoint::at(&(intern_memory(base.clone()))),
        Box::new(address.clone()),
        LoadKind::Int32,
    );
    let scalar = Address::symbolic(load_variable_for_term(&scalar).unwrap().0);
    assert!(latest_pointer_read_observation(&scalar).is_none());
    assert!(decode(&scalar).is_none());
    assert!(!equal(&left, &scalar, &facts));
    restore_load_variable_registry(&saved);
    assert_eq!(decode(&left), Some(original.clone()));
    // The load carries its point and cell, so clearing the interner leaves
    // the term's own definition in place (`design/loads.md`, "Terms").
    clear_load_variable_registry();
    assert_eq!(decode(&left), Some(original));
}

#[test]
fn logical_reads_of_a_returned_field_share_checked_alias_identity() {
    let field = Address::new("local:parent-guard".into(), AddressOffset::constant(8));
    let alias = Address::symbolic(Variable(944_019));
    let before = SymbolicMemory::new()
        .with_block(field.base.clone(), 16)
        .store(
            field.clone(),
            ProgramValue::Int32(OldMachineTerm::constant(1)),
        );
    let range = MemoryRange::new_with_element_width(field.clone(), 0u32.into(), 4u32.into(), 1);
    let memory =
        before.with_call_memory_havoc(Variable(944_020), &[range], &PureFactContext::new(), None);
    let facts = PureFactContext::new().assume_condition_field(
        StoredConditionTerm::address_equal(&alias.clone(), &field.clone()),
        true,
    );
    let read = |pointer, assumptions: &PureFactContext| {
        evaluate_logical_memory_load_paths(
            &memory,
            pointer,
            ProgramType::Int32,
            Vec::new().into(),
            Vec::new(),
            assumptions,
        )
    };
    let direct = read(field.clone(), &facts);
    let returned = read(alias.clone(), &facts);
    assert!(matches!(
        direct[0].outcome,
        ExpressionOutcome::Value(ProgramValue::Int32(_))
    ));
    let ExpressionOutcome::Value(ProgramValue::Int32(left)) = &direct[0].outcome else {
        panic!("scalar read expected");
    };
    let ExpressionOutcome::Value(ProgramValue::Int32(right)) = &returned[0].outcome else {
        panic!("scalar read expected");
    };
    assert!(
        facts.equality_graph.are_int32_equal(left, right),
        "the shared graph must retain the producer's projection equation"
    );
    assert!(
        !PureFactContext::new()
            .equality_graph
            .are_int32_equal(left, right),
        "projection identity does not supply an address alias"
    );
    let capture = crate::kernel::memory_history::CheckedLoadEqualityCapture::start();
    assert!(facts.memory_loads_proven_equal(left, right));
    let evidence = capture.finish();
    assert!(!evidence.is_empty());
    assert!(evidence.iter().all(|proof| proof.checks(&facts)));
    assert!(
        evidence
            .iter()
            .all(|proof| !proof.checks(&PureFactContext::new()))
    );
    let mut work = Vec::new();
    for count in [4, 16, 64, 256] {
        let mut context = facts.clone();
        for index in 0..count {
            context = context.assume_condition_field(
                StoredConditionTerm::int32_equal(
                    OldMachineTerm::var(Variable(960_000 + index)),
                    OldMachineTerm::constant(index as u32),
                ),
                true,
            );
        }
        let (valid, units) = crate::instrumentation::measure_deterministic_work(|| {
            let capture = crate::kernel::memory_history::CheckedLoadEqualityCapture::start();
            let equal = context.memory_loads_proven_equal(left, right);
            let evidence = capture.finish();
            equal && !evidence.is_empty() && evidence.iter().all(|proof| proof.checks(&context))
        });
        assert!(valid);
        work.push(units);
    }
    assert!(
        work[3] <= work[0] * 4 + 64,
        "ambient alias-equality scan: {work:?}"
    );
    let retained = facts.clone().assume_condition_field(
        StoredConditionTerm::int32_equal(right.clone(), 42u32.into()),
        true,
    );
    for value in [ProgramValue::Int32(7u32.into()), crate::kernel::uint8(7u32)] {
        let changed = memory.clone().store(field.clone(), value);
        let paths = evaluate_logical_memory_load_paths(
            &changed,
            field.clone(),
            ProgramType::Int32,
            ExecutionFacts::new(),
            vec![],
            &retained,
        );
        let ExpressionOutcome::Value(ProgramValue::Int32(after)) = &paths[0].outcome else {
            panic!("scalar after overwrite");
        };
        assert!(
            !retained.equality_graph.are_int32_equal(right, after),
            "a whole or partial overwrite cannot share the old observation"
        );
        assert!(
            retained
                .equality_graph
                .are_int32_equal(right, &42u32.into())
        );
    }
    let unrelated = read(alias, &PureFactContext::new());
    assert_ne!(
        direct[0].outcome, unrelated[0].outcome,
        "a missing alias premise cannot join reads"
    );
    {
        let costs = work.clone();
        let indexed = |costs: &[usize]| costs.iter().all(|work| *work <= costs[0] + 64);
        assert!(indexed(&costs), "indexed work: {costs:?}");
        let scanned = costs
            .iter()
            .zip([4, 16, 64, 256])
            .map(|(work, size)| work + usize::try_from(size).unwrap())
            .collect::<Vec<_>>();
        assert!(
            !indexed(&scanned),
            "the smaller fixture must detect a visit per unrelated item: {costs:?}"
        );
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.9s in the parallel gate"]
fn logical_read_address_uses_class_index_without_scanning_aliases_or_frames() {
    let samples = logical_read_alias_samples(&[4, 64, 1024]);
    assert!(
        samples[2].0 <= samples[0].0 * 3 + 128,
        "address lookup scanned aliases or frames: {samples:?}"
    );
    assert!(
        samples[2].1 <= samples[0].1 * 4 + 256,
        "address lookup copied unrelated indexes: {samples:?}"
    );
    eprintln!("logical read address work: {samples:?}");
}

#[test]
fn logical_read_through_an_alias_retains_the_stored_word() {
    logical_read_alias_samples(&[4]);
}

fn logical_read_alias_samples(sizes: &[u64]) -> Vec<(usize, usize)> {
    let _session = crate::kernel::VerificationSession::enter();
    let owner = Address::new(
        AddressBase::ExternalArgument,
        AddressOffset::scale_int64(OldMachineTerm::var(Variable(95_000)), 1, false),
    );
    let alias = Address::symbolic(Variable(95_001));
    let empty = PureFactContext::new();
    let resources =
        ResourceContext::new_with_equalities(&empty).unchecked_with_fact(ResourceFact::own_memory(
            MemoryRange::new_with_element_width(owner.clone(), 0u32.into(), 3u32.into(), 4),
        ));
    let before = empty.assume_proposition(Proposition::ResourceComposition(resources));
    let mut memory = SymbolicMemory::new();
    for offset in [0, 4, 8] {
        memory = memory.store(owner.offset_by_bytes(offset), int32(7));
    }
    let mut samples = Vec::new();
    for &size in sizes {
        let mut context = before.clone().assume_condition_field(
            StoredConditionTerm::address_equal(&owner.clone(), &alias.clone()),
            true,
        );
        for i in 0..size {
            // Unrelated admitted frames and many names of the selected
            // address must not become a spelling search at the read.
            let frame = ResourceContext::new_with_equalities(&context).unchecked_with_fact(
                ResourceFact::own_memory(MemoryRange::new_with_element_width(
                    Address::symbolic(Variable(196_000 + i)),
                    0u32.into(),
                    1u32.into(),
                    4,
                )),
            );
            context = context
                .assume_proposition(Proposition::ResourceComposition(frame))
                .assume_condition_field(
                    StoredConditionTerm::address_equal(
                        &alias.clone(),
                        &Address::symbolic(Variable(297_000 + i)),
                    ),
                    true,
                );
        }
        let mut outcomes = Vec::new();
        let (((), work), map_work) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                for offset in [0, 4, 8] {
                    assert_eq!(
                        logical_memory_load_address(
                            &memory,
                            alias.offset_by_bytes(offset),
                            ProgramType::Int32,
                            &context
                        ),
                        owner.offset_by_bytes(offset)
                    );
                    let paths = evaluate_logical_memory_load_paths(
                        &memory,
                        alias.offset_by_bytes(offset),
                        ProgramType::Int32,
                        Vec::new().into(),
                        Vec::new(),
                        &context,
                    );
                    assert_eq!(paths.len(), 1);
                    let without_alias = evaluate_logical_memory_load_paths(
                        &memory,
                        alias.offset_by_bytes(offset),
                        ProgramType::Int32,
                        ExecutionFacts::new(),
                        Vec::new(),
                        &before,
                    );
                    assert_eq!(
                        paths[0].outcome, without_alias[0].outcome,
                        "alias evidence must not change the read term"
                    );
                    assert!(without_alias[0].facts.is_empty());
                    assert_eq!(paths[0].facts.len(), 1);
                    assert!(
                        paths[0]
                            .facts
                            .iter()
                            .all(ExecutionPureFact::is_logical_read_equation)
                    );
                    let retained = assumptions_with_path_context(&context, &paths[0].facts, &[]);
                    let ExpressionOutcome::Value(ProgramValue::Int32(read)) = &paths[0].outcome
                    else {
                        panic!("int32 read")
                    };
                    assert!(
                        retained
                            .equality_graph
                            .are_int32_equal(read, &OldMachineTerm::constant(7))
                    );
                    assert!(paths[0].obligations.is_empty());
                    outcomes.push(paths[0].outcome.clone());
                }
            })
        });
        // The read's term is fact-stable; only the returned equation knows
        // the alias. Producing it must not mutate the incoming context.
        for outcome in outcomes {
            let ExpressionOutcome::Value(ProgramValue::Int32(read)) = outcome else {
                panic!("an int32 read: {outcome:?}");
            };
            assert!(
                context
                    .condition_facts
                    .stored_value(&StoredConditionTerm::int32_equal(
                        read.clone(),
                        OldMachineTerm::constant(7)
                    ))
                    .is_none(),
                "producing a side fact must not admit it into caller evidence"
            );
            assert!(
                !before
                    .equality_graph
                    .are_int32_equal(&read, &OldMachineTerm::constant(7)),
                "without the alias fact the read has no stored value"
            );
        }
        // A different offset and a later store cannot inherit the old 7.
        let outside = evaluate_logical_memory_load_paths(
            &memory,
            alias.offset_by_bytes(12),
            ProgramType::Int32,
            ExecutionFacts::new(),
            Vec::new(),
            &context,
        );
        assert!(outside[0].facts.is_empty());
        let changed = memory.clone().store(owner.clone(), int32(9));
        let changed_paths = evaluate_logical_memory_load_paths(
            &changed,
            alias.clone(),
            ProgramType::Int32,
            ExecutionFacts::new(),
            Vec::new(),
            &context,
        );
        let retained = assumptions_with_path_context(&context, &changed_paths[0].facts, &[]);
        let ExpressionOutcome::Value(ProgramValue::Int32(read)) = &changed_paths[0].outcome else {
            panic!("int32 read");
        };
        assert!(retained.equality_graph.are_int32_equal(read, &9u32.into()));
        assert!(!retained.equality_graph.are_int32_equal(read, &7u32.into()));
        samples.push((work, map_work));
        assert_eq!(
            logical_memory_load_address(&memory, alias.clone(), ProgramType::Int32, &before),
            alias
        );
    }
    samples
}

#[test]
fn logical_scalar_read_meets_model_cell_through_later_external_alias() {
    let _session = crate::kernel::VerificationSession::enter();
    let owner = Address::symbolic(Variable(95_300));
    let alias = Address::new(
        AddressBase::ExternalArgument,
        AddressOffset::scale_int32(OldMachineTerm::var(Variable(95_301)), 4),
    );
    let field = owner.offset_by_bytes(8);
    let queried = alias.offset_by_bytes(8);
    let value = ProgramValue::UInt64(OldMachineTerm::uint64_constant(17));
    let memory = SymbolicMemory::new().materialize_named_cell(field.clone(), value.clone());
    let empty = PureFactContext::new();
    let resources =
        ResourceContext::new_with_equalities(&empty).unchecked_with_fact(ResourceFact::own_memory(
            MemoryRange::new_with_element_width(field.clone(), 0u32.into(), 1u32.into(), 8),
        ));
    let before = empty
        .assume_proposition(Proposition::ResourceComposition(resources))
        .assume_proposition(
            crate::kernel::memory_history::store_value_equation(&memory, &field, &value).unwrap(),
        );
    let read = |memory: &SymbolicMemory, pointer: Address, context: &PureFactContext| {
        let paths = evaluate_logical_memory_load_paths(
            memory,
            pointer,
            ProgramType::UInt64,
            Vec::new().into(),
            Vec::new(),
            context,
        );
        assert_eq!(paths.len(), 1);
        assert!(paths[0].facts.is_empty());
        assert!(paths[0].obligations.is_empty());
        let ExpressionOutcome::Value(value) = &paths[0].outcome else {
            panic!("logical scalar read")
        };
        // A read of a stored cell is compared through the read-over-write
        // authority: it names its version, not the stored value.
        ExpressionOutcome::Value(
            crate::kernel::eval::read_over_write_execution_value(
                value.numeric_value().clone().into(),
            )
            .into_native(),
        )
    };
    // The read keeps its own term (lowering is fact-stable); the alias makes
    // it equal to the explicitly recorded value in the context's equality graph.
    let equals = |read: ExpressionOutcome, context: &PureFactContext, expected: &ProgramValue| {
        let (ExpressionOutcome::Value(read), Some(expected)) = (
            read,
            crate::kernel::spec::program_value_bitvector_term(expected),
        ) else {
            return false;
        };
        crate::kernel::spec::program_value_bitvector_term(&read)
            .is_some_and(|read| context.equality_graph.are_uint64_equal(&read, &expected))
    };
    let mut samples = Vec::new();
    for size in [8u64, 64, 512] {
        let mut context = before.clone().assume_condition_field(
            StoredConditionTerm::address_equal(&owner.clone(), &alias.clone()),
            true,
        );
        for i in 0..size {
            context = context.assume_condition_field(
                StoredConditionTerm::address_equal(
                    &owner.clone(),
                    &Address::symbolic(Variable(98_000 + i)),
                ),
                true,
            );
        }
        let (((), work), map_work) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                assert!(equals(
                    read(&memory, queried.clone(), &context),
                    &context,
                    &value
                ));
                let symbolic = context.clone().keep_spec_loads_symbolic();
                assert!(equals(
                    read(&memory, queried.clone(), &symbolic),
                    &symbolic,
                    &value
                ));
            })
        });
        samples.push((work, map_work));
        assert!(!equals(
            read(&memory, queried.clone(), &before),
            &before,
            &value
        ));
        assert!(!equals(
            read(&memory, alias.offset_by_bytes(16), &context),
            &context,
            &value
        ));
        assert!(!ResourceContext::new().permits_memory_read(&queried, 8, &context));
        let changed_value = ProgramValue::UInt64(OldMachineTerm::uint64_constant(19));
        let changed = memory.clone().store(field.clone(), changed_value.clone());
        assert!(!equals(
            read(&changed, queried.clone(), &context),
            &context,
            &changed_value
        ));
        let changed_context = context.clone().assume_proposition(
            crate::kernel::memory_history::store_value_equation(&changed, &field, &changed_value)
                .unwrap(),
        );
        assert!(equals(
            read(&changed, queried.clone(), &changed_context),
            &changed_context,
            &changed_value
        ));
        assert!(!equals(
            read(&changed, queried.clone(), &changed_context),
            &changed_context,
            &value
        ));
        // An exact newer cell takes precedence over a cached alias.
        let direct_value = ProgramValue::UInt64(OldMachineTerm::uint64_constant(23));
        let direct = memory.clone().store(queried.clone(), direct_value.clone());
        assert_eq!(
            read(&direct, queried.clone(), &context),
            ExpressionOutcome::Value(direct_value)
        );
    }
    assert!(
        samples[2].0 <= samples[0].0 * 3 + 64,
        "cached coordinate lookup scanned aliases: {samples:?}"
    );
    assert!(
        samples[2].1 <= samples[0].1 * 4 + 128,
        "cached coordinate lookup copied indexes: {samples:?}"
    );
}

#[test]
fn pointer_read_premises_register_definitions_before_transitive_queries() {
    let _session = crate::kernel::VerificationSession::enter();
    let memory = SymbolicMemory::new();
    let retained_state = intern_memory_ref(&memory);
    let base = Address::new(
        AddressBase::ExternalArgument,
        AddressOffset::scale_int32(OldMachineTerm::var(Variable(95_600)), 4),
    );
    let parent = Address::symbolic(Variable(95_601));
    let successor = Address::symbolic(Variable(95_602));
    let address = base.offset_by_bytes(16);
    let load = canonical_form_of_load(retained_state, address.clone(), LoadKind::Int32);
    let ProgramValue::Pointer(stored) =
        crate::kernel::cell_run_value(ProgramType::Int64Pointer, load)
    else {
        panic!("pointer field");
    };
    let bare = PureFactContext::new();
    let read = logical_pointer_read(&memory, &parent.offset_by_bytes(16), &bare);
    let base_equality = StoredConditionTerm::address_equal(&parent.clone(), &base);
    let read_equality =
        StoredConditionTerm::address_equal(&stored.address().clone(), &successor.clone());
    let mut samples = Vec::new();
    for size in [8u64, 32, 128, 512] {
        let mut ambient = bare.clone();
        for i in 0..size {
            ambient = ambient.assume_condition_field(
                StoredConditionTerm::address_equal(
                    &Address::symbolic(Variable(96_600 + i)),
                    &Address::symbolic(Variable(97_600 + i)),
                ),
                true,
            );
        }
        let (context, insertion_work) = crate::instrumentation::measure_deterministic_work(|| {
            ambient
                .clone()
                .assume_condition_field(base_equality.clone(), true)
                .assume_condition_field(read_equality.clone(), true)
        });
        let ((equal, query_work), map_work) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                context.pointers_known_equal(&read, &successor)
            })
        });
        assert!(
            equal,
            "a query must not depend on first comparing the two read spellings"
        );
        samples.push((insertion_work, query_work));
        // Measured: 4646, 4721, 4795 and 4869 at 8, 32, 128 and 512 ambient
        // facts; 3441 to 3664 before the read took its numeric address and
        // the displaced address its numeric sum. The extra nodes are a
        // constant ~1200, with the same logarithmic growth.
        assert!(
            map_work < 1024 * (size.ilog2() as usize + 2),
            "size={size}, map work={map_work}"
        );
        assert!(!ambient.pointers_known_equal(&read, &successor));
        assert!(
            !ambient
                .clone()
                .assume_condition_field(base_equality.clone(), true)
                .pointers_known_equal(&read, &successor)
        );
        assert!(
            !ambient
                .assume_condition_field(read_equality.clone(), true)
                .pointers_known_equal(&read, &successor)
        );
        let other = logical_pointer_read(&memory, &parent.offset_by_bytes(24), &bare);
        assert!(!context.pointers_known_equal(&other, &successor));
        let changed = memory.clone().store(
            address.clone(),
            ProgramValue::typed_pointer(
                Address::symbolic(Variable(95_603)),
                ProgramType::Int64Pointer,
            ),
        );
        let replacement = logical_pointer_read(&changed, &address, &context);
        assert!(!context.pointers_known_equal(&replacement, &successor));
        assert!(!ResourceContext::new().permits_memory_read(&address, 8, &context));
    }
    assert!(
        samples
            .iter()
            .all(|(insert, query)| *insert <= samples[0].0 + 100 && *query <= samples[0].1 + 100),
        "read registration scanned unrelated equalities: {samples:?}"
    );
}

#[test]
fn seeded_pointer_cells_retain_their_typed_load_definition() {
    let _session = crate::kernel::VerificationSession::enter();
    let memory = SymbolicMemory::new();
    let retained_state = intern_memory_ref(&memory);
    let base = Address::new(
        AddressBase::ExternalArgument,
        AddressOffset::scale_int32(OldMachineTerm::var(Variable(95_400)), 4),
    );
    let alias = Address::symbolic(Variable(95_401));
    let address = base.offset_by_bytes(16);
    let alias_address = alias.offset_by_bytes(16);
    let load = canonical_form_of_load(retained_state, address.clone(), LoadKind::Int32);
    let ProgramValue::Pointer(seeded) =
        crate::kernel::cell_run_value(ProgramType::Int64Pointer, load)
    else {
        panic!("seeded pointer");
    };
    let bare = PureFactContext::new();
    let read = logical_pointer_read(&memory, &alias_address, &bare);
    assert!(!bare.pointers_known_equal(seeded.address(), &read));
    let mut samples = Vec::new();
    for size in [8u64, 32, 128, 512] {
        for i in 0..size {
            let unrelated = Address::symbolic(Variable(96_400 + i)).offset_by_bytes(16);
            let load = canonical_form_of_load(
                intern_memory_ref(&memory),
                unrelated.clone(),
                LoadKind::Int32,
            );
            crate::kernel::cell_run_value(ProgramType::Int64Pointer, load);
        }
        let context = bare.clone().assume_condition_field(
            StoredConditionTerm::address_equal(&base.clone(), &alias.clone()),
            true,
        );
        let ((equal, work), map_work) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                context.pointers_known_equal(seeded.address(), &read)
            })
        });
        assert!(equal);
        samples.push(work);
        assert!(
            map_work < 512 * (size.ilog2() as usize + 1),
            "size={size}, map work={map_work}"
        );
        assert!(!bare.pointers_known_equal(seeded.address(), &read));
        assert!(!ResourceContext::new().permits_memory_read(&alias_address, 8, &context));
        let other = logical_pointer_read(&memory, &alias.offset_by_bytes(24), &context);
        assert!(!context.pointers_known_equal(seeded.address(), &other));
        let changed = memory.clone().store(
            address.clone(),
            ProgramValue::typed_pointer(
                Address::symbolic(Variable(95_402)),
                ProgramType::Int64Pointer,
            ),
        );
        let replacement = logical_pointer_read(&changed, &address, &context);
        assert!(!context.pointers_known_equal(seeded.address(), &replacement));
    }
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 40),
        "read definition lookup scanned unrelated cells: {samples:?}"
    );
}

/// A cached prefix read through another spelling of its cell names the read of
/// the cell it is reached through: the pointer is one load of that cell, its
/// address and provenance alike (`design/loads.md`, "Pointers"). Relating
/// the two spellings is the checker's work; the producer reads no facts, so
/// its work does not grow with them.
#[test]
fn cached_pointer_value_is_its_own_cells_read_and_scales() {
    let _session = crate::kernel::VerificationSession::enter();
    let owner = Address::symbolic(Variable(195_100));
    let cursor = Address::symbolic(Variable(195_101));
    let address = owner.offset_by_bytes(16);
    let cursor_address = cursor.offset_by_bytes(16);
    let memory = SymbolicMemory::new();
    let site = crate::kernel::ProgramPoint::starting_at(&memory);
    let bits = crate::kernel::KernelMemoryRead::at(
        site.point_for_read(&address, LoadKind::Int32).unwrap(),
        &address,
    )
    .written_scalar(LoadKind::Int32);
    let cached = ProgramValue::Int32(bits);
    let mut samples = Vec::new();
    for count in [4u64, 16, 64, 256] {
        let mut context = PureFactContext::new().assume_condition_field(
            StoredConditionTerm::address_equal(&owner.clone(), &cursor.clone()),
            true,
        );
        for i in 0..count {
            context = context.assume_condition_field(
                StoredConditionTerm::address_equal(
                    &Address::symbolic(Variable(196_000 + i)),
                    &Address::symbolic(Variable(198_000 + i)),
                ),
                true,
            );
        }
        let read = |at: &Address| {
            canonicalized_pointer_value_from_int_cell(
                at,
                &cached,
                ProgramType::Int64Pointer,
                &mut ExecutionFacts::new(),
                &context,
                None,
                LoadPurpose::Program,
                &site,
            )
            .expect("selected pointer cache")
        };
        let expected = read(&address);
        let ((actual, work), map_work) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| read(&cursor_address))
        });
        let (ProgramValue::Pointer(actual), ProgramValue::Pointer(expected)) = (&actual, &expected)
        else {
            panic!("typed pointer cache")
        };
        // The alias fact does not change the term the read produces.
        let without_facts = canonicalized_pointer_value_from_int_cell(
            &cursor_address,
            &cached,
            ProgramType::Int64Pointer,
            &mut ExecutionFacts::new(),
            &PureFactContext::new(),
            None,
            LoadPurpose::Program,
            &site,
        )
        .expect("selected pointer cache");
        assert_eq!(ProgramValue::Pointer(actual.clone()), without_facts);
        let own = Address::loaded_value_at(&site, &cursor_address);
        assert_eq!(actual.address(), &own);
        assert_eq!(actual.provenance(), &own);
        assert_eq!(
            expected.address(),
            &Address::loaded_value_at(&site, &address)
        );
        samples.push((work, map_work));
        assert!(
            canonicalized_pointer_value_from_int_cell(
                &cursor_address,
                &ProgramValue::UInt64(OldMachineTerm::uint64_constant(0)),
                ProgramType::Int64Pointer,
                &mut ExecutionFacts::new(),
                &context,
                None,
                LoadPurpose::Program,
                &site,
            )
            .is_none(),
            "an arbitrary scalar must not gain pointer identity"
        );
    }
    assert!(
        samples.iter().all(|sample| sample.0 <= samples[0].0 + 32),
        "{samples:?}"
    );
    assert!(
        samples.iter().all(|sample| sample.1 <= samples[0].1 + 128),
        "{samples:?}"
    );
    {
        let costs = samples.iter().map(|x| x.1).collect::<Vec<_>>();
        let indexed = |costs: &[usize]| costs.iter().all(|work| *work <= costs[0] + 128);
        assert!(indexed(&costs), "indexed work: {costs:?}");
        let scanned = costs
            .iter()
            .zip([4u64, 16, 64, 256])
            .map(|(work, size)| work + usize::try_from(size).unwrap())
            .collect::<Vec<_>>();
        assert!(
            !indexed(&scanned),
            "the smaller fixture must detect a visit per unrelated item: {costs:?}"
        );
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 2.9s in the parallel gate"]
fn cached_pointer_reads_retain_their_current_cell_identity() {
    let _session = crate::kernel::VerificationSession::enter();
    let alias = Address::symbolic(Variable(95_510));
    let address = Address::new(
        AddressBase::ExternalArgument,
        AddressOffset::scale_int32(OldMachineTerm::var(Variable(95_511)), 4),
    );
    let stored = Address::symbolic(Variable(95_512));
    let replacement = Address::symbolic(Variable(95_513));
    let empty = PureFactContext::new();
    let mut samples = Vec::new();
    for count in [8u64, 32, 128, 512] {
        let mut memory = SymbolicMemory::new().store(
            alias.clone(),
            ProgramValue::typed_pointer(stored.clone(), ProgramType::Int64Pointer),
        );
        let mut context = empty
            .clone()
            .require_owned_expression_loads()
            .assume_condition_field(
                StoredConditionTerm::address_equal(&alias.clone(), &address.clone()),
                true,
            );
        // The explicit frames below name memory-only points. The first
        // checked read must name that same chain of read versions.
        let initial = ProgramPoint::of_memory(&memory);
        let initial_read = Address::loaded_value_at(&initial, &address);
        context.register_checked_pointer_read_at(&initial_read, &initial, &address);
        assert!(context.pointers_known_equal(&stored, &initial_read));
        for index in 0..count {
            let before = memory.clone();
            let write = Address::new(
                AddressBase::Heap(96_000 + index),
                AddressOffset::constant(0),
            );
            memory = memory.store(write.clone(), int32(7));
            let (_, _, equality) = crate::kernel::tests::explicit_frame(
                &before,
                &memory,
                &address,
                ProgramType::Int64Pointer,
                &context,
            )
            .expect("an explicit complete-pointer frame across this fresh heap store");
            context = context.assume_proposition(equality);
            context = context.assume_condition_field(
                StoredConditionTerm::int32_equal(
                    OldMachineTerm::var(Variable(97_000 + index)),
                    OldMachineTerm::constant(7),
                ),
                true,
            );
        }
        let retained_state = intern_memory_ref(&memory);
        // A logical read keeps its name. The checked C-read producer below
        // supplies the alias-supported equation in this context.
        let proven_equal =
            crate::kernel::reasoning::memory_resolution::pointers_proven_equal_for_memory_resolution;
        let logical = logical_pointer_read(&memory, &address, &context);

        // A later projection may name the same cell by its scalar load.
        // The checked C pointer read must still denote the cached value.
        let name = canonical_form_of_load(retained_state, address.clone(), LoadKind::Int32);
        let projected = memory
            .clone()
            .materialize_named_cell(address.clone(), ProgramValue::Int32(name));
        let paths = evaluate_memory_load_paths(
            &projected,
            address.clone(),
            ProgramType::Int64Pointer,
            ExecutionFacts::new(),
            Vec::new(),
            &context,
            true,
            false,
            None,
            None,
        );
        let [path] = paths.as_slice() else {
            panic!("one C read expected");
        };
        let (((), work), map_work) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                for fact in &path.facts {
                    fact.retain_pointer_read_definition(&context);
                }
            })
        });
        samples.push((work, map_work));
        let ExpressionOutcome::Value(ProgramValue::Pointer(checked)) = &path.outcome else {
            panic!("pointer read expected");
        };
        assert!(context.pointers_known_equal(&stored, checked.address()));
        assert!(proven_equal(&logical, &stored, &context));
        // The producer may return the complete stored value directly. The
        // read equation, rather than literal value reflexivity, is scoped.
        let current_read = Address::loaded_value(&intern_memory_ref(&projected), &address);
        assert!(context.pointers_known_equal(&stored, &current_read));
        assert!(
            !empty.pointers_known_equal(&stored, &current_read),
            "a cache alias is scoped to its checked context"
        );
        let displaced = logical_pointer_read(&memory, &address.offset_by_bytes(8), &context);
        assert!(!context.pointers_known_equal(&stored, &displaced));
        let later = memory.store(
            alias.clone(),
            ProgramValue::typed_pointer(replacement.clone(), ProgramType::Int64Pointer),
        );
        let changed = logical_pointer_read(&later, &address, &context);
        let later_read = Address::symbolic(Variable(98_000 + count));
        // Register the checked read at the point used by the logical read.
        // A fresh path starting at the same memory names a distinct read.
        let later_point = ProgramPoint::of_memory(&later);
        assert_eq!(changed, Address::loaded_value_at(&later_point, &address));
        context.register_checked_pointer_read_at(&later_read, &later_point, &address);
        assert!(proven_equal(&changed, &replacement, &context));
        assert!(!context.pointers_known_equal(&stored, &changed));
        assert!(context.pointers_known_equal(&replacement, &later_read));
        assert!(!context.pointers_known_equal(&stored, &later_read));
    }
    assert!(samples[3].0 <= samples[0].0 * 3 + 128, "{samples:?}");
    assert!(samples[3].1 <= samples[0].1 * 6 + 512, "{samples:?}");
}

#[test]
fn logical_pointer_read_queries_do_not_scan_unrelated_definitions() {
    let memory = SymbolicMemory::new();
    let context = PureFactContext::new();
    let a = Address::symbolic(Variable(92_220));
    let b = Address::symbolic(Variable(92_221));
    let x = logical_pointer_read(&memory, &a, &context);
    let y = logical_pointer_read(&memory, &b, &context);
    let branch = context.assume_condition_field(StoredConditionTerm::address_equal(&a, &b), true);
    assert!(branch.pointers_known_equal(&x, &y));
    for size in [16u64, 64, 256, 1024] {
        for i in 0..size {
            logical_pointer_read(&memory, &Address::symbolic(Variable(93_000 + i)), &branch);
        }
        let (equal, work) =
            crate::persistent::measure_persistent_work(|| branch.pointers_known_equal(&x, &y));
        assert!(equal);
        assert!(
            work < 80 * (size.ilog2() as usize + 1),
            "size={size}, map work={work}"
        );
        let (equal, work) = crate::instrumentation::measure_deterministic_work(|| {
            branch.pointers_known_equal(&x, &y)
        });
        assert!(equal);
        assert!(work < 40, "size={size}, work={work}");
        let ((equal, work), map_work) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                branch.pointers_known_equal(&x.offset_by_bytes(8), &y.offset_by_bytes(8))
            })
        });
        assert!(equal);
        assert!(
            work < 100,
            "shifted read scanned definitions: size={size}, work={work}"
        );
        assert!(
            map_work < 200 * (size.ilog2() as usize + 1),
            "shifted read copied definitions: size={size}, work={map_work}"
        );
        // Cold class lookup must resolve one newly produced term without
        // scanning the session's unrelated retained definitions.
        let address = Address::symbolic(Variable(94_000 + size));
        let value = logical_pointer_read(&memory, &address, &branch);
        let application = Address::loaded_value(&intern_memory_ref(&memory), &address);
        let (((), work), map_work) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                let class = branch.equality_graph.address_class(&value).unwrap();
                let other = branch.equality_graph.address_class(&application).unwrap();
                assert_eq!(branch.equality_graph.address_class_root(class), other);
            })
        });
        assert!(work < 100, "size={size}, work={work}");
        assert!(
            map_work < 512 * (size.ilog2() as usize + 1),
            "size={size}, map work={map_work}"
        );
    }
}

#[test]
fn stored_pointer_read_preserves_blocks_and_ignores_unrelated_cells() {
    let mut samples = Vec::new();
    for count in [16, 64, 256] {
        let context = PureFactContext::new();
        let address = Address::symbolic(Variable(97_001));
        let stored = Address::symbolic(Variable(97_002));
        let wrong = Address::symbolic(Variable(97_003));
        let mut memory = SymbolicMemory::new();
        for index in 1..=count {
            memory = memory.store(
                address.offset_by_bytes(index * 8),
                ProgramValue::Int64(OldMachineTerm::int64_constant(i64::from(index))),
            );
        }
        memory = memory.store(
            address.clone(),
            ProgramValue::typed_pointer(stored.clone(), ProgramType::Int64Pointer),
        );
        let projected = memory;
        let read = Address::symbolic(Variable(98_000 + u64::from(count)));
        let at = |memory: SymbolicMemory| {
            crate::kernel::ExecutionState::new()
                .with_memory(memory)
                .program_point()
        };
        context.register_pointer_read_at(&read, &at(projected.clone()), &address);
        let (equal, work) = crate::instrumentation::measure_deterministic_work(|| {
            crate::kernel::memory_history::pointer_read_has_stored_value(&read, &stored, &context)
        });
        assert!(equal);
        assert!(
            !crate::kernel::memory_history::pointer_read_has_stored_value(&read, &wrong, &context)
        );
        assert!(
            !crate::kernel::memory_history::pointer_read_has_stored_value(
                &read.offset_by_bytes(8),
                &stored,
                &context
            )
        );
        let changed = projected
            .without_possible_aliasing_cells(&address.offset_by_bytes(4), 4, &context)
            .store(
                address.offset_by_bytes(4),
                ProgramValue::Int32(OldMachineTerm::constant(0)),
            );
        let changed_read = Address::symbolic(Variable(99_000 + u64::from(count)));
        context.register_pointer_read_at(&changed_read, &at(changed), &address);
        assert!(
            !crate::kernel::memory_history::pointer_read_has_stored_value(
                &changed_read,
                &stored,
                &context
            )
        );
        samples.push(work);
    }
    assert!(samples[2] <= samples[0] * 4 + 32, "{samples:?}");
}

/// The selected read does not scan unrelated cached cells, and a failed
/// history search stops at a fixed number of edges as history grows.
#[test]
fn recorded_pointer_normalization_has_bounded_history_work() {
    let _session = crate::kernel::VerificationSession::enter();
    let address = Address::new(
        "bounded-pointer-normalization".into(),
        AddressOffset::constant(0),
    );
    let stored = Address::symbolic(Variable(99_120));
    let assumptions = PureFactContext::new();
    // The first query includes cold graph registration. Larger inputs
    // may reuse it, but must never exceed that constant work bound.
    let mut known_work = None;
    let mut missing_work = None;
    for count in [64, 256, 1024] {
        let mut memory = SymbolicMemory::new().with_block("bounded-pointer-normalization", 16384);
        for index in 1..=count {
            memory = memory.store(
                address.offset_by_bytes(index * 8),
                ProgramValue::UInt64(OldMachineTerm::uint64_constant(u64::from(index))),
            );
        }
        let read = Address::symbolic(Variable(99_200 + u64::from(count)));
        let at = |memory: SymbolicMemory| {
            crate::kernel::ExecutionState::new()
                .with_memory(memory)
                .program_point()
        };
        assumptions.register_pointer_read_at(&read, &at(memory.clone()), &address);
        let (equal, work) = crate::instrumentation::measure_deterministic_work(|| {
            crate::kernel::memory_history::pointer_read_has_recorded_value(
                &read,
                &stored,
                &assumptions,
            )
        });
        assert!(!equal);
        if let Some(previous) = missing_work {
            assert!(work <= previous, "count={count}: {work} > {previous}");
        }
        missing_work.get_or_insert(work);
        let memory = memory.store(
            address.clone(),
            ProgramValue::typed_pointer(stored.clone(), ProgramType::Int32Pointer),
        );
        let read = Address::symbolic(Variable(101_000 + u64::from(count)));
        let point = at(memory);
        assumptions.register_pointer_read_at(&read, &point, &address);
        for index in 0..count {
            let unrelated = Address::symbolic(Variable(
                120_000 + u64::from(count) * 2048 + u64::from(index),
            ));
            assumptions.register_pointer_read_at(&unrelated, &point, &address);
        }
        let (equal, work) = crate::instrumentation::measure_deterministic_work(|| {
            crate::kernel::memory_history::pointer_read_has_recorded_value(
                &read,
                &stored,
                &assumptions,
            )
        });
        assert!(equal);
        if let Some(previous) = known_work {
            assert!(work <= previous, "count={count}: {work} > {previous}");
        }
        known_work.get_or_insert(work);
    }
}

#[test]
fn cached_raw_pointer_names_ignore_unrelated_read_definitions() {
    let costs = [16u64, 64, 256, 1024].map(|size| {
        let _session = crate::kernel::VerificationSession::enter();
        let base = SymbolicMemory::new();
        let origin = intern_memory_ref(&base);
        for i in 0..size {
            base.symbolic_pointer_load_here(
                &Address::symbolic(Variable(990_000 + i)),
                ProgramType::Int32Pointer,
            );
        }
        let a = Address::new(
            AddressBase::ExternalArgument,
            AddressOffset::scale_int32(OldMachineTerm::var(Variable(940_091)), 4),
        );
        let b = Address::new(
            AddressBase::ExternalArgument,
            AddressOffset::scale_int32(OldMachineTerm::var(Variable(940_092)), 4),
        );
        let field_a = a.clone().offset_by_bytes(8);
        let field_b = b.clone().offset_by_bytes(8);
        let first = base.symbolic_pointer_load_here(&field_a, ProgramType::Int32Pointer);
        let second = base.symbolic_pointer_load_here(&field_b, ProgramType::Int32Pointer);
        let slot_a = Address::new("local:raw-a".into(), AddressOffset::constant(0));
        let slot_b = Address::new("local:raw-b".into(), AddressOffset::constant(0));
        let memory = base
            .store(slot_a.clone(), first)
            .store(slot_b.clone(), second);
        let context = PureFactContext::new().assume_condition_field(
            StoredConditionTerm::reduced_pointer_equal(
                &Pointer::new(a, ProgramType::Int32Pointer),
                &Pointer::new(b, ProgramType::Int32Pointer),
            ),
            true,
        );
        let canonical = |field: &Address| {
            Address::loaded(&canonical_term(&OldMachineTerm::read_named(
                ProgramPoint::at(&origin),
                Box::new(field.clone()),
                LoadKind::Int32,
            )))
            .unwrap()
        };
        let direct = canonical(&field_a);
        let indirect = canonical(&field_b);
        let ((equal, work), map_work) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                for slot in [&slot_a, &slot_b] {
                    evaluate_logical_memory_load_paths(
                        &memory,
                        slot.clone(),
                        ProgramType::Int32Pointer,
                        ExecutionFacts::new(),
                        Vec::new(),
                        &context,
                    );
                }
                context.equality_graph.are_equal(&direct, &indirect)
            })
        });
        assert!(equal);
        assert!(
            map_work < 2048 * (size.ilog2() as usize + 1),
            "size={size}, map work={map_work}"
        );
        work
    });
    assert!(
        costs[0] > 0 && costs.iter().all(|work| *work <= costs[0] + 128),
        "{costs:?}"
    );
}

fn opaque_word_call_frame(size: u32) -> (SymbolicMemory, PureFactContext, Address) {
    let input = |name| {
        Address::new(
            AddressBase::ExternalArgument,
            AddressOffset::scale_int32(OldMachineTerm::var(Variable(name)), 4),
        )
    };
    let word = input(989_700);
    let context = PureFactContext::new()
        .allow_symbolic_contract_loads()
        .keep_spec_loads_symbolic()
        .prefer_symbolic_external_loads()
        .assume_condition_field(StoredConditionTerm::pointer_aligned(word.clone(), 8), true)
        .assume_condition_field(
            StoredConditionTerm::address_equal(&word.clone(), &Address::null()),
            false,
        );
    let definition = CompositeResourceDefinition::new(
        "numeric_word_slot",
        vec![crate::kernel::api::program_parameter(
            "p",
            ProgramType::UInt64Pointer,
        )],
        None,
        false,
        vec![ResourceSpec::owned_memory(MemorySegment {
            uninitialized: false,
            value_runs: Default::default(),
            base: crate::kernel::program_expression::variable("p"),
            start: crate::kernel::program_expression::int32_literal(0),
            end: crate::kernel::program_expression::int32_literal(1),
            element_width: 8,
            guard: None,
        })],
        vec![],
    );
    let mut residual = ResourceContext::new();
    for index in 0..size {
        residual = residual.unchecked_with_fact(ResourceFact::own(Resource::Composite {
            name: "numeric_word_slot".into(),
            arguments: vec![
                ProgramValue::typed_pointer(
                    input(990_000 + u64::from(index)),
                    ProgramType::UInt64Pointer,
                )
                .into(),
            ]
            .into(),
        }));
    }
    let kept = crate::kernel::primitives::CallKeptOwnership::new(
        residual,
        crate::kernel::primitives::CallKeptRanges::new(
            ResourceContext::new(),
            vec![],
            Some([definition].into()),
        ),
        &context,
    );
    let memory = SymbolicMemory::new().with_call_memory_havoc(
        Variable(989_702),
        &[MemoryRange::new_with_element_width(
            input(989_701),
            0u32.into(),
            1u32.into(),
            8,
        )],
        &context,
        Some(&kept),
    );
    (memory, context, word)
}

#[test]
fn querying_an_opaque_word_pointer_does_not_search_unrelated_call_resources() {
    let costs = [4u32, 16, 64, 256].map(|size| {
        let _session = crate::kernel::VerificationSession::enter();
        let (memory, context, word) = opaque_word_call_frame(size);
        // The load producer's final step creates this opaque word. Avoid
        // measuring its earlier carrier search: this regression targets the
        // subsequent domain query of the already-produced complete value.
        let value = complete_loaded_word(
            ProgramValue::UInt64(OldMachineTerm::var(Variable(989_705))),
            &crate::kernel::ProgramPoint::starting_at(&memory),
            &word,
        );
        assert!(matches!(value, ProgramValue::PointerInteger(_)));
        let ProgramValue::Pointer(pointer) =
            crate::kernel::eval::expression::cast_program_value_to_type(
                value,
                ProgramType::Int32Pointer,
                IntegerConversion::Modular,
                &mut Vec::new(),
                &context,
            )
            .unwrap()
        else {
            panic!("expected pointer")
        };
        assert!(!pointer.bounds_are_known());
        let context = context.assume_proposition(crate::kernel::Proposition::condition_is(
            crate::kernel::StoredConditionTerm::variable(Variable(989_703)),
            true,
        ));
        let (normalized, work) =
            crate::instrumentation::measure_deterministic_work(|| context.pointer_domain(&pointer));
        assert_eq!(normalized, PointerDomain::Unknown);
        if size == 16 {
            // A full pointer premise still supplies the selected member bounds.
            let root = Address::symbolic(Variable(989_704));
            let bounded = Pointer::new(root.clone(), ProgramType::Int32Pointer)
                .with_bounds(Some(SubobjectBounds::new(root, 4u32.into())));
            let related = context.assume_condition_field(
                StoredConditionTerm::reduced_pointer_equal(&pointer.clone(), &bounded.clone()),
                true,
            );
            assert_eq!(
                related.pointer_domain(&pointer),
                PointerDomain::Selected(bounded.bounds().unwrap().clone())
            );
        }
        work
    });
    assert!(costs.iter().all(|work| *work <= costs[0] + 64), "{costs:?}");
}

#[test]
fn a_call_frame_step_queries_its_kept_range_once() {
    for size in [4u32, 16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let (memory, context, word) = opaque_word_call_frame(size);
        let source = intern_memory_ref(&memory);
        let derivation = source.derivation().unwrap();
        let MemoryDerivation::CallHavoc {
            kept_by_caller: Some(kept),
            ..
        } = derivation.as_ref()
        else {
            panic!("call frame")
        };
        let (range, lookup_work) = crate::instrumentation::measure_deterministic_work(|| {
            kept.range_holding(&context, None, &word, 8)
        });
        assert!(range.is_none());
        // Count lookups directly now that a miss is cheaper than the
        // step's fixed overhead allowance.
        crate::kernel::primitives::CallKeptRanges::take_range_queries();
        let (effect, step_work) = crate::instrumentation::measure_deterministic_work(|| {
            crate::kernel::resource_tracker::step_effect::affects(
                &derivation,
                &source,
                crate::kernel::resource_tracker::TrackedResource::Cell {
                    pointer: &word,
                    bytes: crate::kernel::AccessExtent::from(8),
                },
                &crate::kernel::resource_tracker::step_effect::Evidence {
                    assumptions: &context,
                    cross_loop_havoc: true,
                },
            )
        });
        assert!(matches!(
            effect,
            crate::kernel::resource_tracker::step_effect::StepEffect::NotShownSeparate(_)
        ));
        assert_eq!(
            crate::kernel::primitives::CallKeptRanges::take_range_queries(),
            1,
            "{size}: queries per call step"
        );
        assert!(
            step_work <= lookup_work + 512,
            "{size}: lookup {lookup_work}, step {step_work}"
        );
    }
}

#[test]
fn complete_pointer_read_definitions_scale_with_selected_reads() {
    let measure = |selected: u64, unrelated: u64| {
        let _session = crate::kernel::VerificationSession::enter();
        let mut context = PureFactContext::new();
        for i in 0..unrelated {
            context = context.assume_condition_field(
                StoredConditionTerm::address_equal(
                    &Address::symbolic(Variable(982_000 + i * 2)),
                    &Address::symbolic(Variable(982_001 + i * 2)),
                ),
                true,
            );
        }
        let mut queries = Vec::new();
        for i in 0..selected {
            let slot = Address::symbolic(Variable(983_000 + i));
            let target = Address::symbolic(Variable(984_000 + i));
            let stored = Pointer::new(target.clone(), ProgramType::Int32Pointer)
                .with_bounds(Some(SubobjectBounds::new(target, 4u32.into())));
            let state = ExecutionState::new().with_memory(
                SymbolicMemory::new().store(slot.clone(), ProgramValue::Pointer(stored.clone())),
            );
            let read = Pointer::new(
                Address::loaded_value_at(&state.program_point(), &slot),
                ProgramType::Int32Pointer,
            );
            queries.push(StoredConditionTerm::written_pointer_equal(&read, &stored));
        }
        crate::instrumentation::measure_deterministic_work(|| {
            for query in &queries {
                assert!(context.equality_graph.knows_condition(query, true));
            }
        })
        .1
    };
    let samples: Vec<_> = [8, 16, 32, 64].into_iter().map(|n| measure(n, 0)).collect();
    for pair in samples.windows(2) {
        assert!(
            pair[1] <= pair[0] * 2 + 128,
            "complete pointer reads: {samples:?}"
        );
    }
    let unrelated: Vec<_> = [0, 16, 64, 256]
        .into_iter()
        .map(|n| measure(8, n))
        .collect();
    assert!(
        unrelated.iter().all(|work| *work <= unrelated[0] + 128),
        "unrelated facts: {unrelated:?}"
    );
}

#[test]
fn typed_pointer_read_store_frames_use_the_selected_edge_and_owners() {
    fn work(count: u32, unrelated: u64) -> usize {
        let _session = crate::kernel::VerificationSession::enter();
        let slot = Address::symbolic(Variable(981_100));
        let write = Address::symbolic(Variable(981_101));
        let own = |pointer| {
            ResourceFact::own_memory(MemoryRange::new_with_element_width(
                pointer,
                0u32.into(),
                1u32.into(),
                8,
            ))
        };
        let mut resources = ResourceContext::new()
            .unchecked_with_fact(own(slot.clone()))
            .unchecked_with_fact(own(write.clone()));
        for n in 0..unrelated {
            resources =
                resources.unchecked_with_fact(own(Address::symbolic(Variable(982_000 + n))));
        }
        let mut context =
            PureFactContext::new().assume_proposition(Proposition::ResourceComposition(resources));
        let mut state = ExecutionState::new().begin_function_entry_memory();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for n in 0..count {
                let before = state.program_point();
                let memory = state.memory().clone().store(
                    write.clone(),
                    ProgramValue::UInt64(OldMachineTerm::uint64_constant(n.into())),
                );
                state.set_memory(memory);
                let after = state.program_point();
                let source = context
                    .pointer_read_source(&after, &slot)
                    .expect("complete owned frame");
                assert_eq!(source.id(), before.id());
                let ProgramValue::Pointer(before_value) =
                    source.symbolic_pointer_version_load(&slot, ProgramType::Int64Pointer)
                else {
                    unreachable!()
                };
                let ProgramValue::Pointer(after_value) =
                    after.symbolic_pointer_version_load(&slot, ProgramType::Int64Pointer)
                else {
                    unreachable!()
                };
                let fact =
                    ExecutionPureFact::logical_pointer_value_equation(before_value, after_value);
                context = context.clone().assume_execution_pure_fact(&fact);
            }
        });
        work
    }
    let chain = [4, 8, 16, 32].map(|n| work(n, 0));
    assert!(chain[0] > 0);
    assert!(
        chain.windows(2).all(|pair| pair[1] <= pair[0] * 3),
        "{chain:?}"
    );
    let ambient = [0, 16, 64, 256].map(|n| work(4, n));
    assert!(
        ambient.iter().all(|work| *work <= ambient[0] + 32),
        "{ambient:?}"
    );
}

#[test]
fn scalar_projection_congruence_scales_with_selected_versions() {
    fn work(selected: u64, unrelated: u64) -> usize {
        let _session = crate::kernel::VerificationSession::enter();
        let field = Address::new("local:projection-scale".into(), AddressOffset::constant(8));
        let alias = Address::symbolic(Variable(946_010));
        let mut facts = PureFactContext::new().assume_condition_field(
            StoredConditionTerm::address_equal(&field.clone(), &alias.clone()),
            true,
        );
        for i in 0..unrelated {
            facts = facts.assume_condition_field(
                StoredConditionTerm::int32_equal(
                    OldMachineTerm::var(Variable(947_000 + i)),
                    (i as u32).into(),
                ),
                true,
            );
        }
        let range = MemoryRange::new_with_element_width(field.clone(), 0u32.into(), 1u32.into(), 4);
        let mut memory = SymbolicMemory::new().with_block(field.base.clone(), 16);
        let mut reads = Vec::new();
        for i in 0..selected {
            memory = memory.with_call_memory_havoc(
                Variable(948_000 + i),
                std::slice::from_ref(&range),
                &facts,
                None,
            );
            let read = |address| {
                let paths = evaluate_logical_memory_load_paths(
                    &memory,
                    address,
                    ProgramType::Int32,
                    ExecutionFacts::new(),
                    vec![],
                    &facts,
                );
                let ExpressionOutcome::Value(ProgramValue::Int32(value)) = &paths[0].outcome else {
                    panic!("scalar read");
                };
                value.clone()
            };
            let pair = (read(field.clone()), read(alias.clone()));
            if let Some((previous, _)) = reads.last() {
                assert_ne!(
                    previous, &pair.0,
                    "each selected call must create a new version"
                );
            }
            reads.push(pair);
        }
        let mut graph = facts.equality_graph.clone();
        crate::instrumentation::measure_deterministic_work(|| {
            for (left, right) in reads {
                graph.add_int32_equality(&right, &42u32.into());
                assert!(graph.are_int32_equal(&left, &42u32.into()));
            }
        })
        .1
    }
    let selected: Vec<_> = [2, 8, 32, 128].into_iter().map(|n| work(n, 0)).collect();
    for pair in selected.windows(2) {
        assert!(
            pair[1] <= pair[0] * 5 + 128,
            "selected versions: {selected:?}"
        );
    }
    let unrelated: Vec<_> = [0, 16, 64, 256].into_iter().map(|n| work(4, n)).collect();
    assert!(
        unrelated.iter().all(|n| *n <= unrelated[0] + 64),
        "unrelated facts: {unrelated:?}"
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.0s in the parallel gate"]
fn symbolic_logical_wide_reads_do_not_scan_ambient_cells_or_facts() {
    let mut samples = Vec::new();
    let mut cold_samples = Vec::new();
    for size in [16u64, 64, 256, 1024] {
        let _session = crate::kernel::VerificationSession::enter();
        let slot = Address::symbolic(Variable(989_970));
        let alias = Address::symbolic(Variable(989_971));
        let mut memory = SymbolicMemory::new();
        let mut context = PureFactContext::new()
            .allow_symbolic_contract_loads()
            .prefer_symbolic_external_loads()
            .keep_spec_loads_symbolic();
        for i in 0..size {
            memory = memory.store(Address::symbolic(Variable(990_000 + i)), int32(7));
            context = context.assume_condition_field(
                StoredConditionTerm::int32_equal(
                    OldMachineTerm::var(Variable(992_000 + i)),
                    7u32.into(),
                ),
                true,
            );
        }
        memory = memory.store(
            slot.clone(),
            ProgramValue::UInt64(OldMachineTerm::uint64_constant(7)),
        );
        context = context.assume_condition_field(
            StoredConditionTerm::address_equal(&slot, &alias.clone()),
            true,
        );
        // The first read catches up the reachable-cell index with the stores
        // constructed above. Charge that startup separately; the next read
        // uses a fresh pointer so a cached load cannot hide an ambient scan.
        let (_, cold_work) = crate::instrumentation::measure_deterministic_work(|| {
            evaluate_logical_memory_load_paths(
                &memory,
                Address::symbolic(Variable(989_972)),
                ProgramType::UInt64,
                ExecutionFacts::new(),
                Vec::new(),
                &context,
            )
        });
        cold_samples.push(cold_work);
        let (paths, work) = crate::instrumentation::measure_deterministic_work(|| {
            evaluate_logical_memory_load_paths(
                &memory,
                alias,
                ProgramType::UInt64,
                ExecutionFacts::new(),
                Vec::new(),
                &context,
            )
        });
        let [path] = paths.as_slice() else {
            panic!("one logical read");
        };
        let ExpressionOutcome::Value(value) = &path.outcome else {
            panic!("logical value");
        };
        assert!(matches!(
            value.numeric_value(),
            ProgramValue::UInt64(OldMachineTerm::MemoryLoad(..))
        ));
        samples.push(work);
    }
    for pair in cold_samples.windows(2) {
        assert!(pair[1] <= 4 * pair[0] + 128, "startup: {cold_samples:?}");
    }
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 128),
        "fresh reads after startup: {samples:?}"
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.5s in the parallel gate"]
fn structural_index_read_chains_have_near_linear_producer_work() {
    for (unrelated, cold) in [
        (0, false),
        (64, false),
        (256, false),
        (0, true),
        (256, true),
    ] {
        let mut samples = Vec::new();
        for size in [16, 64, 256] {
            let _session = crate::kernel::VerificationSession::enter();
            let mut memory = SymbolicMemory::new();
            for index in 0..unrelated {
                memory = memory.store(
                    Address::new(
                        AddressBase::Concrete(format!("unrelated{index}")),
                        AddressOffset::constant(0),
                    ),
                    ProgramValue::Int32(OldMachineTerm::constant(0)),
                );
            }
            let memory = intern_memory(memory);
            let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
                let mut index = OldMachineTerm::constant(0);
                for _ in 0..size {
                    if cold {
                        crate::kernel::memory_history::clear_canonical_form_caches();
                    }
                    let mut facts = ExecutionFacts::new();
                    index = canonicalized_offset_index_term(index, &mut facts);
                    let address = Address::new(
                        AddressBase::Concrete("array".into()),
                        AddressOffset::scaled_int32_node(index, 4),
                    );
                    index = canonical_form_of_load(memory.clone(), address, LoadKind::Int32);
                }
            });
            eprintln!("chain size={size} unrelated={unrelated} cold={cold} work={work}");
            assert!(
                work <= 1000 * size,
                "size={size} unrelated={unrelated} work={work}"
            );
            samples.push(work);
        }
        for pair in samples.windows(2) {
            assert!(pair[1] <= 5 * pair[0], "unrelated={unrelated}: {samples:?}");
        }
    }
}

#[test]
fn immediate_pointer_store_readability_does_not_walk_history() {
    let _session = crate::kernel::VerificationSession::enter();
    let cell = Address::new("pointer-slot".into(), AddressOffset::constant(0));
    let target = Address::new("local:pointee".into(), AddressOffset::constant(0));
    let mut samples = Vec::new();
    for size in [8, 32, 128, 512] {
        let mut memory = SymbolicMemory::new()
            .with_block(cell.base.clone(), 8)
            .with_block(target.base.clone(), 4);
        for i in 0..size {
            memory = memory.store(
                Address::new(format!("unrelated-{i}").into(), AddressOffset::constant(0)),
                int32(i),
            );
        }
        let written = crate::kernel::intern_memory(memory.store(
            cell.clone(),
            ProgramValue::typed_pointer(target.clone(), ProgramType::Int32Pointer),
        ));
        let read = Address::loaded_value(&written, &cell);
        let later = crate::kernel::intern_memory(written.memory().clone().store(
            Address::new("other".into(), AddressOffset::constant(0)),
            int32(0),
        ));
        let cached_read = Address::loaded_value(&later, &cell);
        let partial =
            crate::kernel::intern_memory(written.memory().clone().store(cell.clone(), int32(0)));
        let partial_read = Address::loaded_value(&partial, &cell);
        let ended = later.memory().without_local_block(&target.base);
        let goal = |base: Address, bytes| Proposition::MemoryLoadable {
            point: Default::default(),
            memory: later.memory().clone(),
            base,
            bytes: (OldMachineTerm::constant(bytes)).into(),
            wide: false,
        };
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            assert_eq!(
                pointer_read_over_immediate_store(&read),
                Some(target.clone())
            );
            assert!(
                crate::kernel::proof::fact_reasoning::normalizes_context_free(&goal(
                    read.clone(),
                    4
                ))
            );
            assert!(
                !crate::kernel::proof::fact_reasoning::normalizes_context_free(&goal(
                    read.clone(),
                    8
                ))
            );
            assert!(pointer_read_over_immediate_store(&cached_read).is_none());
            assert!(pointer_read_over_immediate_store(&partial_read).is_none());
            assert!(
                later.memory().read_region_identity(&read) != ended.read_region_identity(&read)
            );
            assert!(
                !crate::kernel::reasoning::path_facts::memory_range_still_available(
                    later.memory(),
                    &ended,
                    &read,
                    &PureFactContext::new(),
                )
            );
            assert!(
                !crate::kernel::proof::fact_reasoning::normalizes_context_free(
                    &Proposition::MemoryLoadable {
                        point: Default::default(),
                        memory: ended.clone(),
                        base: read.clone(),
                        bytes: (OldMachineTerm::constant(4)).into(),
                        wide: false,
                    },
                )
            );
            assert!(
                !crate::kernel::proof::fact_reasoning::normalizes_context_free(&goal(
                    cached_read.clone(),
                    4
                ))
            );
        });
        samples.push(work);
    }
    assert!(samples[0] > 0);
    assert!(
        samples.iter().all(|work| *work == samples[0]),
        "{samples:?}"
    );
}

#[test]
fn narrow_read_selection_ignores_unrelated_wide_observations() {
    let mut samples = Vec::new();
    for size in [8, 32, 128, 512] {
        let _session = crate::kernel::VerificationSession::enter();
        let memory = intern_memory_ref(&SymbolicMemory::new());
        let pointer = Address::symbolic(Variable(995_000));
        // Wide reads at a selected point: one of the same address, and
        // `size` of unrelated addresses.
        let wide_site = ProgramPoint::starting_at(&SymbolicMemory::new()).for_exact_read();
        crate::kernel::eval::record_read_access_width(&wide_site, &pointer, LoadKind::Bits64, 8);
        for i in 0..size {
            crate::kernel::eval::record_read_access_width(
                &wide_site,
                &Address::symbolic(Variable(996_000 + i)),
                LoadKind::Bits64,
                8,
            );
        }
        let raw =
            scalar_read_for_exact_cell_at(&ProgramPoint::at(&memory), &pointer, LoadKind::UInt8, 1);
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for _ in 0..2 {
                let read = canonical_scalar_read(&raw);
                assert_eq!(
                    scalar_read_observation(crate::kernel::MachineOperandView::Old(&read))
                        .unwrap()
                        .bytes,
                    1,
                );
            }
        });
        samples.push(work);
    }
    assert!(
        samples.iter().all(|&work| work <= samples[0] * 2 + 64),
        "{samples:?}"
    );
}

/// A pointer load's identity is its version point and cell, never the
/// pointee type it is decoded at (`design/loads.md`, "Pointers"). Reading
/// one cell at N object-pointer types interns one `Load`, and the
/// next differently typed read costs the same whatever N is.
#[test]
fn differently_typed_reads_of_one_pointer_cell_intern_one_load() {
    const TYPES: [ProgramType; 8] = [
        ProgramType::Int32Pointer,
        ProgramType::UInt8Pointer,
        ProgramType::VoidPointer,
        ProgramType::Pointer,
        ProgramType::Int64Pointer,
        ProgramType::UInt16Pointer,
        ProgramType::Float64Pointer,
        ProgramType::Int32PointerPointer,
    ];
    let registry_len = crate::kernel::interned_load_count;
    let mut samples = Vec::new();
    for reads in [4, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let entry = ExecutionState::new().begin_function_entry_memory();
        let point = entry.program_point();
        let cell = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(0));
        let read = |ty: ProgramType| {
            let version = point
                .ordinary_typed_version(&cell, ty)
                .expect("entry version of the pointer cell");
            Pointer::from_point_read(version, ty, &cell)
        };
        let before = registry_len();
        let first = read(TYPES[0]);
        for n in 1..reads {
            let ty = TYPES[n % TYPES.len()];
            let value = read(ty);
            assert_eq!(value.address(), first.address(), "read at {ty:?}");
            assert_eq!(value.provenance(), first.provenance(), "read at {ty:?}");
            assert_eq!(value.program_type(), ty, "the term keeps its own type");
        }
        assert_eq!(
            registry_len() - before,
            1,
            "one cell at one point is one load"
        );
        let (next, work) =
            crate::instrumentation::measure_deterministic_work(|| read(ProgramType::Int16Pointer));
        assert_eq!(next.address(), first.address());
        assert_eq!(registry_len() - before, 1);
        samples.push(work);
    }
    // Interning is one hash probe, charged only on a slot collision, so the
    // next read's work is the same at every N: the earlier reads at other
    // types left one entry, not N.
    assert!(
        samples.iter().all(|&work| work == samples[0]),
        "{samples:?}"
    );
}

/// A store at one object-pointer type answers a load of exactly its cell at
/// any other, across sibling writes, with selection work flat in their
/// number. A function-pointer store answers no object-pointer load, nor the
/// reverse, and a partial store still ends the cell's version.
#[test]
fn a_pointer_store_answers_loads_of_its_category_at_any_pointee_type() {
    let _session = crate::kernel::VerificationSession::enter();
    let object = slot_cell(0);
    let callback = slot_cell(8);
    let sibling = slot_cell(16);
    let target = Address::symbolic(Variable(983_001));
    let pointer = Pointer::new(target.clone(), ProgramType::Int32Pointer);
    let function = Pointer::new(
        Address::function("callback_target"),
        ProgramType::FunctionPointer(CallbackSignature::UNSPECIFIED),
    );
    let start = ExecutionState::new()
        .with_memory(SymbolicMemory::new().with_block(object.base.clone(), 20));
    let written = start.clone().with_memory(
        start
            .memory()
            .clone()
            .store(object.clone(), ProgramValue::Pointer(pointer.clone()))
            .store(callback.clone(), ProgramValue::Pointer(function.clone())),
    );
    let mut samples = Vec::new();
    for count in [4, 64, 256] {
        let mut state = written.clone();
        for value in 0..count {
            state = state.clone().with_memory(state.memory().clone().store(
                sibling.clone(),
                ProgramValue::Int32(OldMachineTerm::constant(value)),
            ));
        }
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            let point = state.program_point();
            let byte_view = point
                .indexed_typed_version(&object, ProgramType::UInt8Pointer)
                .expect("the int32 * store answers a uint8 * load");
            assert_eq!(byte_view.read_version_id(), written.program_point_id());
            let read = Pointer::from_point_read(byte_view, ProgramType::UInt8Pointer, &object);
            let stored = crate::kernel::eval::pointer_read_over_write_program_value(read.address())
                .expect("the stored pointer");
            assert_eq!(stored.address(), &target);
            assert!(
                point
                    .indexed_typed_version(&object, function.program_type())
                    .is_none(),
                "an object-pointer store answers no function-pointer load"
            );
            assert!(
                point
                    .indexed_typed_version(&callback, ProgramType::VoidPointer)
                    .is_none(),
                "a function-pointer store answers no object-pointer load"
            );
        });
        samples.push(work);
    }
    assert!(
        samples.iter().all(|&work| work == samples[0]),
        "{samples:?}"
    );
    let partial = written.clone().with_memory(written.memory().clone().store(
        object.offset_by_bytes(4),
        ProgramValue::Int32(OldMachineTerm::constant(0)),
    ));
    assert!(
        partial
            .program_point()
            .indexed_typed_version(&object, ProgramType::UInt8Pointer)
            .is_none()
    );
}

fn slot_cell(offset: u32) -> Address {
    Address::new(
        "local:pointer-categories".into(),
        AddressOffset::constant(i64::from(offset)),
    )
}

#[test]
fn symbolic_storage_reads_use_the_last_write_within_their_width() {
    let _session = crate::kernel::VerificationSession::enter();
    let cell = SymbolicMemory::local_pointer("symbolic_width");
    let start =
        ExecutionState::new().with_memory(SymbolicMemory::new().with_block(cell.base.clone(), 32));
    let write = |state: &ExecutionState, offset, value| {
        state.clone().with_memory(state.memory().clone().store(
            cell.offset_by_bytes(offset),
            crate::kernel::uint8(OldMachineTerm::constant(value)),
        ))
    };
    let low = write(&start, 0, 1);
    let high_pointer_byte = write(&low, 7, 2);
    let high_slice_byte = write(&high_pointer_byte, 15, 3);
    let pointer_type = ProgramType::Int32Pointer;
    let slice_type = ProgramType::SlicePointer(crate::kernel::SliceElement::UInt8);
    let abstract_type = crate::kernel::TypeParameterName::intern("SymbolicWidthT");
    let boolean =
        ProgramValue::of_stored_bool(crate::kernel::StoredConditionTerm::boolean_cell_read(
            low.program_point().for_exact_read(),
            cell.clone(),
        ));
    let pointer = ProgramValue::Pointer(Pointer::from_point_read(
        high_pointer_byte.program_point().for_exact_read(),
        pointer_type,
        &cell,
    ));
    let slice = ProgramValue::Pointer(Pointer::slice_read(
        high_slice_byte.program_point().for_exact_read(),
        &cell,
        slice_type,
    ));
    let mut samples = Vec::new();
    for count in [4, 64, 256] {
        let mut state = high_slice_byte.clone();
        for value in 0..count {
            state = write(&state, 24, value);
        }
        let site = state.program_point();
        let opaque = AlgebraicTermNode::parameter_load_at(
            site.clone().for_exact_read(),
            cell.clone(),
            abstract_type,
        );
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            assert_eq!(
                symbolic_load_value(&site, &cell, ProgramType::Bool).as_ref(),
                Some(&boolean)
            );
            assert_eq!(
                symbolic_load_value(&site, &cell, ProgramType::Parameter(abstract_type)).as_ref(),
                Some(&opaque)
            );
            assert_eq!(
                symbolic_load_value(&site, &cell, slice_type).as_ref(),
                Some(&slice)
            );
            assert_eq!(
                symbolic_storage_cell_value(&site, &cell, pointer_type).as_ref(),
                Some(&pointer)
            );
            assert_eq!(
                cached_symbolic_storage_cell_value(&site, &cell, pointer_type).as_ref(),
                Some(&pointer)
            );
        });
        samples.push(work);
    }
    assert!(
        samples.iter().all(|work| *work <= samples[0]),
        "{samples:?}"
    );
}

/// A program read at a symbolic index splits into a case per cell of its
/// block, decided without the facts, and the facts then refuse every case but
/// the one they place the index on (`admit_program_read_cases`). The cases
/// are one chain: each later case reads the first case's reduced memory
/// without the cells split off since, and each comparison is refused once.
/// So the work is linear in the cells of the read's block, and cells of
/// other blocks cost nothing.
#[test]
fn a_program_read_refuses_its_fact_free_cases_in_linear_work() {
    let index = Variable(992_101);
    let work = |cells: u32, unrelated: u32| {
        let _session = crate::kernel::VerificationSession::enter();
        let block = AddressBase::from("global:refused_cases");
        let mut memory = SymbolicMemory::new().with_block(block.clone(), cells * 4);
        for cell in 0..cells {
            memory = memory.store(
                Address::new(block.clone(), AddressOffset::constant(i64::from(cell) * 4)),
                int32(cell),
            );
        }
        for other in 0..unrelated {
            memory = memory.store(
                Address::new(
                    AddressBase::Concrete(format!("unrelated{other}")),
                    AddressOffset::constant(0),
                ),
                int32(other),
            );
        }
        let placed = cells - 1;
        let facts = PureFactContext::new().assume_proposition(Proposition::condition_is(
            StoredConditionTerm::int32_equal(
                OldMachineTerm::var(index),
                OldMachineTerm::constant(placed),
            ),
            true,
        ));
        let pointer = Address::new(
            block,
            AddressOffset::scale_int32(OldMachineTerm::var(index), 4),
        );
        let (outcomes, work) = crate::instrumentation::measure_deterministic_work(|| {
            evaluate_memory_load_paths(
                &memory,
                pointer,
                ProgramType::Int32,
                Vec::new().into(),
                Vec::new(),
                &facts,
                false,
                false,
                None,
                None,
            )
            .into_iter()
            .map(|path| path.outcome)
            .collect::<Vec<_>>()
        });
        assert_eq!(
            outcomes,
            vec![ExpressionOutcome::Value(int32(placed))],
            "cells={cells} unrelated={unrelated}"
        );
        work
    };
    let samples = [2, 8, 32, 128].map(|cells| work(cells, 0));
    eprintln!("refused cases: {samples:?}");
    for pair in samples.windows(2) {
        assert!(pair[1] <= 6 * pair[0], "{samples:?}");
    }
    let unrelated = [0, 64, 256].map(|unrelated| work(32, unrelated));
    eprintln!("refused cases beside unrelated blocks: {unrelated:?}");
    assert!(
        unrelated
            .iter()
            .all(|&work| work <= unrelated[0] + unrelated[0] / 10),
        "{unrelated:?}"
    );
}

/// The comparison-form memo outlives a function's verification, so what
/// earlier functions left in it must not change what asking for a form
/// costs: a probe's key comparisons are uncharged and a hit charges the
/// entry's computation once per function. Each fact is rebuilt before it is
/// asked for, so a hit compares equal keys structurally instead of by
/// pointer. The same compound facts are asked for with an empty memo, beside
/// 64 and 256 earlier entries, and after an earlier function memoized them;
/// each costs the same.
#[test]
fn comparison_form_lookups_do_not_depend_on_memo_contents() {
    fn fact(index: u64) -> Proposition {
        let address = Address::symbolic(Variable(989_500 + index));
        let memory = intern_memory(
            SymbolicMemory::new().store(address.clone(), ProgramValue::Int32(37u32.into())),
        );
        let read = crate::kernel::OldMachineTerm::read_named(
            ProgramPoint::at(&memory),
            address,
            LoadKind::Int32,
        );
        let observed = IntegerTerm::from_machine(MachineIntegerType::Int32, read).unwrap();
        let leaf = Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::Equal
                .condition(observed, IntegerTerm::constant_i64(37)),
            true,
        );
        Proposition::And(
            Box::new(leaf.clone()),
            Box::new(Proposition::Not(Box::new(leaf))),
        )
    }
    let _session = crate::kernel::VerificationSession::enter();
    let ask = |facts: std::ops::Range<u64>| {
        let facts = facts.map(fact).collect::<Vec<_>>();
        crate::instrumentation::measure_deterministic_work(|| {
            for fact in &facts {
                assert!(comparison_form(fact).is_some());
            }
        })
        .1
    };
    let targets = 0..8;
    let mut samples = Vec::new();
    for earlier in [0u64, 64, 256] {
        COMPARISON_FORMS.with(|cache| cache.borrow_mut().clear());
        for index in 0..earlier {
            comparison_form(&fact(1_000 + index));
        }
        crate::instrumentation::advance_memo_generation();
        samples.push(ask(targets.clone()));
    }
    crate::instrumentation::advance_memo_generation();
    samples.push(ask(targets));
    assert!(
        samples.iter().all(|work| *work == samples[0]),
        "cold, beside 64 and 256 earlier entries, then memoized: {samples:?}"
    );
}
