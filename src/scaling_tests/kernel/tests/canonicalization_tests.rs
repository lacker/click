// Scaling tests of `src/kernel/tests/canonicalization_tests.rs`: deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;

/// Collecting the variables of a load stops at the load: its point names a
/// place, not a term, so the states behind it are not walked
/// (`design/point-named-reads.md`, 4g). Each level of this DAG is reached
/// through two cells of the level above; walking it as a tree visited
/// `2^depth` states. Collecting the load's variables now does not depend on
/// the depth at all; a freshness ceiling counts each state once, linear in
/// the depth.
#[test]
fn variable_collection_stops_at_a_shared_state_dag() {
    let samples = [8usize, 16, 32, 64].map(|depth| {
        let load = nested_state_load(depth);
        crate::kernel::reasoning::variable_collection::clear_shared_memory_variables();
        let (variables, work) = crate::instrumentation::measure_deterministic_work(|| {
            let mut variables = BTreeSet::new();
            crate::kernel::reasoning::collect_bitvector_variables(&load, &mut variables);
            variables
        });
        assert!(variables.is_empty(), "depth {depth}: {variables:?}");
        // A freshness ceiling still reaches every state behind the load,
        // through each state's remembered bound: each state is counted once.
        crate::kernel::reasoning::variable_collection::clear_shared_memory_variables();
        let (_, ceiling_work) = crate::instrumentation::measure_deterministic_work(|| {
            crate::kernel::reasoning::variable_collection::execution_variable_ceiling(
                None,
                |variables| crate::kernel::reasoning::collect_bitvector_variables(&load, variables),
            )
        });
        (depth, work, ceiling_work)
    });
    assert!(
        samples.iter().all(|(_, work, _)| *work == samples[0].1),
        "collection should not depend on the DAG depth: {samples:?}"
    );
    for (depth, _, ceiling_work) in samples {
        assert!(
            ceiling_work >= depth,
            "counting a state is charged: {samples:?}"
        );
    }
    for pair in samples.windows(2) {
        let ((_, _, work), (_, _, next_work)) = (pair[0], pair[1]);
        assert!(
            next_work <= 2 * work + 8,
            "a ceiling should be linear in the DAG depth: {samples:?}"
        );
    }
}

/// A state one store past a counted one is counted from that one's
/// variables by the entries the store changed, not by walking every cell:
/// counting the state after the store costs the same beside 16 to 1024
/// unrelated cells. (A read no longer counts its state, 4g; whole-state
/// facts and a nodeless read's ceiling still do.) Counting each reached state whole made the
/// collection linear in the unrelated cells, which is what made a round
/// trip's extra copy grow with the unrelated allocations beside it.
#[test]
fn variable_collection_after_a_store_costs_the_store() {
    let block = AddressBase::Concrete("counted-history".to_string());
    let at = |offset: i64| Address::new(block.clone(), AddressOffset::constant(offset));
    let samples = [16usize, 64, 256, 1024].map(|cells| {
        let mut memory = SymbolicMemory::new().with_block("counted-history", 4 * cells as u32 + 8);
        for index in 0..cells {
            memory = memory.store(
                at(4 * index as i64),
                ProgramValue::Int32(OldMachineTerm::var(Variable(7_000_000 + index as u64))),
            );
        }
        let before = crate::kernel::intern_memory(memory.clone());
        crate::kernel::reasoning::variable_collection::clear_shared_memory_variables();
        let mut variables = BTreeSet::new();
        crate::kernel::reasoning::variable_collection::collect_shared_memory_bitvector_variables(
            &before,
            &mut variables,
        );
        assert_eq!(variables.len(), cells);
        let after = memory.store(
            at(0),
            ProgramValue::Int32(OldMachineTerm::var(Variable(7_900_000))),
        );
        let after = crate::kernel::intern_memory(after);
        let (variables, work) = crate::instrumentation::measure_deterministic_work(|| {
            let mut variables = BTreeSet::new();
            crate::kernel::reasoning::variable_collection::collect_shared_memory_bitvector_variables(
                &after,
                &mut variables,
            );
            variables
        });
        assert!(variables.contains(&Variable(7_900_000)));
        assert!(
            !variables.contains(&Variable(7_000_000)),
            "the overwritten cell's variable leaves"
        );
        assert_eq!(variables.len(), cells);
        (cells, work)
    });
    let (_, first) = samples[0];
    assert!(
        samples.iter().all(|(_, work)| *work <= first + 4),
        "a store's collection grows with unrelated cells: {samples:?}"
    );
}

/// The canonical-form memos outlive a function's verification, so what an
/// earlier function left in them must not change a later function's charge:
/// a lookup's probe comparisons charge nothing, and the first hit in a
/// function charges the entry as the cold computation would. The same reads
/// are canonicalized beside earlier entries of identical syntax over other
/// states (equal scalar keys that differ only in their sources) and after
/// the same reads were canonicalized by an earlier function.
#[test]
fn canonical_form_memo_charges_do_not_depend_on_earlier_entries() {
    fn reads(prefix: &str, count: usize) -> Vec<OldMachineTerm> {
        let base = SymbolicMemory::new().with_block("memo-data", 8);
        (0..count)
            .map(|index| {
                let memory = crate::kernel::intern_memory(base.clone().store(
                    Address::new(
                        format!("{prefix}{index}").as_str().into(),
                        AddressOffset::constant(0),
                    ),
                    ProgramValue::Int32(OldMachineTerm::constant(0)),
                ));
                let load = OldMachineTerm::read_named(
                    ProgramPoint::at(&memory),
                    Box::new(Address::new("memo-data".into(), AddressOffset::constant(0))),
                    crate::kernel::LoadKind::Int32,
                );
                OldMachineTerm::written_binary(
                    MachineIntegerType::Int32,
                    MachineBinaryOp::Add,
                    load,
                    OldMachineTerm::constant(1),
                )
            })
            .collect()
    }
    let canonicalize = |terms: &[OldMachineTerm]| {
        for term in terms {
            crate::kernel::eval::canonical_term(term);
        }
    };
    for count in [4, 16, 64] {
        let _session = crate::kernel::VerificationSession::enter();
        // Each function builds its own terms: a term's lazily built key is
        // its own, not a memo's.
        let measure = || {
            let targets = reads("target", count);
            crate::instrumentation::measure_deterministic_work(|| canonicalize(&targets)).1
        };
        crate::kernel::memory_history::clear_canonical_form_caches();
        crate::instrumentation::advance_memo_generation();
        let cold = measure();

        crate::kernel::memory_history::clear_canonical_form_caches();
        canonicalize(&reads("earlier", 4 * count));
        crate::instrumentation::advance_memo_generation();
        let beside_earlier = measure();
        crate::instrumentation::advance_memo_generation();
        let after_earlier_function = measure();
        assert!(cold > 0, "count={count}");
        assert_eq!(
            (beside_earlier, after_earlier_function),
            (cold, cold),
            "count={count}: earlier entries changed the charge"
        );
    }
}
