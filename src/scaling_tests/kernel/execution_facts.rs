use super::*;
use crate::kernel::{OldMachineTerm, Variable};

fn equation(index: u64) -> Proposition {
    Proposition::condition_is(
        StoredConditionTerm::int32_equal(
            OldMachineTerm::var(Variable(index)),
            OldMachineTerm::constant(0),
        ),
        true,
    )
}

/// Each of eight forks of an indexed prefix of `size` facts appends its own
/// public and internal facts and an indexed stream of `effects` effects
/// (merged into the prefix's index when short, kept as a layer when long),
/// is filtered to
/// its public facts, as publication filters a path, and is asked about
/// membership. Returns the facts indexed from scratch, the facts merged
/// into a built index, and the deterministic work of the whole run.
fn forked_publication_work(size: u64, effects: u64) -> (usize, usize, usize) {
    let mut prefix = ExecutionFacts::new();
    prefix.ensure_indexed();
    for index in 0..size {
        prefix.push(ExecutionPureFact::new(equation(index)));
    }
    let indexed = indexed_execution_facts();
    let merged = merged_index_facts();
    let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
        for fork in 0..8u64 {
            let base = 1_000_000 + 100 * fork;
            let mut facts = prefix.clone();
            facts.push(ExecutionPureFact::new(equation(base)));
            facts.push(ExecutionPureFact::internal(equation(base + 1)));
            // An internal occurrence of a public prefix fact's proposition.
            facts.push(ExecutionPureFact::internal(equation(0)));
            let mut effect_stream = ExecutionFacts::new();
            effect_stream.ensure_indexed();
            for effect in 2..2 + effects {
                effect_stream.push(ExecutionPureFact::certified_for_tests(equation(
                    base + effect,
                )));
            }
            facts.extend_shared(&effect_stream);
            let published = facts.filtered(|fact| fact.is_public());
            assert_eq!(published.len(), (size + 1 + effects) as usize);
            // Hits in the prefix, the suffix and the effects.
            assert!(published.contains(&ExecutionPureFact::new(equation(size / 2))));
            assert!(published.contains(&ExecutionPureFact::new(equation(base))));
            assert!(published.contains_proposition(&equation(base + 3)));
            // The kept public occurrence of a dropped internal one's
            // proposition, and misses for what the filter dropped.
            assert!(published.contains_proposition(&equation(0)));
            assert!(!published.contains_proposition(&equation(base + 1)));
            assert!(!published.contains(&ExecutionPureFact::internal(equation(0))));
        }
    });
    (
        indexed_execution_facts() - indexed,
        merged_index_facts() - merged,
        work,
    )
}

/// Publishing a fork of a long indexed prefix costs its own suffix: the
/// filter to public facts keeps the prefix's index by dropping only the
/// removed occurrences, and appending a fork's effects merges their index
/// into it. Before, the filtered stream was unindexed, and its first
/// membership query indexed the whole prefix once per fork.
#[test]
fn filtered_publication_of_a_forked_prefix_keeps_its_index() {
    let _session = crate::kernel::VerificationSession::enter();
    for effects in [4, 32] {
        let samples =
            [16, 64, 256, 1024].map(|size| (size, forked_publication_work(size, effects)));
        let first = samples[0].1;
        assert!(first.2 > 0, "{samples:?}");
        for (_, sample) in &samples {
            assert_eq!(
                sample, &first,
                "publication beside {effects} effects grew with the prefix: {samples:?}"
            );
        }
    }
}

/// Appends `appends` indexed streams of 32 facts each, every one too long to
/// merge into the top layer, onto one indexed stream, so the layers past the
/// limit merge again and again. Returns the facts merged and indexed from
/// scratch, and checks a lookup of every appended stream's facts.
fn repeated_layer_work(appends: u64) -> (usize, usize) {
    const LENGTH: u64 = 32;
    let mut stream = ExecutionFacts::new();
    stream.ensure_indexed();
    stream.push(ExecutionPureFact::new(equation(0)));
    let indexed = indexed_execution_facts();
    let merged = merged_index_facts();
    for append in 0..appends {
        let mut appended = ExecutionFacts::new();
        appended.ensure_indexed();
        for index in 0..LENGTH {
            appended.push(ExecutionPureFact::new(equation(
                2_000_000 + append * LENGTH + index,
            )));
        }
        stream.extend_shared(&appended);
    }
    let work = (
        merged_index_facts() - merged,
        indexed_execution_facts() - indexed,
    );
    for append in 0..appends {
        assert!(stream.contains_proposition(&equation(2_000_000 + append * LENGTH + 7)));
    }
    assert!(!stream.contains_proposition(&equation(1)));
    work
}

/// Repeated long appends onto one stream keep the merge work linear in the
/// appended facts: each merge of the two smallest layers iterates the
/// smaller, which is never longer than one appended stream.
#[test]
fn repeated_layer_merges_cost_the_appended_facts() {
    let _session = crate::kernel::VerificationSession::enter();
    let samples = [8u64, 16, 32, 64].map(|appends| (appends, repeated_layer_work(appends)));
    for (appends, (merged, indexed)) in &samples {
        assert!(*merged > 0, "{samples:?}");
        assert!(
            *merged <= 32 * *appends as usize,
            "layer merges exceeded the appended facts: {samples:?}"
        );
        assert_eq!(*indexed, 0, "{samples:?}");
    }
    // Linear: each further append merges at most one appended stream's
    // facts (16, 24, 28 and 30 per append at 8 to 64 appends on 2026-12-04,
    // approaching 32 as the first four layers stop being free).
    for pair in samples.windows(2) {
        let (appends, (merged, _)) = pair[0];
        let (more, (more_merged, _)) = pair[1];
        assert!(
            more_merged - merged <= 32 * (more - appends) as usize,
            "layer merges grew faster than the appends: {samples:?}"
        );
    }
}

#[test]
fn interface_publication_keeps_first_occurrences_without_scanning_the_prefix() {
    for size in [16, 64, 256, 1024] {
        let mut facts = ExecutionFacts::new();
        take_fact_reads();
        for index in 0..size {
            facts.push_if_new_proposition(&ExecutionPureFact::new(equation(index)));
            facts.push_if_new_proposition(&ExecutionPureFact::internal(equation(index)));
        }
        assert_eq!(take_fact_reads(), 0, "size {size}");
        assert_eq!(facts.len(), size as usize);
        for (index, fact) in facts.iter().enumerate() {
            assert_eq!(fact, &ExecutionPureFact::new(equation(index as u64)));
        }
    }
}
