//! A check that lowering is fact-stable.
//!
//! Facts may decide whether lowering succeeds, discharge its obligations,
//! and add side facts, but they never change the term it produces: when
//! lowering succeeds under facts and under no facts, the two terms are the
//! same up to the names of bound variables (`docs/internals/raise-lower-principle.md`).
//! A lowering that rewrites through a fact, such as `f(a)` to `g(b)` because
//! `f(a) == g(b)` is known, yields a term no other context lowers to, so the
//! fact holding it has no Surface form.
//!
//! Setting `CLICK_FACT_STABILITY=<path>` lowers every checked proof
//! proposition a second time with the same policy and no facts, and appends
//! one line per lowering whose fact-free result is not the same term: a
//! `differs` line when it is another term, `paths:N` when it is several
//! paths the facts chose among, and `refused` when it is refused. Only
//! `differs` breaks the current rule; the other two are where facts still
//! decide lowering instead of being obligations. The check only observes;
//! the lowering's own result is unchanged.

#[cfg(test)]
use crate::kernel::{CompareRelation, MachineIntegerType};

use super::Proposition;

thread_local! {
    /// Set while the fact-free lowering runs, so it is not checked in turn.
    static SHADOWING: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// How to remove what the running shadow added to session registries,
    /// newest first when replayed.
    static UNDO: std::cell::RefCell<Vec<Box<dyn FnOnce()>>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// Whether a fact-free shadow evaluation is running.
pub(crate) fn shadowing() -> bool {
    SHADOWING.with(std::cell::Cell::get)
}

/// Records `undo`, which removes an entry the running shadow evaluation just
/// added to a session registry. The shadow replays these when it ends, so a
/// name it minted never reaches the observed run. Outside a shadow, nothing.
pub(crate) fn undo_when_shadow_ends(undo: impl FnOnce() + 'static) {
    if shadowing() {
        UNDO.with(|entries| entries.borrow_mut().push(Box::new(undo)));
    }
}

#[cfg(test)]
thread_local! {
    static CAPTURE: std::cell::RefCell<Option<Vec<String>>> = const { std::cell::RefCell::new(None) };
}

/// Runs `run` with the check recording to memory, and returns its lines.
#[cfg(test)]
pub(crate) fn capture(run: impl FnOnce()) -> Vec<String> {
    CAPTURE.with(|lines| lines.replace(Some(Vec::new())));
    run();
    CAPTURE.with(|lines| lines.take()).unwrap_or_default()
}

thread_local! {
    /// The routes where facts chose part of a term, in the order the
    /// lowering under facts took them; [`ChoiceScope`] reads its own.
    static CHOSEN: std::cell::RefCell<Vec<&'static str>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// Notes that facts chose part of the term being built, through `route`:
/// a rewrite through a recorded equality, or a decision between two terms,
/// rather than a decision that only refuses the term or discharges one of
/// its obligations. Only the audit reads it; with the audit off this is the
/// one flag check.
pub(crate) fn chosen_by_facts(route: &'static str) {
    if enabled() {
        CHOSEN.with(|chosen| chosen.borrow_mut().push(route));
    }
}

/// Where the routes noted from now on begin, for [`choices_since`];
/// `None` with the audit off.
pub(crate) fn choice_mark() -> Option<usize> {
    enabled().then(|| CHOSEN.with(|chosen| chosen.borrow().len()))
}

/// The routes noted since `mark`, in the order noted, for a memo to replay
/// with [`chosen_by_facts`] when a later lookup reuses its result.
pub(crate) fn choices_since(mark: Option<usize>) -> Vec<&'static str> {
    let Some(start) = mark else {
        return Vec::new();
    };
    CHOSEN.with(|chosen| chosen.borrow().get(start..).unwrap_or_default().to_vec())
}

/// The routes [`chosen_by_facts`] notes while it is alive; dropping it
/// forgets them, so a lowering that returns early leaves none behind.
/// With the audit off it holds nothing and costs the one flag check.
pub(crate) struct ChoiceScope(Option<usize>);

impl ChoiceScope {
    pub(crate) fn enter() -> Self {
        Self(choice_mark())
    }

    /// The distinct routes noted since the scope began, in first-use order.
    pub(crate) fn routes(&self) -> Vec<&'static str> {
        let Some(start) = self.0 else {
            return Vec::new();
        };
        CHOSEN.with(|chosen| {
            let mut routes = Vec::new();
            for route in chosen.borrow().iter().skip(start) {
                if !routes.contains(route) {
                    routes.push(*route);
                }
            }
            routes
        })
    }
}

impl Drop for ChoiceScope {
    fn drop(&mut self) {
        if let Some(start) = self.0 {
            CHOSEN.with(|chosen| chosen.borrow_mut().truncate(start));
        }
    }
}

pub(crate) fn enabled() -> bool {
    if SHADOWING.with(std::cell::Cell::get) {
        return false;
    }
    #[cfg(test)]
    if CAPTURE.with(|lines| lines.borrow().is_some()) {
        return true;
    }
    crate::instrumentation::FACT_STABILITY_RECORDS.enabled()
}

/// The outcome of the fact-free lowering beside the lowering under facts.
pub(crate) enum FactFree {
    /// It produced this one term.
    Term(Proposition),
    /// It produced this many paths, not one: under facts, the facts chose.
    Paths(usize),
    /// It was refused: facts decided that the lowering succeeds.
    Refused,
}

/// Runs `lower` as the fact-free lowering.
pub(crate) fn shadow<T>(lower: impl FnOnce() -> T) -> T {
    struct Restore;
    impl Drop for Restore {
        fn drop(&mut self) {
            let entries = UNDO.with(|entries| std::mem::take(&mut *entries.borrow_mut()));
            for undo in entries.into_iter().rev() {
                undo();
            }
            SHADOWING.with(|flag| flag.set(false));
        }
    }
    SHADOWING.with(|flag| flag.set(true));
    let _restore = Restore;
    crate::instrumentation::without_charging(lower)
}

/// Whether two lowered propositions are the same term up to the names of
/// bound variables, the equality both lowering audits use.
pub(crate) fn same_up_to_binders(left: &Proposition, right: &Proposition) -> bool {
    left == right
        || crate::kernel::api::contract_certification::propositions_alpha_equivalent(left, right)
        || (has_retained_machine_fold_comparison(left)
            && has_retained_machine_fold_comparison(right)
            && crate::kernel::proof::propositions_are_alpha_equal(left, right))
        || same_integer_equality_alpha(left, right)
        || same_int32_fold_equality(left, right)
}

// A checked call postcondition may retain the same integer equality with
// different shared-term IDs after its source spelling is lowered again.
// The state-aware alpha key still compares free variables, sorts, and reads.
pub(crate) fn same_integer_equality_alpha(left: &Proposition, right: &Proposition) -> bool {
    use crate::kernel::IntegerComparisonOperator::Equal;
    matches!(left.written_integer_comparison(), Some((Equal, _, true)))
        && matches!(right.written_integer_comparison(), Some((Equal, _, true)))
        && crate::kernel::proof::propositions_are_alpha_equal(left, right)
}

fn same_int32_fold_equality(left: &Proposition, right: &Proposition) -> bool {
    use crate::kernel::machine_integer::comparison::int32_fold_equality;
    let (
        Proposition::ConditionIs(left_condition, left_truth),
        Proposition::ConditionIs(right_condition, right_truth),
    ) = (left, right)
    else {
        return false;
    };
    left_truth == right_truth
        && int32_fold_equality(left_condition.producer_view()).is_some()
        && int32_fold_equality(right_condition.producer_view()).is_some()
        && crate::kernel::proof::propositions_are_alpha_equal(left, right)
}

// The structural fold spelling introduces fresh binder IDs. Use the
// state-aware alpha key for the comparison, preserving free variables and
// the identity of any loads.
fn has_retained_machine_fold_comparison(proposition: &Proposition) -> bool {
    use crate::kernel::IntegerTerm;
    let Some((_, operands, _)) = proposition.written_integer_comparison() else {
        return false;
    };
    operands.iter().any(|operand| {
        matches!(operand.as_ref(), IntegerTerm::Machine(machine)
            if machine.shared_operand().is_some_and(|root| root.has_machine_folds()))
    })
}

/// Records `site` when its lowering under facts differs from its fact-free
/// lowering.
pub(crate) fn compare(site: &str, with_facts: &Proposition, fact_free: &FactFree) {
    compare_with_choices(site, with_facts, fact_free, &[]);
}

/// [`compare`] for a lowering under facts that ran inside a
/// [`ChoiceScope`]: `chosen` names the routes where facts chose part of
/// its term ([`chosen_by_facts`]). A fact-free refusal beside such a choice
/// is not a refusal the facts merely decided: the term itself is the facts'
/// choice, so it is a `differs` row.
pub(crate) fn compare_with_choices(
    site: &str,
    with_facts: &Proposition,
    fact_free: &FactFree,
    chosen: &[&'static str],
) {
    // Alpha comparison can rename binders and canonicalize read terms. Like
    // the shadow lowering, this is audit work, not work by the proof being
    // observed. Charging it makes enabling the audit change proof outcomes.
    crate::instrumentation::without_charging(|| {
        compare_uncharged(site, with_facts, fact_free, chosen)
    });
}

fn compare_uncharged(
    site: &str,
    with_facts: &Proposition,
    fact_free: &FactFree,
    chosen: &[&'static str],
) {
    crate::instrumentation::FACT_STABILITY_RECORDS.count_checked();
    let line = match fact_free {
        FactFree::Term(term) if same_up_to_binders(with_facts, term) => {
            return;
        }
        FactFree::Refused if !chosen.is_empty() => format!(
            "differs\tfact-chosen ({}): {site}\t{}\t\t{}\n",
            chosen.join(", "),
            bounded(with_facts),
            thread_name()
        ),
        // Facts decided whether the lowering succeeds. The current rule
        // admits this, but it is where definedness still lives inside
        // lowering rather than in an obligation, so the audit counts it.
        FactFree::Refused => format!(
            "refused\t{site}\t{}\t\t{}\n",
            bounded(with_facts),
            thread_name()
        ),
        FactFree::Term(term) => format!(
            "differs\t{site}\t{}\t{}\t{}\n",
            bounded(with_facts),
            bounded(term),
            thread_name()
        ),
        FactFree::Paths(count) => format!(
            "paths:{count}\t{site}\t{}\t\t{}\n",
            bounded(with_facts),
            thread_name()
        ),
    };
    #[cfg(test)]
    if CAPTURE.with(|lines| {
        lines
            .borrow_mut()
            .as_mut()
            .map(|lines| lines.push(line.clone()))
            .is_some()
    }) {
        return;
    }
    crate::instrumentation::FACT_STABILITY_RECORDS.write(&line);
}

/// Records `site` when its fact-free lowering differs from the same
/// lowering with each read kept as written
/// ([`crate::kernel::assumptions::with_reads_as_written`]), as a
/// `read-resolved` line: lowering decided something by the value a store
/// left in a cell, where a read names its version point
/// (`docs/internals/raise-lower-principle.md`). The fact-free term is the
/// third field, the reads-as-written one the fourth.
pub(crate) fn compare_read_resolution(
    site: &str,
    fact_free: &FactFree,
    reads_as_written: &FactFree,
) {
    crate::instrumentation::without_charging(|| {
        let same = match (fact_free, reads_as_written) {
            (FactFree::Term(left), FactFree::Term(right)) => same_up_to_binders(left, right),
            (FactFree::Paths(left), FactFree::Paths(right)) => left == right,
            (FactFree::Refused, FactFree::Refused) => true,
            _ => false,
        };
        if same {
            return;
        }
        let printed = |outcome: &FactFree| match outcome {
            FactFree::Term(term) => format!("{term:?}"),
            FactFree::Paths(count) => format!("paths:{count}"),
            FactFree::Refused => "refused".to_string(),
        };
        let (left, right) = (printed(fact_free), printed(reads_as_written));
        // Two lowerings of one proposition share a long prefix; show each
        // from shortly before the first character where they differ.
        let start = left
            .char_indices()
            .zip(right.chars())
            .find(|((_, a), b)| a != b)
            .map_or(0, |((at, _), _)| at)
            .saturating_sub(200);
        let window = |printed: &str| {
            let start = (0..=start.min(printed.len()))
                .rev()
                .find(|at| printed.is_char_boundary(*at))
                .unwrap_or(0);
            let shown = printed[start..]
                .chars()
                .filter(|c| *c != '\n' && *c != '\t')
                .take(4000)
                .collect::<String>();
            if start == 0 {
                shown
            } else {
                format!("…{shown}")
            }
        };
        record(format!(
            "read-resolved\t{site}\t{}\t{}\t{}\n",
            window(&left),
            window(&right),
            thread_name()
        ));
    });
}

/// Records a C program read whose outcomes under facts differ from its
/// fact-free outcomes, as a `differs` line at site `program read: <cause>`.
/// The cause names the first difference ([`program_read_cause`]).
pub(crate) fn compare_program_read<V: std::fmt::Debug + PartialEq>(
    with_facts: &[&crate::kernel::ExpressionOutcome<V>],
    fact_free: &[&crate::kernel::ExpressionOutcome<V>],
) {
    crate::instrumentation::without_charging(|| {
        crate::instrumentation::FACT_STABILITY_RECORDS.count_checked();
        if with_facts == fact_free {
            return;
        }
        let render = |outcomes: &[&crate::kernel::ExpressionOutcome<V>]| -> String {
            format!("{outcomes:?}")
                .chars()
                .filter(|c| *c != '\n' && *c != '\t')
                .take(4000)
                .collect()
        };
        let line = format!(
            "differs\tprogram read: {}\t{}\t{}\t{}\n",
            program_read_cause(with_facts, fact_free),
            render(with_facts),
            render(fact_free),
            thread_name()
        );
        record(line);
    });
}

/// Why a program read's outcomes under facts differ from its fact-free ones,
/// by their first difference:
///
/// - `prune`: the two produce different numbers of cases, so facts chose
///   among them;
/// - `definedness`: one is a value where the other is undefined behavior or
///   an error, so facts decided that the read succeeds;
/// - `id-only`: the two print alike but for shared-term allocation ids (a
///   shared term prints its content fingerprint, so different content
///   never reaches this case);
/// - `version-alias`: both are reads, of different cells or versions, so
///   facts selected what the read names;
/// - `value-fold`: facts replaced the read by another value.
pub(crate) fn program_read_cause<V: std::fmt::Debug + PartialEq>(
    with_facts: &[&crate::kernel::ExpressionOutcome<V>],
    fact_free: &[&crate::kernel::ExpressionOutcome<V>],
) -> &'static str {
    use crate::kernel::ExpressionOutcome::Value;
    if with_facts.len() != fact_free.len() {
        return "prune";
    }
    let Some((with_facts, fact_free)) = with_facts
        .iter()
        .zip(fact_free)
        .find(|(left, right)| left != right)
    else {
        return "id-only";
    };
    let (Value(with_facts), Value(fact_free)) = (with_facts, fact_free) else {
        return "definedness";
    };
    let (with_facts, fact_free) = (format!("{with_facts:?}"), format!("{fact_free:?}"));
    if without_term_ids(&with_facts) == without_term_ids(&fact_free) {
        "id-only"
    } else if is_read(&with_facts) && is_read(&fact_free) {
        "version-alias"
    } else {
        "value-fold"
    }
}

fn is_read(printed: &str) -> bool {
    printed.contains("MemoryLoad(") || printed.contains("Load(Load(")
}

/// `printed` with each shared term's `id: N` blanked.
fn without_term_ids(printed: &str) -> String {
    let mut out = String::with_capacity(printed.len());
    let mut rest = printed;
    while let Some(at) = rest.find("id: ") {
        out.push_str(&rest[..at + 4]);
        rest = rest[at + 4..].trim_start_matches(|c: char| c.is_ascii_digit());
    }
    out.push_str(rest);
    out
}

fn record(line: String) {
    #[cfg(test)]
    if CAPTURE.with(|lines| {
        lines
            .borrow_mut()
            .as_mut()
            .map(|lines| lines.push(line.clone()))
            .is_some()
    }) {
        return;
    }
    crate::instrumentation::FACT_STABILITY_RECORDS.write(&line);
}

/// The running thread's name, which names the mdtest fixture under
/// `scripts/audit.sh fact-stability`.
fn thread_name() -> String {
    std::thread::current().name().unwrap_or("").to_string()
}

fn bounded(proposition: &Proposition) -> String {
    format!("{proposition:?}")
        .chars()
        .filter(|c| *c != '\n' && *c != '\t')
        .take(4000)
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::{OldMachineTerm, Variable};

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.5s in the parallel gate"]
    fn a_proposition_lowered_without_consulting_facts_is_stable() {
        let c = "int32 id(int32 x) { return x; }";
        let click = r#"verifying "f.c";

int32 id(int32 x) {
    requires 0 <= x and x <= 10;
    ensures result == x;
} by {
    have x <= 10;
    step_until(function.exit);
    close();
}
"#;
        let lines = capture(|| {
            crate::surface::verify_c_sources(click, &[("f.c", c)]).unwrap();
        });
        assert!(lines.is_empty(), "{lines:#?}");
    }

    #[test]
    fn comparing_alpha_equivalent_binders_does_not_charge_the_observed_proof() {
        // The two differ in their display names only, so they are
        // alpha-equivalent but not one value, and comparing them is work.
        let quantified = |var: Variable, name: &str| {
            crate::kernel::quantifiers::test_exists(
                name.into(),
                var,
                crate::kernel::Sort::ProgramInt32,
                Proposition::MemoryLoadable {
                    point: Default::default(),
                    memory: crate::kernel::SymbolicMemory::new().with_declared_scalar_block(
                        "local:word".into(),
                        4,
                        crate::kernel::ProgramType::Int32,
                    ),
                    base: crate::kernel::Address::symbolic(Variable(700)),
                    bytes: (OldMachineTerm::var(var)).into(),
                    wide: false,
                },
            )
        };
        let left = quantified(Variable(701), "x");
        let right = quantified(Variable(702), "y");
        let (equal, comparison_work) = crate::instrumentation::measure_deterministic_work(|| {
            crate::kernel::api::contract_certification::propositions_alpha_equivalent(&left, &right)
        });
        assert!(equal);
        assert!(
            comparison_work > 0,
            "the regression must exercise real comparison work"
        );
        let (lines, audit_work) = crate::instrumentation::measure_deterministic_work(|| {
            capture(|| compare("binder budget", &left, &FactFree::Term(right)))
        });
        assert!(lines.is_empty());
        assert_eq!(audit_work, 0);
    }

    const TABLE_C: &str = "const int32 values[4] = {1, 2, 3, 4};
int32 g(int32 x) {
    int32 r = 0;
    if (0 <= x && x < 4) {
        r = values[x];
    }
    return r;
}";
    const TABLE_CLICK: &str = r#"verifying "t.c";

int32 g(int32 x) {
    ensures result >= 0;
    ensures result <= 4;
}
"#;

    /// The guard `0 <= x < 4` keeps the read of `values[x]` to the table's
    /// four cells; without it, the read also has the cases past the table,
    /// which the audit reports. Checking the read charges the observed proof
    /// nothing and leaves no name behind: the verdict and the deterministic
    /// work are the same with the audit on as off. Debug builds also assert,
    /// per read, that the shadow left every load registry and the
    /// program-point sequence as it found them.
    #[test]
    #[ignore = "nightly: 1.8s"]
    fn a_program_read_facts_prune_is_reported_without_changing_the_proof() {
        let verify = || crate::surface::verify_c_sources(TABLE_CLICK, &[("t.c", TABLE_C)]).is_ok();
        verify();
        let (off, off_work) = crate::instrumentation::measure_deterministic_work(verify);
        let mut on = false;
        let (lines, on_work) =
            crate::instrumentation::measure_deterministic_work(|| capture(|| on = verify()));
        assert!(
            lines
                .iter()
                .any(|line| line.starts_with("differs\tprogram read: prune\t")),
            "{lines:#?}"
        );
        assert!(off);
        assert_eq!(on, off);
        assert_eq!(on_work, off_work);
    }

    #[test]
    fn a_program_read_difference_names_its_first_cause() {
        use crate::kernel::{ExpressionOutcome, UndefinedBehavior};
        let value = |text: &'static str| ExpressionOutcome::<&str>::Value(text);
        let undefined =
            ExpressionOutcome::<&str>::UndefinedBehavior(UndefinedBehavior::UninitializedRead);
        let cause = |left: &[ExpressionOutcome<&str>], right: &[ExpressionOutcome<&str>]| {
            program_read_cause(
                &left.iter().collect::<Vec<_>>(),
                &right.iter().collect::<Vec<_>>(),
            )
        };
        assert_eq!(cause(&[value("1")], &[value("1"), value("2")]), "prune");
        assert_eq!(cause(&[value("1")], &[undefined.clone()]), "definedness");
        assert_eq!(
            cause(
                &[value("T { id: 3, fingerprint: 7 }")],
                &[value("T { id: 4, fingerprint: 7 }")]
            ),
            "id-only"
        );
        // Two terms of different content are not id-only, though their
        // ids differ too: the fingerprint is their content.
        assert_eq!(
            cause(
                &[value("MemoryLoad(p, T { id: 3, fingerprint: 7 })")],
                &[value("MemoryLoad(p, T { id: 4, fingerprint: 8 })")]
            ),
            "version-alias"
        );
        assert_eq!(
            cause(&[value("MemoryLoad(p, a)")], &[value("MemoryLoad(q, a)")]),
            "version-alias"
        );
        assert_eq!(
            cause(&[value("Constant(1)")], &[value("MemoryLoad(q, a)")]),
            "value-fold"
        );
    }

    #[test]
    fn a_lowering_that_resolved_a_read_is_reported() {
        let decided =
            Proposition::condition_is(crate::kernel::StoredConditionTerm::constant(true), true);
        let written = Proposition::condition_is(
            crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                MachineIntegerType::Int32,
                CompareRelation::Equal,
                [
                    &OldMachineTerm::var(Variable(7)),
                    &OldMachineTerm::constant(0),
                ],
            ),
            true,
        );
        let lines = capture(|| {
            compare_read_resolution(
                "site",
                &FactFree::Term(decided.clone()),
                &FactFree::Term(written.clone()),
            );
            compare_read_resolution(
                "site",
                &FactFree::Term(written.clone()),
                &FactFree::Term(written.clone()),
            );
            compare_read_resolution("site", &FactFree::Refused, &FactFree::Refused);
            compare_read_resolution("site", &FactFree::Paths(2), &FactFree::Refused);
        });
        assert_eq!(lines.len(), 2, "{lines:#?}");
        assert!(lines[0].starts_with("read-resolved\tsite\t"), "{lines:#?}");
        assert!(
            lines[1].starts_with("read-resolved\tsite\tpaths:2\trefused\t"),
            "{lines:#?}"
        );
    }

    #[test]
    fn a_term_that_differs_from_its_fact_free_lowering_is_reported() {
        let decided =
            Proposition::condition_is(crate::kernel::StoredConditionTerm::constant(true), true);
        let written = Proposition::condition_is(
            crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                MachineIntegerType::Int32,
                CompareRelation::Equal,
                [
                    &OldMachineTerm::var(Variable(7)),
                    &OldMachineTerm::constant(0),
                ],
            ),
            true,
        );
        let lines = capture(|| {
            compare("site", &decided, &FactFree::Term(written.clone()));
            compare("site", &written, &FactFree::Term(written.clone()));
            compare("site", &written, &FactFree::Refused);
            compare("site", &written, &FactFree::Paths(2));
        });
        assert_eq!(lines.len(), 3, "{lines:#?}");
        assert!(lines[0].starts_with("differs\tsite\t"), "{lines:#?}");
        assert!(lines[1].starts_with("refused\tsite\t"), "{lines:#?}");
        assert!(lines[2].starts_with("paths:2\tsite\t"), "{lines:#?}");
    }
}
