//! A check that lowering undoes raising.
//!
//! Every proof-visible kernel proposition must satisfy `lower(raise(x)) == x`
//! (`docs/internals/raise-lower-principle.md#the-raise-lower-principle`). Setting
//! `CLICK_RAISE_LOWER=<path>` raises facts added by checked steps, including
//! `have` facts published to the enclosing proof, and focused goals. It uses
//! the canonical raiser for goal presentation
//! (`Proof::structural_proposition_candidate`: the step's fixed state, its
//! entry state and the path's recorded points). It lowers
//! that Surface form again in the same proof and appends one line saying how the
//! round trip ended. `scripts/audit.sh raise-lower` runs the corpus under it.
//!
//! This checks the canonical Surface form. The raise-lower census separately
//! measures facts that cannot be raised; a mismatch here is a raised form
//! that lowers to a different proposition.
//!
//! The audit only observes: it charges no budget, records no search note,
//! and does not change the proof or its report.

use crate::kernel::KernelProposition;

#[cfg(test)]
thread_local! {
    /// The lines a test is capturing, in place of the file sink.
    static CAPTURE: std::cell::RefCell<Option<Vec<String>>> = const { std::cell::RefCell::new(None) };
}

/// Runs `run` with the audit recording to memory, and returns its lines.
#[cfg(test)]
pub(crate) fn capture(run: impl FnOnce()) -> Vec<String> {
    CAPTURE.with(|lines| lines.replace(Some(Vec::new())));
    run();
    CAPTURE.with(|lines| lines.take()).unwrap_or_default()
}

pub(super) fn enabled() -> bool {
    #[cfg(test)]
    if CAPTURE.with(|lines| lines.borrow().is_some()) {
        return true;
    }
    crate::instrumentation::RAISE_LOWER_RECORDS.enabled()
}

thread_local! {
    /// Why the raiser gave up on a read while one fact is being raised.
    static REASONS: std::cell::RefCell<Option<std::collections::BTreeSet<String>>> =
        const { std::cell::RefCell::new(None) };
}

/// Notes why the raiser could not spell a read. Kept only while the audit
/// raises a fact ([`collecting_reasons`]); `reason` is not built otherwise.
pub(crate) fn note_reason(reason: impl FnOnce() -> String) {
    REASONS.with(|reasons| {
        if let Some(reasons) = reasons.borrow_mut().as_mut() {
            reasons.insert(reason());
        }
    });
}

/// The reason an `unlowered` record gives: every line of the lowering error,
/// joined into one field. The first line names the step and the part of the
/// raised form that does not lower; later lines carry the rest of the cause,
/// such as the condition a stated proposition's premises did not establish.
pub(crate) fn lowering_reason(message: &str) -> String {
    let lines = message
        .lines()
        .map(str::trim)
        .filter(|line| !line.is_empty())
        .collect::<Vec<_>>();
    format!("lowering: {}", lines.join(" / "))
}

/// Notes why a raise route declined, only when nothing under it explained
/// the failure: no reason noted and no innermost unspelled term kept. A
/// route's own reason then names the route without hiding a more specific
/// cause found beneath it.
pub(crate) fn note_decline(reason: impl FnOnce() -> String) {
    if UNSPELLED.with(|slot| slot.borrow().is_some()) {
        return;
    }
    REASONS.with(|reasons| {
        if let Some(reasons) = reasons.borrow_mut().as_mut()
            && reasons.is_empty()
        {
            reasons.insert(reason());
        }
    });
}

/// Runs `run` and returns the reasons the raiser noted during it.
pub(super) fn collecting_reasons<R>(run: impl FnOnce() -> R) -> (R, String) {
    let previous = REASONS.with(|reasons| reasons.replace(Some(Default::default())));
    let previous_unspelled = UNSPELLED.with(|slot| slot.take());
    let result = run();
    UNSPELLED.with(|slot| slot.replace(previous_unspelled));
    let noted = REASONS
        .with(|reasons| reasons.replace(previous))
        .unwrap_or_default();
    (result, noted.into_iter().collect::<Vec<_>>().join("; "))
}

/// Drops the reasons noted so far for the fact being raised: once the whole
/// fact raised, they came from routes it did not need, and a later lowering
/// or comparison failure has a cause of its own.
pub(super) fn discard_raising_reasons() {
    REASONS.with(|reasons| {
        if let Some(reasons) = reasons.borrow_mut().as_mut() {
            reasons.clear();
        }
    });
}

thread_local! {
    /// The innermost term the raiser failed to spell on the chain that made
    /// the fact being raised fail ([`spelling`]).
    static UNSPELLED: std::cell::RefCell<Option<String>> = const { std::cell::RefCell::new(None) };
}

/// Runs `raise`, the raiser's spelling of one term, and keeps the innermost
/// term it failed on. A spelling that succeeds discards the failures under
/// it; one that fails keeps the failure under it, or `describe`s its own term
/// when none was kept. A caller that fails after an operand failed keeps that
/// operand, even if it fails for another reason after a later alternative
/// succeeded. The reasons routes under a spelling that succeeds noted are
/// dropped the same way: they explain alternatives it did not need. Only
/// while the audit raises a fact ([`collecting_reasons`]).
pub(crate) fn spelling<T>(
    describe: impl FnOnce() -> String,
    raise: impl FnOnce() -> Option<T>,
) -> Option<T> {
    let Some(noted_before) = REASONS.with(|reasons| reasons.borrow().clone()) else {
        return raise();
    };
    // Set aside what the caller kept, so a failure under this spelling is
    // told from one before it.
    let before = UNSPELLED.with(|slot| slot.take());
    let raised = raise();
    if raised.is_some() {
        REASONS.with(|reasons| reasons.replace(Some(noted_before)));
    }
    UNSPELLED.with(|slot| {
        let mut slot = slot.borrow_mut();
        if raised.is_some() {
            // The failures under it were alternatives it did not need; what
            // the caller kept may still be the caller's cause, such as an
            // operand raised before this one.
            *slot = before;
        } else if slot.is_none() {
            *slot = Some(describe());
        }
    });
    raised
}

/// The reason for a fact the raiser produced no Surface form for: the
/// innermost term [`spelling`] kept, or the proposition itself.
pub(super) fn unspelled_reason() -> String {
    let term = UNSPELLED.with(|slot| slot.take());
    format!(
        "unspelled: {}",
        term.unwrap_or_else(|| "proposition".to_string())
    )
}

/// Notes [`unspelled_reason`] for a fact the raiser produced no Surface
/// form for, when no route noted a reason of its own: every `unraised`
/// record then says why.
pub(super) fn note_unspelled_reason() {
    REASONS.with(|reasons| {
        if let Some(reasons) = reasons.borrow_mut().as_mut()
            && reasons.is_empty()
        {
            reasons.insert(unspelled_reason());
        }
    });
}

/// `sort` and the kernel constructor `term` is built by: its `Debug` text up
/// to the first delimiter, without formatting the rest of the term.
pub(crate) fn term_head(sort: &str, term: &dyn std::fmt::Debug) -> String {
    struct Head(String);
    impl std::fmt::Write for Head {
        fn write_str(&mut self, text: &str) -> std::fmt::Result {
            for character in text.chars() {
                if matches!(character, '(' | '{' | ' ' | ',' | ')' | '}') || self.0.len() >= 48 {
                    return Err(std::fmt::Error);
                }
                self.0.push(character);
            }
            Ok(())
        }
    }
    let mut head = Head(String::new());
    let _ = std::fmt::write(&mut head, format_args!("{term:?}"));
    format!("{sort} {}", head.0)
}

/// How one round trip ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum RoundTrip {
    /// The raised form lowered back to the same proposition, up to bound names.
    Same,
    /// It lowered to the same condition with its truth written another way,
    /// such as `a < b` held false for `a >= b` over the same operands: a
    /// normalization, not the same proposition. Any other difference, even
    /// between equivalent comparisons, is [`RoundTrip::Differs`].
    Polarity,
    /// It lowered to a different proposition.
    Differs,
    /// The raised form did not lower.
    Unlowered,
    /// The raiser produced no Surface form.
    Unraised,
    /// The proof state has no fixed state to raise at (a pure theorem).
    NoState,
}

impl RoundTrip {
    fn tag(self) -> &'static str {
        match self {
            Self::Same => "same",
            Self::Polarity => "polarity",
            Self::Differs => "differs",
            Self::Unlowered => "unlowered",
            Self::Unraised => "unraised",
            Self::NoState => "no-state",
        }
    }
}

/// Classifies the lowering of a raised form against the original proposition.
pub(super) fn classify(original: &KernelProposition, lowered: &KernelProposition) -> RoundTrip {
    if crate::kernel::fact_stability::same_up_to_binders(original, lowered) {
        RoundTrip::Same
    } else if super::condition_polarity_equivalent(lowered, original)
        && super::differs_only_in_polarity(lowered, original)
    {
        RoundTrip::Polarity
    } else {
        RoundTrip::Differs
    }
}

/// Whether the lowered form is one condition fact with the original: the
/// same proposition, or one every availability path accepts for it
/// ([`condition_polarity_equivalent`](super::condition_polarity_equivalent)).
/// Wider than [`RoundTrip::Same`] and [`RoundTrip::Polarity`], which report
/// representation changes.
pub(super) fn denotes_same_fact(original: &KernelProposition, lowered: &KernelProposition) -> bool {
    crate::kernel::fact_stability::same_up_to_binders(original, lowered)
        || super::condition_polarity_equivalent(lowered, original)
}

/// Appends one audit line: the outcome, the role (`fact` or `goal`), the
/// census kind, the claim, the tactic, the origin (`written` or `smart`),
/// the original proposition's diagnostic rendering, the raised form, for
/// `differs` the lowered proposition's rendering, the container, the reasons
/// the raiser noted for reads it could not spell, and the claim as messages
/// print it (`identity (in owner)`), then the definedness obligations the
/// raised form owes where it is stated, `; `-separated. The claim column holds the bare
/// identity, which `--claim` selects and a shell command can carry unquoted.
#[allow(clippy::too_many_arguments)]
pub(super) fn record(
    outcome: RoundTrip,
    role: &str,
    kind: &str,
    claim: &crate::surface::ClaimId,
    tactic: &str,
    original: &str,
    raised: &str,
    lowered: &str,
    reasons: &str,
    owes: &str,
) {
    if !enabled() {
        return;
    }
    crate::instrumentation::RAISE_LOWER_RECORDS.count_checked();
    // A rendered term is capped; the reasons and owed conditions are kept
    // whole, since a cause or condition cut short no longer says what failed.
    let flatten = |text: &str| text.replace(['\n', '\t'], " ");
    let field = |text: &str| -> String { flatten(text).chars().take(300).collect() };
    let origin = if crate::instrumentation::smart_tactic_active() {
        "smart"
    } else {
        "written"
    };
    // The last field is the verifier thread's name, which names the proof
    // container under `click audit` and the mdtest harness.
    let line = format!(
        "{}\t{role}\t{kind}\t{}\t{tactic}\t{origin}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\n",
        outcome.tag(),
        claim.as_str(),
        field(original),
        field(raised),
        field(lowered),
        std::thread::current().name().unwrap_or(""),
        flatten(reasons),
        field(claim.printed()),
        flatten(owes),
    );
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
    crate::instrumentation::RAISE_LOWER_RECORDS.write(&line);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::{CompareRelation, MachineIntegerType, OldMachineTerm, Variable};
    use crate::surface::tests::raw_machine_comparison;

    fn compare(relation: CompareRelation, value: bool) -> KernelProposition {
        KernelProposition::condition_is(
            raw_machine_comparison(
                MachineIntegerType::Int32,
                relation,
                &OldMachineTerm::var(Variable(7)),
                &OldMachineTerm::constant(10),
            ),
            value,
        )
    }

    /// A flip of how one condition's truth is written is `polarity`; a
    /// different condition is `differs`, and both still denote one fact
    /// only when they are.
    #[test]
    fn only_a_rewritten_truth_over_the_same_operands_is_polarity() {
        let below = compare(CompareRelation::LessThan, true);
        for flipped in [
            compare(CompareRelation::GreaterEqual, false),
            KernelProposition::Not(Box::new(compare(CompareRelation::GreaterEqual, true))),
        ] {
            assert_eq!(classify(&below, &flipped), RoundTrip::Polarity);
            assert!(denotes_same_fact(&below, &flipped));
        }
        let other = compare(CompareRelation::LessEqual, true);
        assert_eq!(classify(&below, &other), RoundTrip::Differs);
        assert!(!denotes_same_fact(&below, &other));
    }

    /// A declining route's reason is the record's reason only when nothing
    /// beneath it explained the failure: an earlier reason or an innermost
    /// unspelled term takes precedence, and outside collection nothing is
    /// built.
    #[test]
    fn a_route_decline_yields_to_a_more_specific_cause() {
        note_decline(|| unreachable!("no fact is being raised"));
        let ((), reasons) = collecting_reasons(|| {
            note_decline(|| "route: declined".to_string());
            note_decline(|| "outer route: declined".to_string());
        });
        assert_eq!(reasons, "route: declined");
        let ((), reasons) = collecting_reasons(|| {
            note_reason(|| "point read: its version point has no name".to_string());
            note_decline(|| unreachable!("a reason was already noted"));
        });
        assert_eq!(reasons, "point read: its version point has no name");
        let ((), reasons) = collecting_reasons(|| {
            spelling(|| "term ArrayReference".to_string(), || None::<()>);
            note_decline(|| unreachable!("an unspelled term was kept"));
            note_unspelled_reason();
        });
        assert_eq!(reasons, "unspelled: term ArrayReference");
    }

    /// Reasons are kept only while a fact is being raised, once each, and
    /// reach the record as its eleventh field.
    #[test]
    fn a_raise_reason_is_recorded_once_and_only_while_collecting() {
        note_reason(|| unreachable!("no fact is being raised"));
        let ((), reasons) = collecting_reasons(|| {
            note_reason(|| "point read: its version point has no name".to_string());
            note_reason(|| "point read: its version point has no name".to_string());
            note_reason(|| "a second reason".to_string());
        });
        assert_eq!(
            reasons,
            "a second reason; point read: its version point has no name"
        );
        let lines = capture(|| {
            record(
                RoundTrip::Unraised,
                "fact",
                "condition",
                crate::surface::ClaimId::test("4:1"),
                "step",
                "x == y",
                "",
                "",
                &reasons,
                "to_integer(x) <= 255",
            );
        });
        assert_eq!(lines.len(), 1);
        let fields = lines[0].trim_end().split('\t').collect::<Vec<_>>();
        assert_eq!(fields.get(3), Some(&"4:1"));
        assert_eq!(fields.get(10), Some(&reasons.as_str()));
        // Then the claim as messages print it, and what the raised form owes.
        assert_eq!(fields.get(11), Some(&"4:1"));
        assert_eq!(fields.get(12), Some(&"to_integer(x) <= 255"));
    }

    /// A lowering error's later lines and a long cause reach the record
    /// whole, while a rendered term stays capped.
    #[test]
    fn a_long_lowering_reason_is_recorded_whole() {
        let cause = format!(
            "the proposition `{}`: it denotes a value",
            "x + ".repeat(100)
        );
        let reason = lowering_reason(&format!(
            "`4:1 (in f)` proof step 0: {cause}\n  not established: defined(x + x)\n"
        ));
        assert_eq!(
            reason,
            format!(
                "lowering: `4:1 (in f)` proof step 0: {cause} / not established: defined(x + x)"
            )
        );
        let long_fact = "y".repeat(400);
        let lines = capture(|| {
            record(
                RoundTrip::Unlowered,
                "fact",
                "condition",
                crate::surface::ClaimId::test("4:1"),
                "step",
                &long_fact,
                "",
                "",
                &reason,
                "",
            );
        });
        let fields = lines[0].trim_end().split('\t').collect::<Vec<_>>();
        assert_eq!(fields.get(6).map(|fact| fact.len()), Some(300));
        assert_eq!(fields.get(10), Some(&reason.as_str()));
    }

    #[test]
    fn a_match_arm_binder_is_reported_by_its_name() {
        let c = "struct cell { int v; };\nvoid touch(struct cell *p) { }\n";
        let source = r#"verifying "anchor.c";
spec enum Tree { Leaf, Node(Tree) }
resource boxed(p: struct cell*) { field model: Tree; owns p->v; }

void touch(struct cell* p) {
    owns b: boxed(p);
    ensures b.model == old(b.model);
} by {
    match b.model {
        Tree::Leaf => { step_until(function.exit); close(); },
        Tree::Node(sub) => {
            have b.model == Tree::Node(sub);
            step_until(function.exit);
            close();
        },
    }
}
"#;
        let lines = capture(|| {
            crate::surface::verify_c_sources(source, &[("anchor.c", c)]).unwrap();
        });
        // The fact column renders the arm's payload by its binder, as the
        // raised form spells it, never as a report-local placeholder.
        let fact = lines
            .iter()
            .find(|line| line.contains("\thave\t") && line.contains("Tree::Node("))
            .unwrap_or_else(|| panic!("{lines:#?}"));
        assert_eq!(
            fact.split('\t').nth(6),
            Some("b.model == Tree::Node(sub)"),
            "{fact}"
        );
        assert!(
            lines.iter().all(|line| !line.contains("<unnamed")),
            "{lines:#?}"
        );
    }

    #[test]
    fn an_execution_theorem_reports_its_returned_value_as_result() {
        let source = r#"contract int32 Raw(int32 x) { ensures result == x; }
contract int32 Target(int32 x) { ensures result == x; }
theorem lift(callback: int32 (*)(int32)) executes callback(int32 x) {
    requires Raw(callback);
    ensures Target(callback) by { step(Raw); have result == x; close(); }
}
"#;
        let lines = capture(|| {
            crate::surface::verify_c_sources(source, &[]).unwrap();
        });
        // After the callback returns, its retained value raises as
        // `result`, which lowers back to that same value.
        assert!(
            lines.iter().any(|line| line.starts_with("same\t")
                && line.contains("\thave\t")
                && line.split('\t').nth(6) == Some("result == x")),
            "{lines:#?}"
        );
    }

    /// A function returning `(uint8) b` for a Boolean parameter `b` names
    /// `b` by the parameter, not `result`: `result` is the converted word.
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.6s in the parallel gate"]
    fn a_converted_boolean_parameter_is_not_spelled_as_result() {
        let c = "#include <stdbool.h>\nunsigned char bool_to_u8(bool b) { return b; }\n";
        let source = r#"verifying "anchor.c";
uint8 bool_to_u8(bool b) {
    ensures b implies result == 1u8;
    ensures not b implies result == 0u8;
}
"#;
        let lines = capture(|| {
            crate::surface::verify_c_sources(source, &[("anchor.c", c)]).unwrap();
        });
        assert!(
            lines
                .iter()
                .all(|line| !line.starts_with("unlowered\t") && !line.contains("result == true")),
            "{lines:#?}"
        );
    }

    /// A guarded conditional over 64-bit words raises with its guard and its
    /// literal arm as written, and lowers back to the same fact: the arm's
    /// shift is owed only under the guard.
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.6s in the parallel gate"]
    fn a_guarded_64_bit_conditional_round_trips() {
        let source = r#"function shifted_or_zero(a: uint64, d: uint64) -> uint64 {
    if d < 64u64 { a << d } else { 0u64 }
}
theorem unfolded(a: uint64, d: uint64) {
    ensures shifted_or_zero(a, d) == shifted_or_zero(a, d) by {
        reveal(shifted_or_zero(a, d));
        have shifted_or_zero(a, d) == (if d < 64u64 { a << d } else { 0u64 }) by close();
        close();
    }
}
"#;
        let lines = capture(|| {
            crate::surface::verify_c_sources(source, &[]).unwrap();
        });
        assert!(
            lines.iter().any(|line| line.starts_with("same\t")
                && line
                    .split('\t')
                    .nth(6)
                    .is_some_and(|fact| fact.contains("if "))),
            "{lines:#?}"
        );
        assert!(
            lines.iter().all(|line| !line.starts_with("unlowered\t")),
            "{lines:#?}"
        );
    }

    /// Right after `step(Raw)` runs the callback to its return, before any
    /// tactic focuses that outcome, the step's fact about the returned value
    /// raises as `result` and lowers back to it in the step's own context.
    #[test]
    fn a_step_fact_reports_the_unfocused_returned_value_as_result() {
        let source = r#"contract int32 Raw(int32 x) { ensures result == x; }
contract int32 Target(int32 x) { ensures result == x; }
theorem lift(callback: int32 (*)(int32)) executes callback(int32 x) {
    requires Raw(callback);
    ensures Target(callback) by { step(Raw); close(); }
}
"#;
        let lines = capture(|| {
            crate::surface::verify_c_sources(source, &[]).unwrap();
        });
        let step_lines = lines
            .iter()
            .filter(|line| line.split('\t').nth(4) == Some("step"))
            .collect::<Vec<_>>();
        assert!(
            step_lines
                .iter()
                .any(|line| line.starts_with("same\t") && line.contains("result")),
            "{lines:#?}"
        );
        assert!(
            step_lines
                .iter()
                .all(|line| !line.starts_with("unraised\t") && !line.starts_with("unlowered\t")),
            "{lines:#?}"
        );
    }

    #[test]
    fn closed_integer_and_algebraic_conditionals_round_trip() {
        let c = r#"int32 int_if(int32 x) { return x; }
int32 alg_if(int32 x) { return x; }
"#;
        let source = r#"verifying "anchor.c";
spec enum Choice { Left, Right }

int32 int_if(int32 x) {
    ensures forall (n: Integer) {
        ((if 1 < 2 { n } else { 7 }) : Integer) <= n
    };
} by { step_until(function.exit); intro() { close(); } }

int32 alg_if(int32 x) {
    ensures forall (n: Integer) {
        (if 1 == 2 { Choice::Left } else { Choice::Right }) == Choice::Right
    };
} by { step_until(function.exit); intro() { close(); } }
"#;
        let lines = capture(|| {
            crate::surface::verify_c_sources(source, &[("anchor.c", c)]).unwrap();
        });
        for claim in [
            "((if 1 < 2 { n } else { 7 }) : Integer) <= n",
            "(if 1 == 2 { Choice::Left } else { Choice::Right }) == Choice::Right",
        ] {
            let claim = crate::surface::claim_labels::claim(source, &[("anchor.c", c)], claim);
            let marker = format!("\t{claim}\tintro()\twritten\t");
            assert!(
                lines.iter().any(|line| line.starts_with("same\tgoal\t")
                    && line.contains(&marker)
                    && line.contains("if ")),
                "{lines:#?}"
            );
        }
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.8s in the parallel gate"]
    fn indexed_field_view_read_definedness_round_trips_at_entry() {
        for index_type in ["int32", "uint64"] {
            let c = format!(
                r#"
struct Input {{ const uint8 *data; }};
struct Options {{ uint64 flags; }};
int32 probe(const struct Input *src, {index_type} n, {index_type} k, struct Options options) {{
    int32 result = n != 0;
    return result;
}}
"#
            );
            let zero = if index_type == "uint64" { "0u64" } else { "0" };
            let source = format!(
                r#"
verifying "indexed_view.c";
int32 probe(const struct Input* src, {index_type} n, {index_type} k, struct Options options) {{
    views src->data;
    views src->data[0..n];
    requires {zero} <= k;
    requires k < n;
    ensures result >= 0;
}} by {{
    step();
    have at(function.entry, forall (i: {index_type}) {{
        {zero} <= i and i < n implies defined(load<uint8>(src->data + i))
    }}) by {{ close(); }}
    have at(function.entry, defined(load<uint8>(src->data + k))) by {{
        instantiate(at(function.entry, forall (i: {index_type}) {{
            {zero} <= i and i < n implies defined(load<uint8>(src->data + i))
        }}), k);
        close();
    }}
    step();
}}
"#
            );
            let lines = capture(|| {
                crate::surface::verify_c_sources(&source, &[("indexed_view.c", &c)]).unwrap();
            });
            let probe = crate::surface::claim_labels::claim(
                &source,
                &[("indexed_view.c", &c)],
                "have at(function.entry, defined(load<uint8>(src->data + k)))",
            );
            let published = lines.iter().filter(|line| {
                line.starts_with(&format!(
                    "same\tfact\tforall/implies/MemoryReadDefined\t{probe}\thave\t",
                )) && line.split('\t').nth(7).is_some_and(|raised| {
                    raised.contains("forall (") && raised.contains("at(function.entry,")
                })
            });
            assert_eq!(published.count(), 1, "{index_type}: {lines:#?}");
            for kind in ["implies/MemoryReadDefined", "MemoryReadDefined"] {
                let prefix = format!("same\tfact\t{kind}\t{probe}\tinstantiate\t");
                assert!(
                    lines.iter().any(|line| line.starts_with(&prefix)
                        && line
                            .split('\t')
                            .nth(7)
                            .is_some_and(|raised| raised.contains("at(function.entry,"))),
                    "{index_type}: missing {kind} round trip in {lines:#?}"
                );
            }
        }
    }

    #[test]
    fn a_round_trip_is_classified_by_the_proposition_it_lowers_to() {
        let less = compare(CompareRelation::LessThan, true);
        assert_eq!(classify(&less, &less), RoundTrip::Same);
        assert_eq!(
            classify(&less, &compare(CompareRelation::Equal, true)),
            RoundTrip::Differs
        );
    }

    #[test]
    fn a_round_trip_preserves_the_connective_even_with_identical_operands() {
        use KernelProposition::{And, Or};
        let lower = Box::new(compare(CompareRelation::LessThan, true));
        let upper = Box::new(compare(CompareRelation::Equal, true));
        let original = And(lower.clone(), upper.clone());
        assert_eq!(classify(&original, &Or(lower, upper)), RoundTrip::Differs);
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.6s in the parallel gate"]
    fn retained_machine_folds_round_trip_with_fresh_binders() {
        let c = "int32 projection(int32 seed) { return seed; }
                 int32 short_sum(int32 seed) { return seed; }";
        let source = r#"verifying "folds.c";

int32 projection(int32 seed) {
    ensures forall (unused: Integer) {
        (1..4).fold(seed, |acc: int32, k: int32| -> int32 { acc }) == seed
    };
} by { step_until(function.exit); intro() { close(); } }

int32 short_sum(int32 seed) {
    ensures forall (unused: Integer) {
        (1..3).fold(5, |acc: int32, k: int32| -> int32 { acc + k }) == 8
    };
} by { step_until(function.exit); intro() { close(); } }
"#;
        let lines = capture(|| {
            crate::surface::verify_c_sources(source, &[("folds.c", c)]).unwrap();
        });
        for claim in ["(1..4).fold(seed", "(1..3).fold(5"] {
            let claim = crate::surface::claim_labels::claim(source, &[("folds.c", c)], claim);
            let marker = format!("\t{claim}\tintro()\twritten\t");
            assert!(
                lines.iter().any(|line| line.starts_with("same\tgoal\t")
                    && line.contains(&marker)
                    && line.contains(".fold(")),
                "{claim}: {lines:#?}"
            );
        }
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.6s in the parallel gate"]
    fn native_equalities_over_retained_folds_raise_as_integer_observations() {
        let text = include_str!("../../../mdtests/pure_short_int32_range_folds_keep_structure.md");
        let fixture = crate::cli::parse_mdtest(
            std::path::Path::new("pure_short_int32_range_folds_keep_structure.md"),
            text,
        )
        .unwrap();
        let source = fixture.click_source.as_deref().unwrap();
        let lines = capture(|| {
            crate::surface::verify_c_sources(source, &[]).unwrap();
        });
        for claim in [
            "ensures to_integer(total + 1) == 9 by {",
            "ensures to_integer(total) == to_integer(seed + 1) by {",
        ] {
            let claim = &crate::surface::claim_labels::claim(source, &[], claim);
            let prefix = format!("same\tgoal\tcondition:Compare(int32 ==)\t{claim}\thave\t");
            assert!(
                lines.iter().any(|line| line.starts_with(&prefix)
                    && line.split('\t').nth(7).is_some_and(|raised| {
                        raised.contains("to_integer(") && raised.contains(".fold(")
                    })),
                "{claim}: {lines:#?}"
            );
            let selected_claim = claim.to_string();
            let expanded =
                crate::surface::expand_c_claim_source_by_label(source, &[], &selected_claim)
                    .unwrap_or_else(|error| panic!("{}", error.report()));
            assert!(!expanded.contains("normalize("), "{expanded}");
            crate::surface::without_proof_search_for_claim(
                &crate::surface::claim_labels::claim_after_expansion(
                    source,
                    &expanded,
                    &[],
                    &selected_claim,
                ),
                || crate::surface::verify_c_sources(&expanded, &[]).map_err(|error| error.report()),
            )
            .unwrap_or_else(|error| panic!("{claim}\n{error}\n{expanded}"));
        }
    }

    /// A pointer a pure function returns raises as that call, and a read
    /// through it as a typed read through the call; a pointer argument of a
    /// Click call with no proof name raises as the pointer itself; and a
    /// constant byte span that is not a whole number of words raises over a
    /// byte view.
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 3.4s in the parallel gate"]
    fn pure_call_pointers_pointer_arguments_and_byte_spans_round_trip() {
        for (name, text, original) in [
            (
                "resource_child_pure_arguments.md",
                include_str!("../../../mdtests/resource_child_pure_arguments.md"),
                "model_pointer(Address::At(p)) == p",
            ),
            (
                "resource_child_pure_arguments_recursive.md",
                include_str!("../../../mdtests/resource_child_pure_arguments_recursive.md"),
                "old(*root_pointer(Tree::Leaf(left, 2))) == 2",
            ),
            (
                "const_pointer_parameter_fact_survives_a_step.md",
                include_str!("../../../mdtests/const_pointer_parameter_fact_survives_a_step.md"),
                "same(p, p) == 1",
            ),
            (
                "an_ordinary_exit_produces_a_composite_whose_body_facts_hold.md",
                include_str!(
                    "../../../mdtests/an_ordinary_exit_produces_a_composite_whose_body_facts_hold.md"
                ),
                "viewable(p[0..6])",
            ),
        ] {
            let lines = round_trips(name, text);
            assert!(
                lines.contains(&("same".to_string(), original.to_string())),
                "{name}: {original}: {lines:#?}"
            );
            assert!(
                !lines
                    .iter()
                    .any(|(outcome, line)| line == original && outcome != "same"),
                "{name}: {original}: {lines:#?}"
            );
        }
    }

    #[test]
    fn a_viewable_range_retains_a_pure_pointer_call_as_its_base() {
        let records = round_trip_records(
            "resource_child_pure_arguments_write_footprint.md",
            include_str!("../../../mdtests/resource_child_pure_arguments_write_footprint.md"),
        );
        let ranges = records
            .iter()
            .filter(|fields| fields[2] == "MemoryLoadable" && fields[6].contains("model_pointer("))
            .collect::<Vec<_>>();
        assert_eq!(ranges.len(), 3, "{ranges:#?}");
        assert!(
            ranges
                .iter()
                .all(|fields| fields[0] == "same" && fields[7].contains("model_pointer(")),
            "{ranges:#?}"
        );
    }

    #[test]
    fn a_typed_array_argument_keeps_the_raw_pointer_read() {
        let records = round_trip_records(
            "typed_call_raw_pointer_load.md",
            r#"
```c filename=word.c
struct cell { unsigned long word; };
void inspect(struct cell *slot) {}
```
```click
verifying "word.c";

function present(p: int32*) -> int32 {
    if p == 0 { 0 } else { 1 }
}

void inspect(struct cell *slot) {
    owns slot->word;
    requires present(load<Pointer>(slot) as (int32*)) == 1;
    ensures true;
} by {
    have present(load<Pointer>(slot) as (int32*)) == 1 by close();
    step_until(function.exit);
    close();
}
```
"#,
        );
        assert!(
            records.iter().any(|row| {
                row[0] == "same"
                    && row[7].starts_with("present(")
                    && row[7].contains("load<Pointer>(slot)")
                    && row[7].contains("as (int32 *)")
            }),
            "{records:#?}"
        );
    }

    #[test]
    fn a_typed_array_argument_replays_a_historical_raw_pointer_read() {
        let sources = [(
            "word.c",
            "struct cell { unsigned long word; };\n\
             void inspect(struct cell *slot, struct cell *replacement) { slot = replacement; }",
        )];
        let source = r#"
verifying "word.c";

function present(p: int32*) -> int32 {
    if p == 0 { 0 } else { 1 }
}

void inspect(struct cell *slot, struct cell *replacement) {
    owns slot->word;
    requires present(load<Pointer>(slot) as (int32*)) == 1;
    ensures true;
} by {
    step();
    have present((let saved_pointer: Pointer = load<Pointer>(old(slot)); saved_pointer as (int32*))) == 1 by close();
    step_until(function.exit);
    close();
}
"#;
        let records = capture(|| {
            crate::surface::verify_c_sources(source, &sources).unwrap();
        });
        let comparison = records
            .iter()
            .map(|line| line.split('\t').collect::<Vec<_>>())
            .find(|row| row[6] == "present(*old(slot)) == 1")
            .unwrap_or_else(|| panic!("{records:#?}"));
        assert_eq!(comparison[0], "same", "{comparison:?}");
        assert!(comparison[7].contains("let saved_pointer: Pointer"));
        let replay = source.replace(
            "present((let saved_pointer: Pointer = load<Pointer>(old(slot)); saved_pointer as (int32*))) == 1",
            comparison[7],
        );
        crate::surface::verify_c_sources(&replay, &sources).unwrap();
    }

    #[test]
    fn arithmetic_over_a_pointer_distance_keeps_its_source_operands() {
        let rows = round_trip_records(
            "arithmetic_on_a_pointer_difference_is_integer_arithmetic.md",
            include_str!(
                "../../../mdtests/arithmetic_on_a_pointer_difference_is_integer_arithmetic.md"
            ),
        );
        let distance = rows
            .iter()
            .filter(|row| row[6].contains("e - p"))
            .collect::<Vec<_>>();
        assert!(!distance.is_empty(), "{rows:#?}");
        assert!(
            distance
                .iter()
                .all(|row| row[0] == "same" && row[7].contains("e - p")),
            "{distance:#?}"
        );
    }

    /// A read through a pointer a call returned raises as a read through
    /// that call's result, at the read's own state, whether at the result
    /// or displaced from it.
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.7s in the parallel gate"]
    fn reads_through_a_call_result_round_trip() {
        for (name, text, original) in [
            (
                "a_call_result_is_spelled_by_its_call.md",
                include_str!("../../../mdtests/a_call_result_is_spelled_by_its_call.md"),
                "old(*statement(0).call(make, 0).result) == 7",
            ),
            (
                "undeclared_aggregate_call_has_a_separate_copy.md",
                include_str!("../../../mdtests/undeclared_aggregate_call_has_a_separate_copy.md"),
                "old(*&statement(0).call(make_pair, 0).result[4]) == 4",
            ),
        ] {
            let lines = round_trips(name, text);
            assert!(
                lines.contains(&("same".to_string(), original.to_string())),
                "{name}: {original}: {lines:#?}"
            );
        }
    }

    /// A pointer a call returned, read as an integer, raises as the call's
    /// result under the cast, `statement(0).call(f, 0).result as uint64`.
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.6s in the parallel gate"]
    fn a_call_result_pointer_read_as_an_integer_round_trips() {
        let original = "statement(0).call(as_long, 0).result as uint64 == raw as uint64";
        let lines = round_trips(
            "a_returned_pointer_designates_its_declared_type.md",
            include_str!("../../../mdtests/a_returned_pointer_designates_its_declared_type.md"),
        );
        assert!(
            lines.contains(&("same".to_string(), original.to_string())),
            "{original}: {lines:#?}"
        );
    }

    #[test]
    fn a_read_through_a_packed_call_result_names_the_saved_word() {
        let lines = raised_round_trips(
            "a_cast_contract_crosses_a_call_with_an_explicit_postcondition.md",
            include_str!(
                "../../../mdtests/a_cast_contract_crosses_a_call_with_an_explicit_postcondition.md"
            ),
        );
        let read = "load<int32>(at(statement(0).exit, ((copied & 18446744073709551614u64) as Pointer))) == p->value";
        assert!(
            lines.contains(&("same".to_string(), read.to_string())),
            "{lines:#?}"
        );
    }

    #[test]
    fn a_call_names_its_new_pointer_model_field() {
        let records = round_trip_records(
            "a_call_names_a_minted_pointer_field.md",
            include_str!("../../../mdtests/a_call_names_a_minted_pointer_field.md"),
        );
        assert!(
            records.iter().any(|fields| fields[4] == "step"
                && fields[0] == "same"
                && fields[7] == "held.link == p"),
            "{records:#?}"
        );
    }

    #[test]
    fn the_first_field_of_a_proof_binder_uses_its_member_address() {
        let lines = raised_round_trips(
            "egraph_resource_pointer_load_alias.md",
            include_str!("../../../mdtests/egraph_resource_pointer_load_alias.md"),
        );
        let equality = "&(p->next) == &(id->next)";
        assert!(
            lines.contains(&("same".to_string(), equality.to_string())),
            "{lines:#?}"
        );
    }

    #[test]
    fn an_initialized_range_keeps_its_signed_bound_comparison() {
        let records = round_trip_records(
            "an_extern_allocator_states_a_bounded_64_bit_size_as_int32.md",
            include_str!(
                "../../../mdtests/an_extern_allocator_states_a_bounded_64_bit_size_as_int32.md"
            ),
        );
        assert!(
            records
                .iter()
                .any(|row| row[2] == "forall/implies/MemoryReadDefined" && row[4] == "step"),
            "{records:#?}"
        );
        assert!(records.iter().all(|row| row[0] == "same"), "{records:#?}");
    }

    #[test]
    fn a_call_reads_through_a_forward_declared_record_pointer() {
        let records = round_trip_records(
            "forward_declared_record_pointer.md",
            r#"
```c filename=flag.c
struct node { int value; unsigned long word; };
unsigned long flag(struct node *node) { return node->word & 1; }
```
```c filename=inspect.c
struct node;
unsigned long flag(struct node *node);
unsigned long inspect(struct node *node) { return flag(node); }
```
```click
verifying "flag.c";
verifying "inspect.c";
uint64 flag(struct node* node) {
    views node->word;
    ensures result == (node->word & 1u64);
}
uint64 inspect(struct node* node) {
    views node->word;
    ensures result == (node->word & 1u64);
}
```
```expect
pass
```
"#,
        );
        let fact = records
            .iter()
            .find(|row| row[4] == "step" && row[6].contains("call(flag, 0).result"));
        let fact = fact.unwrap_or_else(|| panic!("{records:#?}"));
        assert_eq!(fact[0], "same", "{fact:#?}");
        assert!(fact[7].contains("byte_offset(node, 8)"), "{fact:#?}");
    }

    /// A checked read of a caller's struct field the path leaves unchanged
    /// reads the cell at its function-entry version; it raises as the field
    /// read at entry.
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 1.6s in the parallel gate"]
    fn an_entry_version_field_read_round_trips() {
        let lines = round_trips(
            "arena_prefix_free_reads_region_arena.md",
            include_str!("../../../mdtests/arena_prefix_free_reads_region_arena.md"),
        );
        for original in ["old(region->start) == s", "old(region->end) == e"] {
            assert!(
                lines.contains(&("same".to_string(), original.to_string())),
                "{original}: {lines:#?}"
            );
        }
    }

    #[test]
    fn a_rewritten_word_through_a_loaded_address_keeps_its_version() {
        let records = round_trip_records(
            "a_parent_word_frames_across_a_child_store_in_a_loop.md",
            include_str!("../../../mdtests/a_parent_word_frames_across_a_child_store_in_a_loop.md"),
        );
        let comparison = records.iter().find(|row| {
            row[1] == "goal"
                && row[2] == "condition:Compare(int64 ==)"
                && row[4] == "rewrite"
                && row[6].starts_with("gparent->rb_left->__rb_parent_color == ")
        });
        let comparison = comparison.unwrap_or_else(|| panic!("{records:#?}"));
        assert_eq!(comparison[0], "same", "{comparison:#?}");
        assert!(
            comparison[7].starts_with("exact(load<int64>(gparent->rb_left)) == "),
            "{comparison:#?}"
        );
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.52s in a debug build"]
    fn a_tactic_instance_round_trips_at_the_next_statement_entry() {
        let records = round_trip_records(
            "tactic_instance_at_statement_entry.md",
            include_str!("../../../mdtests/tactic_instance_at_statement_entry.md"),
        );
        assert!(
            records.iter().any(|row| {
                row[2] == "ResourceContains"
                    && row[7] == "contains(at(statement(0).entry, b), region(0).footprint)"
            }),
            "{records:#?}"
        );
        assert!(records.iter().all(|row| row[0] == "same"), "{records:#?}");
    }

    #[test]
    fn boolean_field_round_trips_its_entry_and_exit_reads() {
        let lines = round_trips(
            "caller_boolean_field_keeps_the_entry_read.md",
            include_str!("../../../mdtests/caller_boolean_field_keeps_the_entry_read.md"),
        );
        for original in [
            "(old(p->enabled) != 0) as int32 >= 0",
            "(old(p->enabled) != 0) as int32 <= 1",
            "old(p->enabled) != 0 == p->enabled != 0",
        ] {
            assert!(
                lines.contains(&("same".to_owned(), original.to_owned())),
                "{original}: {lines:#?}"
            );
        }
        assert!(
            lines.iter().all(|(status, _)| status == "same"),
            "{lines:#?}"
        );
    }

    /// A fact whose fold or match arm binds other variables than the fact
    /// it raises from, a contract's fold re-lowered in a proof or an
    /// unfolded definition's arms, is the same term up to those binders.
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 7.3s alone in a debug build"]
    fn fold_and_match_arm_binders_round_trip_up_to_their_variables() {
        for (name, text) in [
            (
                "integer_sum_range_fold.md",
                include_str!("../../../mdtests/integer_sum_range_fold.md"),
            ),
            (
                "stdlib_list_length_rejects_successor.md",
                include_str!("../../../mdtests/stdlib_list_length_rejects_successor.md"),
            ),
        ] {
            let fixture = crate::cli::parse_mdtest(std::path::Path::new(name), text).unwrap();
            let sources = fixture
                .c_sources
                .iter()
                .map(|(name, source)| (name.as_str(), source.as_str()))
                .collect::<Vec<_>>();
            let lines = capture(|| {
                let _ = crate::surface::verify_c_sources(
                    fixture.click_source.as_deref().unwrap(),
                    &sources,
                );
            });
            let rows = lines
                .iter()
                .map(|line| line.split('\t').collect::<Vec<_>>())
                .filter(|fields| fields[7].contains(".fold(") || fields[7].contains("match "))
                .collect::<Vec<_>>();
            assert!(!rows.is_empty(), "{name}: {lines:#?}");
            assert!(
                rows.iter().all(|fields| fields[0] == "same"),
                "{name}: {rows:#?}"
            );
        }
    }
    /// A match arm raises with the binder names written on it, and a binder
    /// whose name a parameter already spells takes a fresh one; both forms
    /// lower back to the fact.
    #[test]
    fn a_match_arm_raises_with_its_written_binder_names() {
        let fixture = crate::cli::parse_mdtest(
            std::path::Path::new("a_match_arm_raises_with_its_written_binder_names.md"),
            include_str!("../../../mdtests/a_match_arm_raises_with_its_written_binder_names.md"),
        )
        .unwrap();
        let source = fixture.click_source.as_deref().unwrap();
        let lines = capture(|| {
            crate::surface::verify_c_sources(source, &[]).unwrap();
        });
        let raised = |owner: &str| {
            let owner = format!("(in {owner})");
            lines
                .iter()
                .map(|line| line.split('\t').collect::<Vec<_>>())
                .filter(|fields| fields[11].ends_with(&owner) && fields[7].contains("match shape"))
                .map(|fields| (fields[0].to_string(), fields[7].to_string()))
                .collect::<Vec<_>>()
        };
        let written = raised("width_from_match");
        assert!(
            !written.is_empty()
                && written.iter().all(|(outcome, raised)| outcome == "same"
                    && raised.contains("Shape::Pair(left, right) => right")),
            "{written:#?}"
        );
        let shadowed = raised("shadowed");
        assert!(
            !shadowed.is_empty()
                && shadowed.iter().all(|(outcome, raised)| outcome == "same"
                    && !raised.contains("Pair(left,")
                    && raised.contains(", right) => right")),
            "{shadowed:#?}"
        );
    }

    /// A quantifier raises with the name it was written with, `forall (k:
    /// int32)`, rather than a generated `binder(N)`, when nothing its body
    /// names is spelled `k`; the named form still lowers back to the fact.
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 3.4s in the parallel gate"]
    fn a_quantifier_raises_with_its_written_binder_name() {
        let fixture = crate::cli::parse_mdtest(
            std::path::Path::new("call_step_retains_old_array_bound.md"),
            include_str!("../../../mdtests/call_step_retains_old_array_bound.md"),
        )
        .unwrap();
        let sources = fixture
            .c_sources
            .iter()
            .map(|(name, source)| (name.as_str(), source.as_str()))
            .collect::<Vec<_>>();
        let lines = capture(|| {
            let _ = crate::surface::verify_c_sources(
                fixture.click_source.as_deref().unwrap(),
                &sources,
            );
        });
        let raised = lines
            .iter()
            .map(|line| line.split('\t').collect::<Vec<_>>())
            .filter(|fields| fields[7].contains("forall ("))
            .collect::<Vec<_>>();
        assert!(
            raised.iter().any(|fields| fields[0] == "same"
                && fields[7].starts_with("forall (k: int32) { 0 <= k and k < n")),
            "{lines:#?}"
        );
        assert!(
            raised
                .iter()
                .all(|fields| !fields[7].contains("forall (binder(")),
            "{lines:#?}"
        );
    }

    /// A call's published bound `contains(R, region.footprint)` raises with
    /// the footprint spelled as the region it belongs to, and lowers back to
    /// the same descriptor.
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 1.9s in the parallel gate"]
    fn a_call_footprint_containment_round_trips() {
        let lines = round_trips(
            "call_checked_input_facts_keep_prestate.md",
            include_str!("../../../mdtests/call_checked_input_facts_keep_prestate.md"),
        );
        assert!(
            lines.contains(&(
                "same".to_string(),
                "contains(memory(p[0]), region(0).footprint)".to_string()
            )),
            "{lines:#?}"
        );
    }

    #[test]
    fn a_resource_over_local_record_storage_round_trips() {
        let records = round_trip_records(
            "authority_family_exchange_stack_object.md",
            include_str!("../../../mdtests/authority_family_exchange_stack_object.md"),
        );
        let containment = records.iter().find(|fields| {
            fields[2] == "ResourceContains"
                && fields[4] == "step"
                && fields[6].starts_with("contains(item(&pool, &first),")
        });
        let containment = containment.unwrap_or_else(|| panic!("{records:#?}"));
        assert_eq!(containment[0], "same", "{containment:#?}");
        assert!(
            containment[7].starts_with("contains(item(&pool, &first), memory((&first"),
            "{containment:#?}"
        );
    }

    #[test]
    fn an_unnamed_entry_resource_round_trips_in_call_containment() {
        let name = "a_hidden_record_resource_is_held_without_a_name.md";
        let lines = round_trip_records(
            name,
            include_str!("../../../mdtests/a_hidden_record_resource_is_held_without_a_name.md"),
        );
        let containment = lines
            .iter()
            .filter(|line| {
                line[2] == "ResourceContains" && line[6].starts_with("contains(pair(p) record")
            })
            .collect::<Vec<_>>();
        assert!(
            containment.iter().any(|line| line[4] == "step"),
            "{lines:#?}"
        );
        assert!(
            containment.iter().any(|line| line[4] == "have"),
            "{lines:#?}"
        );
        assert!(
            containment.iter().all(|line| {
                line[0] == "same"
                    && line[7] == "contains(at(function.entry, pair(p)), region(0).footprint)"
            }),
            "{containment:#?}"
        );
    }

    /// The pointer offset `(char *)q + i * 4` records that its product is
    /// defined as the range `defined(i * 4)` lowers to, so the fact raises
    /// to `defined(i * 4)` and lowers back to itself.
    #[test]
    fn a_byte_product_fact_is_its_definedness_range() {
        let lines = round_trips(
            "a_word_read_through_a_byte_offset_is_the_element_read.md",
            include_str!(
                "../../../mdtests/a_word_read_through_a_byte_offset_is_the_element_read.md"
            ),
        );
        let products = lines
            .iter()
            .filter(|(_, fact)| fact.contains("i * 4") || fact.contains("i) * 4"))
            .collect::<Vec<_>>();
        assert!(!products.is_empty(), "{lines:#?}");
        assert!(
            products.iter().all(|(outcome, _)| outcome == "same"),
            "{products:#?}"
        );
    }

    /// A created worker's contract re-mints the protected resource it locks;
    /// the creator adopts the worker's mints with the mutex ledger, so after
    /// `pthread_mutex_destroy` hands the resource back its field raises by
    /// name instead of as an unnamed variable.
    #[test]
    fn a_protected_field_minted_by_a_created_worker_raises_by_name() {
        let records = round_trip_records(
            "authority_mutex_locked_workers.md",
            include_str!("../../../mdtests/authority_mutex_locked_workers.md"),
        );
        let unraised = records
            .iter()
            .filter(|fields| fields[0] == "unraised")
            .collect::<Vec<_>>();
        assert!(unraised.is_empty(), "{unraised:#?}");
    }

    /// A region that makes no transition enters and exits at one point,
    /// recorded under its exit; its footprint still raises as
    /// `region(2).footprint`.
    #[test]
    fn a_zero_transition_region_footprint_round_trips() {
        let lines = round_trips(
            "preserve_defined_pointer_through_return_cleanup.md",
            include_str!("../../../mdtests/preserve_defined_pointer_through_return_cleanup.md"),
        );
        assert!(
            lines.contains(&(
                "same".to_string(),
                "separate(region(2).footprint, memory(link[0]))".to_string()
            )),
            "{lines:#?}"
        );
    }

    #[test]
    fn a_theorem_resource_parameter_round_trips_by_name() {
        let source = r#"
            import click::separation;
            theorem separate_from_a_star(A: Resource, B: Resource, C: Resource, E: Resource) {
                requires separate(A, C);
                requires separate(B, C);
                requires contains(A * B, E);
                ensures separate(E, C) by {
                    apply(separation::separate_star(A, B, C));
                    apply(separation::contains_refl(C));
                    apply(separation::separate_restrict(A * B, C, E, C));
                }
            }
        "#;
        let lines = capture(|| {
            crate::surface::verify_c_sources(source, &[]).unwrap();
        });
        let outcomes = lines
            .iter()
            .map(|line| {
                let fields = line.split('\t').collect::<Vec<_>>();
                (fields[0], fields[6])
            })
            .collect::<Vec<_>>();
        assert!(outcomes.contains(&("same", "separate(E, C)")), "{lines:#?}");
        assert!(
            outcomes.contains(&("same", "separate((A * B), C)")),
            "{lines:#?}"
        );
    }

    #[test]
    fn a_pointer_address_passed_to_a_spec_function_round_trips() {
        let source = r#"
            import click::list;
            theorem nil_has_no_address(target: uint8*) {
                ensures not list::contains(List<uint64>::Nil, address(target)) by {
                    reveal(list::contains(List<uint64>::Nil, address(target)));
                    close();
                }
            }
        "#;
        let lines = capture(|| {
            crate::surface::verify_c_sources(source, &[]).unwrap();
        });
        assert!(
            lines.iter().any(|line| {
                let fields = line.split('\t').collect::<Vec<_>>();
                fields[0] == "same" && fields[6].contains("click::list::contains")
            }),
            "{lines:#?}"
        );
        assert!(
            lines.iter().all(|line| !line.starts_with("unraised\t")),
            "{lines:#?}"
        );
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.6s in the parallel gate"]
    fn a_null_pointer_passed_to_a_spec_function_round_trips() {
        // `struct node*` is a one-`int` object, so the kernel holds the
        // argument as an array reference rather than a bare pointer.
        let c = "struct node { int value; };\nint touch(struct node *n) { return 0; }\n";
        let click = r#"
            verifying "nullarg.c";
            function is_null(p: struct node*) -> int32 {
                if p == 0 { 1 } else { 0 }
            }
            int32 touch(struct node* n) {
                ensures result == 0;
            } by {
                have is_null(0) == 1 by { reveal(is_null(0)); close(); }
                step_until(function.exit);
            }
        "#;
        let lines = capture(|| {
            crate::surface::verify_c_sources(click, &[("nullarg.c", c)]).unwrap();
        });
        assert!(
            lines.iter().any(|line| {
                let fields = line.split('\t').collect::<Vec<_>>();
                fields[0] == "same" && fields[7] == "is_null(0) == 1"
            }),
            "{lines:#?}"
        );
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.7s in the parallel gate"]
    fn a_total_a_lock_acquired_round_trips_at_the_lock_exit() {
        let fixture = crate::cli::parse_mdtest(
            std::path::Path::new("authority_mutex_locked_release.md"),
            include_str!("../../../mdtests/authority_mutex_locked_release.md"),
        )
        .unwrap();
        let sources = fixture
            .c_sources
            .iter()
            .map(|(name, source)| (name.as_str(), source.as_str()))
            .collect::<Vec<_>>();
        let lines = capture(|| {
            crate::surface::verify_c_sources(fixture.click_source.as_deref().unwrap(), &sources)
                .unwrap();
        });
        let counts = lines
            .iter()
            .filter(|line| {
                line.split('\t')
                    .nth(7)
                    .is_some_and(|raised| raised.contains("count("))
            })
            .collect::<Vec<_>>();
        assert!(
            counts.iter().any(|line| {
                line.starts_with("same\t")
                    && line.split('\t').nth(7)
                        == Some("at(statement(0).exit, (count(reference(obj)) as int32)) >= 1")
            }),
            "{counts:#?}"
        );
        assert!(
            counts.iter().all(|line| !line.starts_with("unlowered\t")),
            "{counts:#?}"
        );
    }

    #[test]
    fn type_evidence_round_trips_as_is_a() {
        let lines = round_trips(
            "is_a_holds_after_opening_a_typed_resource.md",
            include_str!("../../../mdtests/is_a_holds_after_opening_a_typed_resource.md"),
        );
        assert!(
            lines.contains(&("same".to_string(), "is_a<struct node>(p)".to_string())),
            "{lines:#?}"
        );
    }

    /// The records `fixture` keeps, as `(outcome, original, reasons)`.
    fn round_trip_reasons(name: &str, text: &str) -> Vec<(String, String, String)> {
        let fixture = crate::cli::parse_mdtest(std::path::Path::new(name), text).unwrap();
        let sources = fixture
            .c_sources
            .iter()
            .map(|(name, source)| (name.as_str(), source.as_str()))
            .collect::<Vec<_>>();
        capture(|| {
            let _ = crate::surface::verify_c_sources(
                fixture.click_source.as_deref().unwrap(),
                &sources,
            );
        })
        .iter()
        .map(|line| {
            let fields = line.split('\t').collect::<Vec<_>>();
            (
                fields[0].to_string(),
                fields[6].to_string(),
                fields[10].trim_end().to_string(),
            )
        })
        .collect()
    }

    #[test]
    fn a_contract_resource_instance_round_trips_by_its_binder() {
        let lines = round_trip_reasons(
            "an_owned_resource_instance_with_fields_is_separate_from_another_owned_cell.md",
            include_str!(
                "../../../mdtests/an_owned_resource_instance_with_fields_is_separate_from_another_owned_cell.md"
            ),
        );
        let separations = lines
            .iter()
            .filter(|(_, original, _)| original == "separate(box(child), memory(slot[0]))")
            .collect::<Vec<_>>();
        assert!(!separations.is_empty(), "{lines:#?}");
        assert!(
            separations.iter().all(|(outcome, _, _)| outcome == "same"),
            "{separations:#?}"
        );
    }

    /// Definedness is an obligation the premises discharge: the raised sum of
    /// two 32-bit field reads lowers over the same owned reads the callee's
    /// `ensures` name, so those premises establish its no-overflow bounds and
    /// the record owes nothing. (Before 32-bit reads were descriptors the sum
    /// lowered over the caller's copy, and owed its bounds.)
    ///
    /// NOTE: this was the only end-to-end exemplar of a non-empty owes
    /// column. No small verifying fixture tried (chained, equal, ranged,
    /// branch-scoped and narrow-typed bounds; struct copies) owes now; an
    /// exemplar is on the cleanup list. `owing_definedness` itself keeps its
    /// unit coverage in the conversion-conditions scaling test.
    #[test]
    fn a_raised_form_owes_no_definedness_its_premises_establish() {
        let name = "aggregate_return_initialized_verifies.md";
        let fixture = crate::cli::parse_mdtest(
            std::path::Path::new(name),
            include_str!("../../../mdtests/aggregate_return_initialized_verifies.md"),
        )
        .unwrap();
        let sources = fixture
            .c_sources
            .iter()
            .map(|(name, source)| (name.as_str(), source.as_str()))
            .collect::<Vec<_>>();
        let lines = capture(|| {
            let _ = crate::surface::verify_c_sources(
                fixture.click_source.as_deref().unwrap(),
                &sources,
            );
        });
        let sums = lines
            .iter()
            .map(|line| line.trim_end_matches('\n').split('\t').collect::<Vec<_>>())
            .filter(|fields| fields[6].starts_with("to_integer(") && fields[6].contains(" + "))
            .collect::<Vec<_>>();
        assert!(!sums.is_empty(), "{lines:#?}");
        assert!(
            sums.iter()
                .all(|fields| fields[0] == "same" && fields[12].is_empty()),
            "{sums:#?}"
        );
    }

    /// A wide read held by a recorded cell raises by the holding the kernel
    /// term keys: the C local `old` that held it, whose name is a Click
    /// keyword and so prints qualified by its function and slot. The point
    /// read `owner->value` that base printed came from a holding miss.
    #[test]
    fn a_recorded_cell_read_raises_by_the_keyword_named_local_that_held_it() {
        let name = "execute_order_reasoning_terminates.md";
        let fixture = crate::cli::parse_mdtest(
            std::path::Path::new(name),
            include_str!("../../../mdtests/execute_order_reasoning_terminates.md"),
        )
        .unwrap();
        let sources = fixture
            .c_sources
            .iter()
            .map(|(name, source)| (name.as_str(), source.as_str()))
            .collect::<Vec<_>>();
        let lines = capture(|| {
            let _ = crate::surface::verify_c_sources(
                fixture.click_source.as_deref().unwrap(),
                &sources,
            );
        });
        let rows = lines
            .iter()
            .map(|line| line.trim_end_matches('\n').split('\t').collect::<Vec<_>>())
            .filter(|fields| fields[6].starts_with("to_integer(old(owner->value) + 1) =="))
            .collect::<Vec<_>>();
        assert!(!rows.is_empty(), "{lines:#?}");
        assert!(
            rows.iter().all(|fields| fields[0] == "same"
                && fields[7].contains(
                    "at(statement(1).exit, \"increment_bounded_counter.c\"::increment.local(0))"
                )),
            "{rows:#?}"
        );
    }

    /// A volatile read of an unchanged parameter returns the parameter's own
    /// value. That value is minted at function entry, so it raises by the
    /// parameter's name rather than by the read event that observed it.
    #[test]
    fn a_parameter_value_read_by_a_volatile_access_raises_by_its_parameter() {
        let name = "volatile_read_event_results.md";
        let fixture = crate::cli::parse_mdtest(
            std::path::Path::new(name),
            include_str!("../../../mdtests/volatile_read_event_results.md"),
        )
        .unwrap();
        let sources = fixture
            .c_sources
            .iter()
            .map(|(name, source)| (name.as_str(), source.as_str()))
            .collect::<Vec<_>>();
        let lines = capture(|| {
            let _ = crate::surface::verify_c_sources(
                fixture.click_source.as_deref().unwrap(),
                &sources,
            );
        });
        let rows = lines
            .iter()
            .map(|line| line.trim_end_matches('\n').split('\t').collect::<Vec<_>>())
            .filter(|fields| fields[6] == "value == value")
            .collect::<Vec<_>>();
        assert!(!rows.is_empty(), "{lines:#?}");
        assert!(
            rows.iter()
                .all(|fields| fields[0] == "same" && fields[7] == "value == value"),
            "{rows:#?}"
        );
    }

    /// A raised form that does not lower records the lowering error as its
    /// reason.
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.6s in the parallel gate"]
    fn an_unlowered_fact_records_the_lowering_error_as_its_reason() {
        let lines = round_trip_reasons(
            "memcpy_const_char_source.md",
            include_str!("../../../mdtests/memcpy_const_char_source.md"),
        );
        let unlowered = lines
            .iter()
            .filter(|(outcome, _, _)| outcome == "unlowered")
            .collect::<Vec<_>>();
        assert!(!unlowered.is_empty(), "{lines:#?}");
        assert!(
            unlowered
                .iter()
                .all(|(_, _, reasons)| reasons
                    .split("; ")
                    .any(|reason| reason.starts_with("lowering: ")
                        && reason.len() > "lowering: ".len())),
            "{unlowered:#?}"
        );
    }

    /// The loop's exit binder names the model of the child exposed by the
    /// body and carried out by the false post-test.
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.6s in the parallel gate"]
    fn rebound_do_while_model_round_trips() {
        let records = round_trip_records(
            "do_while_returns_rebound_resources.md",
            include_str!("../../../mdtests/do_while_returns_rebound_resources.md"),
        );
        assert!(
            records.iter().any(|fields| {
                fields[0] == "same"
                    && fields[2] == "not/equal:algebraic"
                    && fields[4] == "have"
                    && fields[7].contains("t.model")
                    && fields[7].contains("Chain::Empty")
            }),
            "{records:#?}"
        );
        assert!(
            records
                .iter()
                .filter(|fields| fields[0] == "unraised")
                .all(|fields| !fields[10].is_empty()),
            "{records:#?}"
        );
    }

    #[test]
    fn a_rebound_loop_field_names_its_complete_constructor() {
        let records = round_trip_records(
            "do_while_otherwise_restates_exit_facts.md",
            include_str!("../../../mdtests/do_while_otherwise_restates_exit_facts.md"),
        );
        let rebound = records
            .iter()
            .filter(|row| row[6].starts_with("glue(Path::Step(<pointer") && row[4] == "have")
            .collect::<Vec<_>>();
        assert!(!rebound.is_empty(), "{records:#?}");
        assert!(
            rebound
                .iter()
                .all(|row| row[0] == "same" && row[7].contains("glue(c.model, t.model)")),
            "{rebound:#?}"
        );
    }

    /// Spelling records a failure only while a fact is raised, keeps the
    /// innermost one on the failing chain, and drops the failures under a
    /// spelling that succeeded.
    #[test]
    fn spelling_keeps_the_innermost_failure_of_the_failing_chain() {
        assert_eq!(
            spelling(|| unreachable!("not collecting"), || None::<()>),
            None
        );
        let (reason, _) = collecting_reasons(|| {
            spelling(
                || "outer".to_string(),
                || {
                    // An alternative that failed, then one that succeeded.
                    let _ = spelling(|| "abandoned".to_string(), || None::<()>);
                    spelling(|| "spelled".to_string(), || Some(()))?;
                    spelling(|| "innermost".to_string(), || None::<()>)
                },
            );
            unspelled_reason()
        });
        assert_eq!(reason, "unspelled: innermost");
        // An operand that failed before another succeeded stays the cause of
        // the comparison that needed both.
        let (reason, _) = collecting_reasons(|| {
            spelling(
                || "comparison".to_string(),
                || {
                    let left = spelling(|| "left".to_string(), || None::<()>);
                    let right = spelling(|| "right".to_string(), || Some(()));
                    left.zip(right)
                },
            );
            unspelled_reason()
        });
        assert_eq!(reason, "unspelled: left");
        // A term whose parts all spell, but which has no spelling itself,
        // names itself.
        let (reason, _) = collecting_reasons(|| {
            spelling(
                || "whole".to_string(),
                || {
                    spelling(|| "part".to_string(), || Some(()))?;
                    None::<()>
                },
            );
            unspelled_reason()
        });
        assert_eq!(reason, "unspelled: whole");
        let (reason, _) = collecting_reasons(unspelled_reason);
        assert_eq!(reason, "unspelled: proposition");
    }

    /// Consumed entry instance `b` is named at function entry, even when
    /// held open across the first statement. The first call's `c` stays
    /// available as a descriptor when the second call shadows its name.
    #[test]
    fn consumed_instances_raise_at_entry_or_through_a_shadowed_binder() {
        let c = "struct node { struct node *next; };\n\
                 void touch(struct node *child) {}\n\
                 void caller(struct node *child, int *slot) { *slot = 0; touch(child); touch(child); }\n";
        let source = r#"
import click::separation;
verifying "named.c";
resource box(p: struct node*) {
    field tag: int32;
    owns p->next;
}
void touch(struct node* child) {
    consumes b: box(child);
    produces c: box(child);
} by {
    unfold(b);
    let c = fold(box(child), { tag: 0 });
}
void caller(struct node* child, int32* slot) {
    consumes b: box(child);
    owns *slot;
    produces c: box(child);
} by {
    have separate(b, memory(*slot)) by { close(); }
    unfold(b);
    step();
    fold(b);
    let { c: c } = step(touch, { b: b });
    have separate(c, memory(*slot)) by { close(); }
    let { c: c } = step(touch, { b: c });
}
"#;
        let lines = capture(|| {
            let _ = crate::surface::verify_c_sources(source, &[("named.c", c)]);
        });
        let raised = lines
            .iter()
            .map(|line| line.split('\t').collect::<Vec<_>>())
            .filter(|fields| fields[2] == "ResourceSeparate" || fields[2] == "ResourceContains")
            .map(|fields| {
                (
                    fields[0].to_string(),
                    fields[7].to_string(),
                    fields[10].trim_end().to_string(),
                )
            })
            .collect::<Vec<_>>();
        assert!(
            raised
                .iter()
                .any(|(outcome, raised, _)| outcome == "same" && raised.contains("separate(b, ")),
            "{raised:#?}"
        );
        assert!(
            raised.iter().any(|(outcome, raised, _)| outcome == "same"
                && raised.contains("at(function.entry, b)")),
            "{raised:#?}"
        );
        assert!(
            raised
                .iter()
                .any(|(outcome, raised, _)| outcome == "same" && raised.contains("shadowed(1, c)")),
            "{raised:#?}"
        );
        assert!(
            raised.iter().all(|(outcome, _, _)| outcome == "same"),
            "{raised:#?}"
        );
    }

    /// A match binder's own pointer raises by the binder's name, not by a
    /// C local `parent` that holds a read at the same address. The local's
    /// pointer has the read's provenance, so naming it lowers to another
    /// pointer.
    #[test]
    fn a_match_binder_pointer_is_not_spelled_by_a_same_address_c_local() {
        let lines = raised_round_trips(
            "a_match_binder_pointer_is_not_spelled_by_a_same_address_c_local.md",
            include_str!(
                "../../../mdtests/a_match_binder_pointer_is_not_spelled_by_a_same_address_c_local.md"
            ),
        );
        for raised in [
            "parent == entry_parent",
            "link_parent_is(Link::Node(entry_identity, entry_parent), entry_parent) == 1",
        ] {
            let outcomes = lines
                .iter()
                .filter(|(_, text)| text == raised)
                .map(|(outcome, _)| outcome.as_str())
                .collect::<Vec<_>>();
            assert!(!outcomes.is_empty(), "{raised}: {lines:#?}");
            assert!(
                outcomes.iter().all(|outcome| *outcome == "same"),
                "{raised}: {lines:#?}"
            );
        }
        assert!(
            !lines.iter().any(|(_, text)| text == "parent == parent"
                || text.contains("Link::Node(entry_identity, parent)")),
            "{lines:#?}"
        );
    }

    /// The reverse: at the exit, the returned pointer is the masked cast
    /// itself, with the cast's own address and provenance, not a pointer at
    /// the binder's address. The binder never spells it, and the exit fact
    /// about it round-trips through the cast's written form.
    #[test]
    fn a_read_at_a_match_binder_address_is_not_spelled_by_the_binder() {
        let lines = round_trip_reasons(
            "a_match_binder_pointer_is_not_spelled_by_a_same_address_c_local.md",
            include_str!(
                "../../../mdtests/a_match_binder_pointer_is_not_spelled_by_a_same_address_c_local.md"
            ),
        );
        let returned = lines
            .iter()
            .filter(|(_, original, _)| {
                original.starts_with(
                    "link_parent_is(Link::Node(entry_identity, entry_parent), ((old(node->__rb_parent_color) & ",
                )
            })
            .map(|(outcome, _, _)| outcome.as_str())
            .collect::<Vec<_>>();
        assert!(!returned.is_empty(), "{lines:#?}");
        assert!(
            returned.iter().all(|outcome| *outcome == "same"),
            "{lines:#?}"
        );
        assert!(
            !lines
                .iter()
                .any(|(_, _, reasons)| reasons.contains("pointer at a proof binder's address")),
            "{lines:#?}"
        );
    }

    /// A model-field value its binder no longer holds is still spelled by
    /// that binder while no later step rebinds the name: the contract's
    /// `b.tag` stays `b.tag` once `b` is consumed. Once the second call
    /// rebinds `c`, the first call's `c.tag` is spelled at that call's exit.
    #[test]
    fn a_consumed_model_field_is_raised_by_its_binder_or_its_mint() {
        let c = "struct node { struct node *next; };\n\
                 void touch(struct node *child) {}\n\
                 void caller(struct node *child, int *slot) { *slot = 0; touch(child); touch(child); }\n";
        let source = r#"
import click::separation;
verifying "named.c";
resource box(p: struct node*) {
    field tag: int32;
    owns p->next;
}
void touch(struct node* child) {
    consumes b: box(child);
    produces c: box(child);
    ensures c.tag >= 0;
} by {
    unfold(b);
    let c = fold(box(child), { tag: 0 });
}
void caller(struct node* child, int32* slot) {
    consumes b: box(child);
    requires b.tag > 0;
    owns *slot;
    produces c: box(child);
} by {
    unfold(b);
    step();
    fold(b);
    let { c: c } = step(touch, { b: b });
    let { c: c } = step(touch, { b: c });
    have old(b.tag) > 0 by { close(); }
    have at(statement(1).exit, c.tag) >= 0 by { close(); }
}
"#;
        let lines = capture(|| {
            let _ = crate::surface::verify_c_sources(source, &[("named.c", c)]);
        });
        let rows = lines
            .iter()
            .map(|line| line.split('\t').collect::<Vec<_>>())
            .map(|fields| {
                (
                    fields[0].to_string(),
                    fields[7].to_string(),
                    fields[10].trim_end().to_string(),
                )
            })
            .collect::<Vec<_>>();
        assert!(
            rows.iter().any(|(outcome, raised, _)| outcome == "same"
                && raised.contains("b.tag > 0")
                && !raised.contains("old(b.tag)")),
            "{rows:#?}"
        );
        assert!(
            rows.iter().any(|(outcome, raised, _)| outcome == "same"
                && raised.contains("at(statement(1).exit, c.tag)")),
            "{rows:#?}"
        );
        assert!(
            rows.iter()
                .all(|(outcome, _, reason)| outcome == "same" || !reason.contains("model field")),
            "{rows:#?}"
        );
    }

    /// A value a tactic minted and a later application of it replaced is
    /// raised through its binder's history, `shadowed(k, m)`, which no
    /// program point could name, and lowers back to the same fact. `m`
    /// keeps its identity across the `owns` hand-backs.
    #[test]
    fn a_value_a_tactic_hand_back_replaced_is_raised_as_shadowed() {
        let text =
            include_str!("../../../mdtests/a_tactic_hand_back_keeps_the_value_it_replaced.md");
        let fixture = crate::cli::parse_mdtest(
            std::path::Path::new("a_tactic_hand_back_keeps_the_value_it_replaced.md"),
            text,
        )
        .unwrap();
        let sources = fixture
            .c_sources
            .iter()
            .map(|(name, source)| (name.as_str(), source.as_str()))
            .collect::<Vec<_>>();
        let rows = capture(|| {
            let _ = crate::surface::verify_c_sources(
                fixture.click_source.as_deref().unwrap(),
                &sources,
            );
        })
        .iter()
        .map(|line| {
            let fields = line.split('\t').collect::<Vec<_>>();
            (fields[0].to_string(), fields[7].to_string())
        })
        .collect::<Vec<_>>();
        for expected in [
            "(m.total : Integer) == (shadowed(1, m).total + 1)",
            "(shadowed(1, m).total : Integer) == (shadowed(2, m).total + 1)",
            "(shadowed(2, m).total : Integer) == 0",
        ] {
            assert!(
                rows.iter()
                    .any(|(outcome, raised)| outcome == "same" && raised == expected),
                "{expected}: {rows:#?}"
            );
        }
        assert!(
            rows.iter().all(|(outcome, _)| outcome == "same"),
            "{rows:#?}"
        );
    }

    /// Once the body copies a by-value parameter, its name denotes the
    /// copy: a read of the input object is spelled through `old` or a
    /// recorded point, never as `dst->data`, which would lower to the copy.
    #[test]
    fn an_input_object_read_is_not_spelled_by_the_copied_parameter() {
        let lines = round_trip_reasons(
            "by_value_parameter_entry_range_separation.md",
            include_str!("../../../mdtests/by_value_parameter_entry_range_separation.md"),
        );
        let separations = lines
            .iter()
            .filter(|(_, original, _)| original.starts_with("separate(memory(dst->data["))
            .map(|(outcome, _, _)| outcome.as_str())
            .collect::<Vec<_>>();
        assert!(!separations.is_empty(), "{lines:#?}");
        assert!(
            separations.iter().all(|outcome| *outcome == "same"),
            "{lines:#?}"
        );
    }

    /// The round trips `fixture` records, as `(outcome, original)` pairs.
    fn round_trips(name: &str, text: &str) -> Vec<(String, String)> {
        round_trip_field(name, text, 6)
    }

    #[test]
    fn member_addresses_keep_the_load_or_binder_that_names_the_parent() {
        for (name, source, member) in [
            (
                "branch_interface_keeps_model_pointer_names.md",
                include_str!("../../../mdtests/branch_interface_keeps_model_pointer_names.md"),
                "&(child->tag)",
            ),
            (
                "model_pointer_alias_nonzero_field_load.md",
                include_str!("../../../mdtests/model_pointer_alias_nonzero_field_load.md"),
                "&(id->next)",
            ),
        ] {
            let records = round_trip_records(name, source);
            let equalities = records
                .iter()
                .filter(|row| row[2] == "condition:PointerEqual")
                .collect::<Vec<_>>();
            assert!(
                equalities.iter().any(|row| row[7].contains(member)),
                "{name}: {equalities:#?}"
            );
            assert!(
                equalities.iter().all(|row| row[0] == "same"),
                "{name}: {equalities:#?}"
            );
        }
    }

    #[test]
    fn a_packed_parent_word_rewrite_can_read_another_cell() {
        let c = "struct node { unsigned long word; };\n\
                 void check(struct node *source, struct node *copy, struct node *parent) {}";
        let proof = r#"
verifying "packed.c";
void check(struct node* source, struct node* copy, struct node* parent) {
    views source->word;
    views copy->word;
    requires source == copy;
    requires source->word == copy->word;
    requires ((copy->word & ~3u64) as (struct node *)) == parent;
    ensures ((source->word & ~3u64) as (struct node *)) == parent;
} by {
    step_until(function.exit);
    rewrite(source->word, copy->word);
    close();
}
"#;
        crate::surface::verify_c_sources(proof, &[("packed.c", c)]).unwrap();
    }

    #[test]
    fn a_loaded_member_address_raises_with_its_cast_layout() {
        let source = r#"
```c filename=loaded.c
struct link { struct link *child; };
struct sized { struct link link; int size; };
void check(struct link *node, struct sized *other) { other->size = 1; }
```

```click
verifying "loaded.c";
void check(struct link* node, struct sized* other) {
    views node->child;
    views ((node->child as (uint8 *)) as (struct sized *))->size;
    owns other->size;
    requires node->child != 0;
    requires other != 0;
    requires &((node->child as (uint8 *)) as (struct sized *))->size != &other->size;
    ensures other->size == 1;
} by {
    have &((node->child as (uint8 *)) as (struct sized *))->size != &other->size by close();
    step_until(function.exit);
    close();
}
```
"#;
        let records = round_trip_records("loaded_cast_member.md", source);
        let comparison = records
            .iter()
            .find(|row| row[2] == "condition:PointerEqual" && row[6].contains("&other->size"))
            .expect("the loaded member address was compared");
        assert_eq!(comparison[0], "same", "{comparison:#?}");
        assert!(comparison[7].contains("struct sized"), "{comparison:#?}");
    }

    /// Each fact's outcome and the text it raised to.
    fn raised_round_trips(name: &str, text: &str) -> Vec<(String, String)> {
        round_trip_field(name, text, 7)
    }

    #[test]
    fn an_out_of_domain_witness_raises_as_a_false_obligation() {
        for (name, source) in [
            (
                "native_witness_conversion_rejects_an_out_of_range_witness.md",
                include_str!(
                    "../../../mdtests/native_witness_conversion_rejects_an_out_of_range_witness.md"
                ),
            ),
            (
                "quantifier_definedness_negated_universal_undefined_counterexample.md",
                include_str!(
                    "../../../mdtests/quantifier_definedness_negated_universal_undefined_counterexample.md"
                ),
            ),
        ] {
            let records = round_trip_records(name, source);
            assert!(
                records.iter().any(|fields| fields[4] == "witness"
                    && fields[0] == "same"
                    && fields[7] == "false"),
                "{records:#?}"
            );
        }
    }

    #[test]
    fn a_counterexample_with_written_domain_guards_round_trips() {
        let records = round_trip_records(
            "quantifier_definedness_nested_counterexample.md",
            include_str!("../../../mdtests/quantifier_definedness_nested_counterexample.md"),
        );
        assert!(
            records.iter().any(|fields| fields[4] == "intro()"
                && fields[0] == "same"
                && fields[7].starts_with("exists (k: int32)")),
            "{records:#?}"
        );
    }

    fn round_trip_field(name: &str, text: &str, field: usize) -> Vec<(String, String)> {
        round_trip_records(name, text)
            .into_iter()
            .map(|fields| (fields[0].clone(), fields[field].clone()))
            .collect()
    }

    /// Every field of each audit line, in record order.
    fn round_trip_records(name: &str, text: &str) -> Vec<Vec<String>> {
        let fixture = crate::cli::parse_mdtest(std::path::Path::new(name), text).unwrap();
        let sources = fixture
            .c_sources
            .iter()
            .map(|(name, source)| (name.as_str(), source.as_str()))
            .collect::<Vec<_>>();
        capture(|| {
            let _ = crate::surface::verify_c_sources(
                fixture.click_source.as_deref().unwrap(),
                &sources,
            );
        })
        .iter()
        .map(|line| {
            line.trim_end_matches('\n')
                .split('\t')
                .map(str::to_string)
                .collect()
        })
        .collect()
    }

    #[test]
    fn displaced_match_payload_and_local_byte_view_round_trip() {
        for (name, text, needle) in [
            (
                "a_match_payload_names_a_displaced_byte.md",
                include_str!("../../../mdtests/a_match_payload_names_a_displaced_byte.md"),
                "match source(",
            ),
            (
                "a_local_array_keeps_its_byte_view.md",
                include_str!("../../../mdtests/a_local_array_keeps_its_byte_view.md"),
                "string_arg(",
            ),
        ] {
            let rows = round_trip_records(name, text);
            assert!(rows.iter().any(|row| row[7].contains(needle)), "{rows:#?}");
            assert!(rows.iter().all(|row| row[0] == "same"), "{rows:#?}");
        }
    }

    #[test]
    fn pointer_slots_and_signed_pointer_distances_round_trip() {
        for (name, fixture) in [
            (
                "struct_pointer_arrays.md",
                include_str!("../../../mdtests/struct_pointer_arrays.md"),
            ),
            (
                "c_pointer_distance_wide_index.md",
                include_str!("../../../mdtests/c_pointer_distance_wide_index.md"),
            ),
            (
                "a_raised_size_t_pointer_difference_lowers_to_the_stored_value.md",
                include_str!(
                    "../../../mdtests/a_raised_size_t_pointer_difference_lowers_to_the_stored_value.md"
                ),
            ),
        ] {
            let records = round_trip_records(name, fixture);
            assert!(!records.is_empty(), "{name}");
            assert!(
                records.iter().all(|row| row[0] == "same"),
                "{name}: {records:#?}"
            );
        }
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    fn a_constructors_facts_name_the_return_destination() {
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("mdtests/cpp_preserve_names_an_ambiguous_read.md");
        let target = crate::cli::load_target_inputs(&path, None).unwrap();
        let records = capture(|| {
            crate::surface::verify_project_functions(
                &target.project,
                &target.inputs.program_inputs(),
                ["resize".to_owned()],
            )
            .unwrap();
        });
        let raised = records
            .iter()
            .map(|row| row.split('\t').collect::<Vec<_>>())
            .collect::<Vec<_>>();
        for field in [
            "load<Pointer>(&result)",
            "load<int32>(byte_offset(&result, 8))",
        ] {
            assert!(
                raised
                    .iter()
                    .any(|row| row[0] == "same" && row[7].contains(field)),
                "{field}: {raised:#?}"
            );
        }
        assert!(raised.iter().all(|row| row[0] == "same"), "{raised:#?}");
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    fn an_array_index_can_name_the_contract_result() {
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("examples/label-build-flags/label.click");
        let target = crate::cli::load_target_inputs(&path, None).unwrap();
        let records = capture(|| {
            crate::surface::verify_project_functions(
                &target.project,
                &target.inputs.program_inputs(),
                ["label_copy".to_owned()],
            )
            .unwrap();
        });
        let writes = records
            .iter()
            .map(|row| row.split('\t').collect::<Vec<_>>())
            .filter(|row| row[4] == "have" && row[6].contains("dst[n]"))
            .collect::<Vec<_>>();
        assert!(
            writes.iter().any(|row| row[7].contains("dst + result")),
            "{writes:#?}"
        );
        assert!(writes.iter().all(|row| row[0] == "same"), "{writes:#?}");
    }

    #[test]
    fn a_raised_function_address_keeps_its_declared_signature() {
        let records = round_trip_records(
            "a_contract_function_address_has_its_declared_type.md",
            include_str!("../../../mdtests/a_contract_function_address_has_its_declared_type.md"),
        );
        let comparisons = records
            .iter()
            .filter(|row| {
                row[2] == "condition:AddressEqual"
                    && (row[7].contains("&compare") || row[7].contains("&subtract"))
            })
            .collect::<Vec<_>>();
        assert!(!comparisons.is_empty(), "{records:#?}");
        assert!(
            comparisons.iter().all(|row| row[0] == "same"),
            "{comparisons:#?}"
        );
    }

    #[test]
    fn rewriting_a_pointer_cell_address_names_the_complete_read() {
        for (name, text) in [
            (
                "model_pointer_fold_rejects_wrong_back_link.md",
                include_str!("../../../mdtests/model_pointer_fold_rejects_wrong_back_link.md"),
            ),
            (
                "a_pointer_field_fact_is_not_carried_across_a_store_to_the_field.md",
                include_str!(
                    "../../../mdtests/a_pointer_field_fact_is_not_carried_across_a_store_to_the_field.md"
                ),
            ),
        ] {
            let records = round_trip_records(name, text);
            assert!(
                records.iter().any(|row| row[2] == "condition:PointerEqual"),
                "{records:#?}"
            );
            assert!(records.iter().all(|row| row[0] == "same"), "{records:#?}");
        }
    }

    #[test]
    fn an_opened_witness_can_name_the_address_of_an_entry_read() {
        let records = round_trip_records(
            "refold_rechecks_the_opened_witness_fact.md",
            include_str!("../../../mdtests/refold_rechecks_the_opened_witness_fact.md"),
        );
        assert!(
            records.iter().any(|row| {
                row[0] == "same"
                    && row[4] == "rewrite"
                    && row[7].contains("let saved_pointer")
                    && row[7].contains("r.base")
                    && row[7].contains("old(")
            }),
            "{records:#?}"
        );
    }

    #[test]
    fn a_callback_result_names_the_pointer_in_its_postcondition() {
        let records = round_trip_records(
            "c_contract_executes_return_pointer.md",
            include_str!("../../../mdtests/c_contract_executes_return_pointer.md"),
        );
        assert!(
            records.iter().any(|row| {
                row[2] == "condition:PointerEqual" && row[7].contains("at(function.exit, result)")
            }),
            "{records:#?}"
        );
        assert!(records.iter().all(|row| row[0] == "same"), "{records:#?}");
    }

    #[test]
    fn a_callback_result_names_the_cell_read_in_its_postcondition() {
        let records = round_trip_records(
            "c_contract_executes_acquire_nonnull.md",
            include_str!("../../../mdtests/c_contract_executes_acquire_nonnull.md"),
        );
        assert!(
            records.iter().any(|row| {
                row[2] == "condition:Compare(int32 ==)"
                    && row[7].contains("at(function.exit, result)")
            }),
            "{records:#?}"
        );
        assert!(records.iter().all(|row| row[0] == "same"), "{records:#?}");
    }

    #[test]
    fn void_pointer_arithmetic_raises_as_a_pointer_sum() {
        let source = r#"verifying "prev.c";
void *prev(void *q) {
    ensures result == q - 1;
} by {
    have q - 1 == q - 1 by close();
    step();
    close();
}
"#;
        let c = [("prev.c", "void *prev(void *q) { return q - 1; }")];
        let lines = capture(|| {
            crate::surface::verify_c_sources(source, &c).unwrap();
        });
        let records = lines
            .iter()
            .map(|line| line.split('\t').collect::<Vec<_>>())
            .collect::<Vec<_>>();
        let raised = records
            .iter()
            .find(|row| row[2] == "condition:AddressEqual" && row[7].contains("q + -1"))
            .unwrap_or_else(|| panic!("{records:#?}"));
        assert_eq!(raised[0], "same", "{raised:?}");
        let replay = source.replace("q - 1 == q - 1", raised[7]);
        crate::surface::verify_c_sources(&replay, &c).unwrap();
    }

    #[test]
    fn matching_a_restored_resource_binds_its_captured_pointer() {
        for (name, text) in [
            (
                "do_while_restored_frame_remains_separate.md",
                include_str!("../../../mdtests/do_while_restored_frame_remains_separate.md"),
            ),
            (
                "do_while_restored_field_frame_remains_separate.md",
                include_str!("../../../mdtests/do_while_restored_field_frame_remains_separate.md"),
            ),
        ] {
            let records = round_trip_records(name, text);
            assert!(
                records
                    .iter()
                    .any(|row| { row[4] == "unfold" && row[2] == "condition:PointerEqual" }),
                "{records:#?}"
            );
            assert!(records.iter().all(|row| row[0] == "same"), "{records:#?}");
        }
    }

    #[test]
    fn an_opened_pointer_model_field_names_its_published_facts() {
        let records = round_trip_records(
            "opened_pointer_model_field.md",
            r#"
```c filename=opened_pointer_model_field.c
struct node { unsigned long parent_word; };
int f(struct node *p) { return 1; }
```

```click
verifying "opened_pointer_model_field.c";
function certified(p: struct node*) -> int32 { 1 }
resource link(p: struct node*) {
    field up: int32*;
    owns p->parent_word;
    fact certified(up) == 1;
}
int32 f(struct node* p) {
    consumes held: link(p);
    ensures result == 1;
} by {
    unfold(held);
    have certified(held.up) == 1 by close();
    have is_a<struct node>(held.up) by close();
    step();
    close();
}
```

```expect
pass
```
"#,
        );
        for expected in ["certified(held.up) == 1", "is_a<struct node>(held.up)"] {
            assert!(
                records
                    .iter()
                    .any(|row| row[0] == "same" && row[4] == "unfold" && row[7] == expected),
                "{records:#?}"
            );
        }
    }

    #[test]
    fn a_field_slot_keeps_its_carrier_when_the_slot_includes_padding() {
        let records = round_trip_records(
            "preserve_reads_a_field_whose_slot_ends_in_padding.md",
            include_str!("../../../mdtests/preserve_reads_a_field_whose_slot_ends_in_padding.md"),
        );
        let fact = "separate(region(0).footprint, memory(t->tag))";
        assert!(
            records
                .iter()
                .any(|row| { row[0] == "same" && row[2] == "ResourceSeparate" && row[7] == fact }),
            "{records:#?}"
        );
        let written = records
            .iter()
            .filter(|row| {
                row[2] == "ResourceSeparate" && row[6] == "separate(memory(t->tag), memory(q[0]))"
            })
            .collect::<Vec<_>>();
        assert!(!written.is_empty(), "{records:#?}");
        assert!(written.iter().all(|row| row[0] == "same"), "{written:#?}");
    }

    #[test]
    fn rewriting_an_index_to_a_literal_keeps_its_address_comparison() {
        let records = round_trip_records(
            "normalize_using_reads_a_narrow_stored_value.md",
            include_str!("../../../mdtests/normalize_using_reads_a_narrow_stored_value.md"),
        );
        assert!(
            records.iter().any(|row| {
                row[0] == "same"
                    && row[2] == "condition:AddressEqual"
                    && row[4] == "rewrite"
                    && row[7] == "&t[3] == &t[3]"
            }),
            "{records:#?}"
        );
    }

    #[test]
    fn pointer_reads_and_comparisons_keep_their_written_coordinates() {
        for (name, source) in [
            (
                "uint64_int32_exact_index_alias.md",
                include_str!("../../../mdtests/uint64_int32_exact_index_alias.md"),
            ),
            (
                "uint64_int32_owned_index_alias.md",
                include_str!("../../../mdtests/uint64_int32_owned_index_alias.md"),
            ),
            (
                "a_read_through_an_equal_loaded_pointer_reaches_its_uint64_index.md",
                include_str!(
                    "../../../mdtests/a_read_through_an_equal_loaded_pointer_reaches_its_uint64_index.md"
                ),
            ),
            (
                "a_parenthesized_update_of_a_stored_pointer.md",
                include_str!("../../../mdtests/a_parenthesized_update_of_a_stored_pointer.md"),
            ),
            (
                "an_unsigned_index_below_a_constant_bound_indexes_a_global_array.md",
                include_str!(
                    "../../../mdtests/an_unsigned_index_below_a_constant_bound_indexes_a_global_array.md"
                ),
            ),
            (
                "a_word_stored_through_a_byte_offset_is_the_contract_element.md",
                include_str!(
                    "../../../mdtests/a_word_stored_through_a_byte_offset_is_the_contract_element.md"
                ),
            ),
        ] {
            // These fixture pairs share a theorem that the in-memory verifier
            // needs in the same source as the proof.
            let source = source.replace(
                "import \"uint64_int32_index_bounds.click\";",
                include_str!("../../../mdtests/uint64_int32_index_bounds.click"),
            );
            let records = round_trip_records(name, &source);
            assert!(!records.is_empty(), "{name}");
            let failures = records
                .iter()
                .filter(|row| matches!(row[0].as_str(), "unraised" | "unlowered" | "differs"))
                .collect::<Vec<_>>();
            assert!(failures.is_empty(), "{name}: {failures:#?}");
        }
    }

    #[test]
    fn signed_wide_comparisons_keep_unsigned_operand_conversions() {
        let records = round_trip_records(
            "conditional_signedness_casts.md",
            include_str!("../../../mdtests/conditional_signedness_casts.md"),
        );
        for spelling in [
            "(if flag == true { x } else { 3i64 }) == (w as int64)",
            "(if flag == true { (w as int64) } else { 3i64 }) == (w as int64)",
            "(w as int64) < y",
        ] {
            assert!(
                records
                    .iter()
                    .any(|row| row[0] == "same" && row[7] == spelling),
                "{records:#?}"
            );
        }
    }

    #[test]
    fn rewriting_an_index_preserves_the_range_bound_type() {
        let records = round_trip_records(
            "saved_memory_indices_do_not_freeze_at_entry.md",
            include_str!("../../../mdtests/saved_memory_indices_do_not_freeze_at_entry.md"),
        );
        let rewritten = records
            .iter()
            .filter(|row| row[2] == "ResourceSeparate" && row[4] == "rewrite")
            .collect::<Vec<_>>();
        assert!(!rewritten.is_empty(), "{records:#?}");
        assert!(
            rewritten.iter().all(|row| row[0] == "same"),
            "{rewritten:#?}"
        );
    }

    #[test]
    fn a_call_substituting_a_zero_tag_retains_its_address_sum() {
        let records = round_trip_records(
            "zero_address_addend.md",
            r#"
```c filename=zero_address_addend.c
void put(unsigned long *out, int *p, unsigned long tag) {
    *out = (unsigned long)p + tag;
}
void run(unsigned long *out, int *p) { put(out, p, 0); }
```

```click
verifying "zero_address_addend.c";
void put(uint64 *out, int32 *p, uint64 tag) {
    owns *out;
    ensures *out == address(p) + tag;
}
void run(uint64 *out, int32 *p) {
    owns *out;
    ensures *out == address(p);
} by {
    step();
    step();
    close();
}
```

```expect
pass
```
"#,
        );
        let returned = records
            .iter()
            .filter(|row| {
                row[2] == "condition:Compare(int64 ==)"
                    && row[4] == "step"
                    && row[6].contains(" + 0u64")
            })
            .collect::<Vec<_>>();
        assert!(!returned.is_empty(), "{records:#?}");
        assert!(returned.iter().all(|row| row[0] == "same"), "{returned:#?}");
    }

    #[test]
    fn a_signed_pointer_offset_converts_its_unsigned_operand_before_subtraction() {
        let records = round_trip_records(
            "promoted_pointer_offsets_expose_stable_bounds.md",
            include_str!("../../../mdtests/promoted_pointer_offsets_expose_stable_bounds.md"),
        );
        assert!(
            records
                .iter()
                .any(|row| row[7].contains("0i64 - i as int64")),
            "{records:#?}"
        );
        assert!(records.iter().all(|row| row[0] == "same"), "{records:#?}");
    }

    #[test]
    fn a_rewritten_zero_index_keeps_the_parameter_address() {
        let records = round_trip_records(
            "unknown_pointer_formation_keeps_zero_offsets_one_past_and_full_aliases.md",
            include_str!(
                "../../../mdtests/unknown_pointer_formation_keeps_zero_offsets_one_past_and_full_aliases.md"
            ),
        );
        assert!(
            records
                .iter()
                .any(|row| row[2] == "condition:AddressEqual" && row[4] == "rewrite"),
            "{records:#?}"
        );
        assert!(records.iter().all(|row| row[0] == "same"), "{records:#?}");
    }

    #[test]
    fn a_footprint_separation_does_not_rewrite_only_its_range_carrier() {
        let records = round_trip_records(
            "a_store_inside_the_copy_does_not_keep_copied_bytes.md",
            include_str!("../../../mdtests/a_store_inside_the_copy_does_not_keep_copied_bytes.md"),
        );
        assert!(records.iter().any(|row| row[2] == "ResourceSeparate"));
        assert!(records.iter().all(|row| row[0] == "same"), "{records:#?}");
    }

    #[test]
    fn a_logical_result_keeps_its_identity_beside_a_c_parameter() {
        let records = round_trip_records(
            "array_index_return_beside_program_result.md",
            r#"
```c filename=choose_index.c
unsigned long choose(void);
unsigned long choose_index(char *dst, unsigned long result) {
    unsigned long i = choose();
    dst[i] = 0;
    return i;
}
```
```click
verifying "choose_index.c";
extern uint64 choose() {
    ensures result < 32u64;
}
uint64 choose_index(char *dst, uint64 result) {
    owns dst[0u64..32u64];
    ensures dst[result] == '\0';
} by {
    step_until(function.exit);
    have dst[result] == '\0' by { close(); }
    close();
}
```
```expect
pass
```
"#,
        );
        assert!(
            records.iter().any(|row| row[7].contains("dst + result")),
            "{records:#?}"
        );
        assert!(records.iter().all(|row| row[0] == "same"), "{records:#?}");
    }

    #[test]
    fn a_guarded_read_names_its_typed_null_return_value() {
        let records = round_trip_records(
            "an_omitted_proof_folds_the_resource_its_contract_produces.md",
            include_str!(
                "../../../mdtests/an_omitted_proof_folds_the_resource_its_contract_produces.md"
            ),
        );
        assert!(
            records
                .iter()
                .any(|row| row[7].contains("load<int32>(at(function.exit, result))")),
            "{records:#?}"
        );
        assert!(records.iter().all(|row| row[0] == "same"), "{records:#?}");
    }

    #[test]
    fn a_rewritten_predicate_argument_keeps_its_declared_signedness() {
        let records = round_trip_records(
            "c_named_contract_refinement_unfolds_old_current_predicate.md",
            include_str!(
                "../../../mdtests/c_named_contract_refinement_unfolds_old_current_predicate.md"
            ),
        );
        assert!(
            records
                .iter()
                .any(|row| row[2] == "predicate" && row[4] == "rewrite"),
            "{records:#?}"
        );
        assert!(records.iter().all(|row| row[0] == "same"), "{records:#?}");
    }

    #[test]
    fn an_address_comparison_keeps_the_stride_of_a_member_array() {
        let records = round_trip_records(
            "a_loop_walking_a_member_array_stays_in_it.md",
            include_str!("../../../mdtests/a_loop_walking_a_member_array_stays_in_it.md"),
        );
        assert!(
            records.iter().any(|row| {
                row[0] == "same"
                    && row[2] == "condition:AddressEqual"
                    && row[6].contains("loop(0).head")
                    && row[7].contains("r->arr[0]")
            }),
            "{records:#?}"
        );
    }

    #[test]
    fn a_one_past_member_pointer_keeps_its_member_bounds() {
        let records = round_trip_records(
            "a_one_past_member_pointer_does_not_satisfy_a_pointer_equality.md",
            include_str!(
                "../../../mdtests/a_one_past_member_pointer_does_not_satisfy_a_pointer_equality.md"
            ),
        );
        assert!(records.iter().all(|row| row[0] == "same"), "{records:#?}");
        let member_comparisons = records
            .iter()
            .filter(|row| {
                row[2] == "condition:PointerEqual" && row[7].contains("&(pair->first) + 1")
            })
            .collect::<Vec<_>>();
        assert!(
            member_comparisons
                .iter()
                .any(|row| row[7].ends_with("== &(pair->second)")),
            "{records:#?}"
        );
    }

    #[test]
    fn a_range_of_static_storage_uses_the_scalar_address() {
        let records = round_trip_records(
            "program_entry_resource_bindings.md",
            include_str!("../../../mdtests/program_entry_resource_bindings.md"),
        );
        assert!(
            records.iter().any(|row| {
                row[0] == "same" && row[2] == "MemoryLoadable" && row[7].contains("&state")
            }),
            "{records:#?}"
        );
    }

    #[test]
    fn rewriting_a_widened_word_keeps_the_replacements_signedness_conversion() {
        let records = round_trip_records(
            "wide_read_model_arm_rejects_changed_word.md",
            include_str!("../../../mdtests/wide_read_model_arm_rejects_changed_word.md"),
        );
        let widened = records
            .iter()
            .filter(|row| row[4] == "rewrite" && row[6].starts_with("side as uint32 as uint64 =="))
            .collect::<Vec<_>>();
        assert!(!widened.is_empty(), "{records:#?}");
        assert!(widened.iter().all(|row| row[0] == "same"), "{widened:#?}");

        let constructor_reads = records
            .iter()
            .filter(|row| row[4] == "rewrite" && row[7].contains("Pair::At((let saved_pointer:"))
            .collect::<Vec<_>>();
        assert!(!constructor_reads.is_empty(), "{records:#?}");
        assert!(
            constructor_reads.iter().all(|row| row[0] == "same"),
            "{constructor_reads:#?}"
        );
    }

    #[test]
    fn rewriting_a_folded_widening_uses_the_replacements_declared_type() {
        let records = round_trip_records(
            "rb_first_rejects_wrong_frame_parent.md",
            include_str!("../../../mdtests/rb_first_rejects_wrong_frame_parent.md"),
        );
        assert!(
            records.iter().any(|row| row[4] == "rewrite"
                && row[7].contains("(color_bit(color) as int32) as uint64")),
            "{records:#?}"
        );
        let failures = records
            .iter()
            .filter(|row| row[0] != "same")
            .collect::<Vec<_>>();
        assert!(failures.is_empty(), "{failures:#?}");
    }

    #[test]
    fn object_address_comparisons_from_pointer_rewrites_round_trip() {
        for (name, text, expected) in [
            (
                "a_rewrite_passes_over_a_disjunct_that_folded_to_true.md",
                include_str!(
                    "../../../mdtests/a_rewrite_passes_over_a_disjunct_that_folded_to_true.md"
                ),
                "(address(n) as int64) != (address(n->next) as int64)",
            ),
            (
                "a_parent_cast_restated_after_a_store_lets_the_parent_be_dereferenced.md",
                include_str!(
                    "../../../mdtests/a_parent_cast_restated_after_a_store_lets_the_parent_be_dereferenced.md"
                ),
                "__rb_parent_color & 18446744073709551612u64) as Pointer)",
            ),
        ] {
            let records = round_trip_records(name, text);
            assert!(
                records.iter().any(|row| {
                    row[0] == "same" && row[4] == "rewrite" && row[7].contains(expected)
                }),
                "{records:#?}"
            );
        }
    }

    #[test]
    fn a_computed_machine_fold_bound_keeps_its_index_type() {
        let records = round_trip_records(
            "array_fact_does_not_survive_a_branch_that_may_write_it.md",
            include_str!(
                "../../../mdtests/array_fact_does_not_survive_a_branch_that_may_write_it.md"
            ),
        );
        let computed_bounds = records
            .iter()
            .filter(|row| row[4] == "reveal" && row[6].contains("..a[0] - 1).fold("))
            .collect::<Vec<_>>();
        assert!(!computed_bounds.is_empty(), "{records:#?}");
        assert!(
            computed_bounds.iter().all(|row| row[0] == "same"),
            "{computed_bounds:#?}"
        );
    }

    #[test]
    fn a_wide_comparison_keeps_the_cast_on_a_match_operand() {
        let records = round_trip_records(
            "proof_match_payload_identity_rejects_overwrite.md",
            include_str!("../../../mdtests/proof_match_payload_identity_rejects_overwrite.md"),
        );
        let widened = records
            .iter()
            .filter(|row| row[4] == "rewrite" && row[6].contains("match color"))
            .collect::<Vec<_>>();
        assert!(!widened.is_empty(), "{records:#?}");
        assert!(widened.iter().all(|row| row[0] == "same"), "{widened:#?}");
    }

    #[test]
    fn a_statement_entry_names_the_read_of_a_copied_parameter() {
        let records = round_trip_records(
            "a_by_value_argument_is_read_at_the_function_entry.md",
            include_str!("../../../mdtests/a_by_value_argument_is_read_at_the_function_entry.md"),
        );
        assert!(
            records.iter().any(
                |row| row[0] == "same" && row[7] == "at(statement(0).entry, p->a) == old(p->a)"
            ),
            "{records:#?}"
        );
    }

    #[test]
    fn a_returned_pointer_names_the_resource_at_the_selected_call() {
        let records = round_trip_records(
            "named_contract_outputs_retain_the_callers_frame.md",
            include_str!("../../../mdtests/named_contract_outputs_retain_the_callers_frame.md"),
        );
        for (kind, expected) in [
            (
                "MemoryLoadable",
                "viewable(memory(at(function.exit, result)[0..1]))",
            ),
            (
                "ResourceContains",
                "contains(cell(at(function.exit, result)), memory(at(function.exit, result)[0..1]))",
            ),
        ] {
            assert!(
                records
                    .iter()
                    .any(|row| { row[0] == "same" && row[2] == kind && row[7].contains(expected) }),
                "{records:#?}"
            );
        }
        assert!(records.iter().all(|row| row[0] == "same"), "{records:#?}");
    }

    #[test]
    fn a_loop_entry_names_the_resource_model_produced_by_a_tactic() {
        let records = round_trip_records(
            "rebound-model.md",
            r#"
```c filename=program.c
void walk(int n) { while (n > 0) { break; } }
```
```click
verifying "program.c";
spec enum Walk { Active, Done }
function pending(w: Walk) -> int32 { match w { Walk::Active => 1, Walk::Done => 0, } }
resource ghost(id: int32) { field model: Walk; }
tactic keep() {
    owns state: ghost(0);
    ensures state.model == old(state.model);
} by { have state.model == old(state.model) by close(); }
void walk(int32 n) {
    owns state: ghost(0);
    requires n > 0;
    requires state.model == Walk::Active;
    ensures state.model == Walk::Active;
} by {
    keep({ state: state });
    loop {
        owns state: ghost(0);
        decreases n;
        invariant n >= 0;
        invariant state.model == Walk::Active;
        initialize by close();
        maintain by {
            have pending(state.model) == pending(at(loop(0).entry, state.model))
                implies state.model == Walk::Active by { intro() { close(); } }
            step();
        }
    }
}
```
```expect
pass
```
"#,
        );
        assert!(
            records.iter().any(|row| {
                row[4] == "intro()"
                    && row[7] == "pending(state.model) == pending(at(loop(0).entry, state.model))"
            }),
            "{records:#?}"
        );
        assert!(records.iter().all(|row| row[0] == "same"), "{records:#?}");
    }

    #[test]
    fn an_integer_observation_of_c_boolean_arithmetic_keeps_the_casts() {
        let records = round_trip_records(
            "sum.md",
            r#"
```c filename=sum.c
#include <stdbool.h>
int bool_sum(bool a, bool b) { return a + b; }
```
```click
verifying "sum.c";
int32 bool_sum(bool a, bool b) {
    ensures 0 <= result and result <= 2;
    ensures (a and b) implies result == 2;
}
```
```expect
pass
```
"#,
        );
        assert!(
            records.iter().any(|row| {
                row[6] == "to_integer(a as int32 + b as int32) <= 2"
                    && row[7].contains("a as int32")
                    && row[7].contains("b as int32")
            }),
            "{records:#?}"
        );
        assert!(records.iter().all(|row| row[0] == "same"), "{records:#?}");
    }

    #[test]
    fn a_recorded_point_names_the_original_mutex_acquisition() {
        let records = round_trip_records(
            "a_saved_mutex_guard_does_not_name_a_later_acquisition.md",
            include_str!(
                "../../../mdtests/a_saved_mutex_guard_does_not_name_a_later_acquisition.md"
            ),
        );
        let guards = records
            .iter()
            .filter(|row| row[2] == "ResourceContains" && row[6].contains("mutex_guard("))
            .collect::<Vec<_>>();
        assert!(!guards.is_empty(), "{records:#?}");
        assert!(guards.iter().all(|row| row[0] == "same"), "{guards:#?}");
        assert!(
            guards
                .iter()
                .any(|row| row[7].contains(", mutex_guard(") && row[7].contains("at(")),
            "{guards:#?}"
        );
    }

    #[test]
    fn a_call_entry_names_the_unfolded_child_supplied_to_it() {
        let rows = round_trip_records(
            "a_retained_word_frames_across_a_call_through_a_loop_alias.md",
            include_str!(
                "../../../mdtests/a_retained_word_frames_across_a_call_through_a_loop_alias.md"
            ),
        );
        let separations = rows
            .iter()
            .filter(|row| {
                row[2] == "ResourceSeparate" && row[6].starts_with("separate(word_at(tmp),")
            })
            .collect::<Vec<_>>();
        assert!(!separations.is_empty(), "{rows:#?}");
        assert!(
            separations
                .iter()
                .all(|row| row[0] == "same" && row[7].starts_with("separate(at(")),
            "{separations:#?}"
        );
    }

    #[test]
    fn rewriting_equal_signed_and_unsigned_observations_keeps_real_casts() {
        let records = round_trip_records(
            "mixed_word_rewrite.md",
            r#"
```c filename=increment.c
void increment(uint32 *p, int32 done) { *p = *p + 2u; }
```
```click
verifying "increment.c";
void increment(uint32* p, int32 done) {
    owns *p;
    requires to_integer(*p) == to_integer(done);
    requires 0 <= done;
    requires done <= 1;
    ensures to_integer(*p) == to_integer(done + 1);
} by {
    step_until(function.exit);
    close();
}
```
"#,
        );
        for expected in ["done as uint32 + 2u32", "old(load<uint32>(p)) as int32 + 1"] {
            assert!(
                records.iter().any(|row| {
                    row[0] == "same" && row[4] == "rewrite" && row[7].contains(expected)
                }),
                "{expected}: {records:#?}"
            );
        }
    }

    #[test]
    fn rewriting_a_word_literal_to_a_signed_sum_preserves_the_cast() {
        let records = round_trip_records(
            "signed_sum_rewrite.md",
            r#"
```c filename=increment.c
void increment(uint32 *p, int32 done, int32 slack) { *p = *p + 2u; }
```
```click
verifying "increment.c";
void increment(uint32* p, int32 done, int32 slack) {
    owns *p;
    requires to_integer(*p) == to_integer(done);
    requires to_integer(done + slack) == 2;
    requires 0 <= done;
    requires done <= 1;
    requires 1 <= slack;
    requires slack <= 2;
    ensures to_integer(*p) == to_integer(done + 1);
} by {
    step_until(function.exit);
    have to_integer(old(*p) + 2u32) == to_integer(done + 1) by {
        rewrite(to_integer(2u32), to_integer(done + slack));
        close();
    }
}
```
"#,
        );
        assert!(
            records.iter().any(|row| {
                row[0] == "same"
                    && row[4] == "rewrite"
                    && row[7].contains("(done + slack) as uint32")
            }),
            "{records:#?}"
        );
    }

    #[test]
    fn rewriting_a_literal_to_an_integer_sum_keeps_unsigned_word_arithmetic() {
        let records = round_trip_records(
            "integer_sum_rewrite.md",
            r#"
# Unsigned arithmetic observed after replacing an equal signed value

```c filename=increment.c
void increment(uint32 *p, int32 done, int32 slack) { *p = *p + 2u; }
```

```click
verifying "increment.c";

void increment(uint32* p, int32 done, int32 slack) {
    owns *p;
    requires to_integer(*p) == to_integer(done);
    requires to_integer(done) + to_integer(slack) == 2;
    requires 0 <= done;
    requires done <= 1;
    requires 1 <= slack;
    requires slack <= 2;
    ensures to_integer(*p) == to_integer(done + 1);
} by {
    step_until(function.exit);
    have to_integer(old(*p) + 2u32) == to_integer(done + 1) by {
        rewrite(2, to_integer(done) + to_integer(slack));
        close();
    }
}
```

```expect
fail: could not establish
```
"#,
        );
        let sum_rewrites = records
            .iter()
            .filter(|row| row[4] == "rewrite" && row[7].contains("slack as uint32"))
            .collect::<Vec<_>>();
        assert!(!sum_rewrites.is_empty(), "{records:#?}");
        assert!(
            sum_rewrites.iter().all(|row| row[0] == "same"),
            "{sum_rewrites:#?}"
        );
    }

    #[test]
    fn an_algebraic_rewrite_raises_the_arm_selected_by_its_constructor() {
        let records = round_trip_records(
            "an_application_over_an_arm_binding_outside_its_arm_is_unbound.md",
            include_str!(
                "../../../mdtests/an_application_over_an_arm_binding_outside_its_arm_is_unbound.md"
            ),
        );
        assert!(
            records.iter().any(|row| {
                row[0] == "same"
                    && row[4] == "rewrite"
                    && row[7].contains("reparent(T::Empty(), b)")
            }),
            "{records:#?}"
        );
        assert!(records.iter().all(|row| row[0] == "same"), "{records:#?}");
    }

    #[test]
    fn discarded_memcpy_result_keeps_the_destination_byte_view() {
        let records = raised_round_trips(
            "memcpy_character_view.md",
            r#"
```c filename=copy.c
void *memcpy(void *destination, const void *source, unsigned long count);

void copy(char *dst, const char *src) {
    memcpy(dst, src, 1);
}
```
```click
verifying "copy.c";

void copy(char *dst, const char *src) {
    views src[0u64..1u64];
    owns uninitialized(dst[0u64..1u64]);
    requires separate(memory(dst[0u64..1u64]), memory(src[0u64..1u64]));
    ensures true;
} by { step(); }
```
"#,
        );
        let equalities: Vec<_> = records
            .iter()
            .filter(|(_, raised)| raised.contains(".result ==") && raised.contains("dst"))
            .collect();
        assert_eq!(equalities.len(), 1, "{records:#?}");
        let (outcome, raised) = equalities[0];
        assert_eq!(outcome, "same", "{raised}");
        assert!(raised.ends_with("== (dst as (uint8 *))"), "{raised}");
    }

    #[test]
    fn a_byte_view_of_an_unnamed_pointer_load_round_trips() {
        let records = round_trip_records(
            "heap_pointer_byte_view.md",
            r#"
```c filename=heap_view.c
struct base { long tag; };
struct text {
    struct base base;
    long len;
    union { char *heap; char data[1]; } storage;
};

char *data(struct base *p) {
    return ((struct text *)(void *)p)->storage.heap;
}
```
```click
verifying "heap_view.c";

char *data(struct base *p) {
    views (p as (void *) as (struct text *))->storage.heap;
    views ((p as (void *) as (struct text *))->storage.heap)[0..1];
    ensures result == (p as (void *) as (struct text *))->storage.heap;
    ensures viewable(result[0..1]);
}
```
"#,
        );
        let loadable = records
            .iter()
            .find(|row| row[1] == "fact" && row[2] == "MemoryLoadable")
            .unwrap_or_else(|| panic!("{records:#?}"));
        assert_eq!(loadable[0], "same", "{loadable:#?}");
    }

    #[test]
    fn a_displaced_inline_payload_uses_allocation_bounds_before_the_offset() {
        let records = round_trip_records(
            "inline_member_allocation_byte_view.md",
            include_str!("../../../mdtests/inline_member_allocation_byte_view.md"),
        );
        let loadable = records
            .iter()
            .find(|row| row[1] == "fact" && row[2] == "MemoryLoadable")
            .unwrap_or_else(|| panic!("{records:#?}"));
        assert_eq!(loadable[0], "same", "{loadable:#?}");
    }

    #[test]
    fn a_byte_copy_round_trips_with_its_allocation_views() {
        let records = round_trip_records(
            "a_byte_view_holding_supplies_a_read_its_reader_has_bounds_for.md",
            include_str!(
                "../../../mdtests/a_byte_view_holding_supplies_a_read_its_reader_has_bounds_for.md"
            ),
        );
        let claims: Vec<_> = records
            .iter()
            .filter(|fields| {
                fields[4] == "step"
                    && (fields[6].starts_with("click::bytes::equal(")
                        || fields[6].starts_with("contains(memory(destination"))
            })
            .collect();
        assert_eq!(claims.len(), 2, "{records:#?}");
        assert!(
            claims.iter().all(|fields| fields[0] == "same"),
            "{claims:#?}"
        );
    }

    #[test]
    fn a_copied_byte_range_keeps_its_destination_displacement() {
        let records = round_trip_records(
            "memcpy_preserves_initialization_in_copied_and_untouched_bytes.md",
            include_str!(
                "../../../mdtests/memcpy_preserves_initialization_in_copied_and_untouched_bytes.md"
            ),
        );
        assert!(
            records.iter().any(|row| {
                row[0] == "same" && row[2] == "forall/implies/condition:Compare(uint8 ==)"
            }),
            "{records:#?}"
        );
    }

    #[test]
    fn a_copy_from_a_scalar_member_keeps_the_members_byte_view() {
        let records = round_trip_records(
            "memcpy_typed_scalar_arguments.md",
            include_str!("../../../mdtests/memcpy_typed_scalar_arguments.md"),
        );
        assert!(
            records.iter().any(|row| {
                row[0] == "same" && row[2] == "predicate" && row[7].contains("source")
            }),
            "{records:#?}"
        );
        assert!(records.iter().all(|row| row[0] == "same"), "{records:#?}");
    }

    #[test]
    fn a_copied_byte_range_in_an_allocation_keeps_its_byte_view() {
        let records = round_trip_records(
            "byte_representation_integer_bytes_as_pointer_refused.md",
            include_str!(
                "../../../mdtests/byte_representation_integer_bytes_as_pointer_refused.md"
            ),
        );
        assert!(
            records.iter().any(|row| {
                row[0] == "same"
                    && row[2] == "predicate"
                    && row[6].starts_with("click::bytes::equal(")
            }),
            "{records:#?}"
        );
        assert!(
            records.iter().any(|row| {
                row[0] == "same" && row[2] == "forall/implies/condition:Compare(uint8 ==)"
            }),
            "{records:#?}"
        );
    }

    #[test]
    fn restoring_child_pointers_keeps_their_local_names_and_cell_versions() {
        let records = round_trip_records(
            "loop_break_exit_refold_join.md",
            include_str!("../../../mdtests/loop_break_exit_refold_join.md"),
        );
        for original in ["l == root->left", "r == root->right"] {
            assert!(
                records.iter().any(|row| {
                    row[0] == "same" && row[6] == original && row[7].contains("load<")
                }),
                "{original}: {records:#?}"
            );
        }
    }

    #[test]
    fn an_indexed_field_keeps_its_signed_byte_displacement() {
        let records = round_trip_records(
            "a_callee_owning_a_size_t_struct_range_reads_and_writes_its_fields.md",
            include_str!(
                "../../../mdtests/a_callee_owning_a_size_t_struct_range_reads_and_writes_its_fields.md"
            ),
        );
        assert!(
            records.iter().any(|row| row[7].contains("byte_offset(")),
            "{records:#?}"
        );
        assert!(records.iter().all(|row| row[0] == "same"), "{records:#?}");
    }

    #[test]
    fn an_array_index_keeps_the_name_of_a_c_parameter_called_result() {
        let records = round_trip_records(
            "result_parameter_array_indices_certify.md",
            include_str!("../../../mdtests/result_parameter_array_indices_certify.md"),
        );
        assert!(
            records.iter().any(|row| row[7].contains("program::result")),
            "{records:#?}"
        );
        assert!(records.iter().all(|row| row[0] == "same"), "{records:#?}");
    }

    #[test]
    fn a_returned_record_fields_resource_round_trips_at_call_exit() {
        let records = round_trip_records(
            "c_produced_resource_over_returned_struct_field.md",
            include_str!("../../../mdtests/c_produced_resource_over_returned_struct_field.md"),
        );
        let viewability = records.iter().find(|fields| {
            fields[2] == "MemoryLoadable"
                && fields[4] == "step"
                && fields[6].contains(".call(wrap, 0).result")
        });
        let viewability = viewability.unwrap_or_else(|| panic!("{records:#?}"));
        assert_eq!(viewability[0], "same", "{viewability:#?}");
    }

    #[test]
    fn a_recorded_statement_names_an_earlier_proof_resource() {
        let c = "int user(void) { int x = 0; return x; }";
        let source = r#"
import click::separation;
verifying "proof_resource.c";
resource account() { field total: Integer; }
tactic bump() {
    owns a: account();
    ensures a.total == old(a.total) + 1;
} by {
    unfold(a);
    let a = fold(account(), { total: old(a.total) + 1 });
}
int32 user() {
    owns m: account();
    ensures result == 0;
} by {
    REBIND
    step();
    let saved = region(0).exit;
    bump({ a: m });
    apply(click::separation::contains_refl(at(saved, m)));
    step_until(function.exit);
    close();
}
"#;
        // The two hand-backs can also be adjacent, with no C state in between.
        let adjacent = source
            .replace("REBIND", "bump({ a: m });")
            .replace("step();\n    let saved = region(0).exit;", "")
            .replace("at(saved, m)", "shadowed(1, m)");
        let lines = capture(|| {
            crate::surface::verify_c_sources(&adjacent, &[("proof_resource.c", c)]).unwrap();
        });
        assert!(
            lines.iter().any(|line| {
                let fields = line.split('\t').collect::<Vec<_>>();
                fields[0] == "same"
                    && fields[2] == "ResourceContains"
                    && fields[7].contains("shadowed(1, m)")
            }),
            "{lines:#?}"
        );
        for rebind in [
            "bump({ a: m });",
            "unfold(m); let m = fold(account(), { total: old(m.total) + 1 });",
        ] {
            let source = source.replace("REBIND", rebind);
            let lines = capture(|| {
                crate::surface::verify_c_sources(&source, &[("proof_resource.c", c)]).unwrap();
            });
            let records = lines
                .iter()
                .map(|line| line.split('\t').collect::<Vec<_>>())
                .filter(|fields| fields[2] == "ResourceContains")
                .collect::<Vec<_>>();
            assert!(!records.is_empty(), "{lines:#?}");
            assert!(
                records
                    .iter()
                    .all(|fields| fields[0] == "same" && fields[7].contains("at(")),
                "{records:#?}"
            );
        }
    }

    #[test]
    fn a_void_helper_argument_keeps_its_selected_member() {
        let c = "struct pair { int first; int second; }; void keep(struct pair *p) {}";
        let source = r#"
verifying "member.c";
spec enum Link { At(void*), }
function link(p: void*) -> Link { Link::At(p) }
void keep(struct pair* p) {
    owns p->first;
    ensures link(&p->first) == Link::At(&p->first);
} by {
    step_until(function.exit);
    reveal(link(&p->first));
    close();
}
"#;
        let lines = capture(|| {
            crate::surface::verify_c_sources(source, &[("member.c", c)]).unwrap();
        });
        let equality = lines
            .iter()
            .map(|line| line.split('\t').collect::<Vec<_>>())
            .find(|fields| fields[2] == "equal:algebraic" && fields[4] == "reveal")
            .unwrap_or_else(|| panic!("{lines:#?}"));
        assert_eq!(equality[0], "same", "{equality:?}");
        assert!(equality[7].contains("p->first"), "{equality:?}");
    }

    #[test]
    fn a_word_read_keeps_the_unsigned_widening_it_compares() {
        let source = r#"
verifying "wide.c";
void keep(uint64 *p, uint32 v) {
    views *p;
    requires p[0] == (v as uint64);
    ensures true;
} by {
    have p[0] == (v as uint64) by close();
    step_until(function.exit);
    close();
}
"#;
        let lines = capture(|| {
            crate::surface::verify_c_sources(
                source,
                &[("wide.c", "void keep(uint64 *p, uint32 v) {}")],
            )
            .unwrap();
        });
        let equality = lines
            .iter()
            .map(|line| line.split('\t').collect::<Vec<_>>())
            .find(|fields| fields[2] == "condition:Compare(int64 ==)" && fields[4] == "have")
            .unwrap_or_else(|| panic!("{lines:#?}"));
        assert_eq!(equality[0], "same", "{equality:?}");
    }

    #[test]
    fn a_rewritten_pointer_call_retains_its_theorem_argument() {
        let c = "struct node { int32 key; };";
        let source = r#"
verifying "node.c";
spec enum Part { Empty, Full(struct node*), }
function root(tree: Part) -> struct node* {
    match tree { Part::Empty => 0, Part::Full(p) => p }
}
function reparent(tree: Part, parent: struct node*) -> Part {
    match tree { Part::Empty => Part::Empty, Part::Full(_) => Part::Full(parent) }
}
function identity(tree: Part) -> Part { tree }
theorem preserve_empty(tree: Part) {
    ensures reparent(identity(Part::Empty), root(tree)) == Part::Empty by {
        reveal(identity(Part::Empty));
        rewrite(identity(Part::Empty), Part::Empty);
        reveal(reparent(Part::Empty, root(tree)));
        rewrite(reparent(Part::Empty, root(tree)), Part::Empty);
        close();
    }
}
"#;
        let lines = capture(|| {
            crate::surface::verify_c_sources(source, &[("node.c", c)]).unwrap();
        });
        let goal = lines
            .iter()
            .map(|line| line.split('\t').collect::<Vec<_>>())
            .find(|fields| {
                fields[1] == "goal" && fields[4] == "rewrite" && fields[6].contains("root(tree)")
            })
            .unwrap_or_else(|| panic!("{lines:#?}"));
        assert_eq!(goal[0], "same", "{goal:?}");
        assert!(goal[7].contains("root(tree)"), "{goal:?}");
    }

    #[test]
    fn an_open_resource_witness_raises_through_its_resource() {
        let c = "void named(int32 *p) {} void by_call(int32 *p) {}";
        let source = r#"
verifying "witness.c";
resource cell() { field tag: int32; }
resource envelope(p: int32*) {
    owns child: cell();
    let base: int32* where base == p;
}
void named(int32* p) {
    consumes r: envelope(p);
    produces out: cell();
} by {
    let { child: out } = unfold(r);
    have r.base == p by close();
}
void by_call(int32* p) {
    consumes envelope(p);
    produces out: cell();
} by {
    let { child: out } = unfold(envelope(p));
    have envelope(p).base == p by close();
}
"#;
        let lines = capture(|| {
            crate::surface::verify_c_sources(source, &[("witness.c", c)]).unwrap();
        });
        for expected in ["r.base == p", "envelope(p).base == p"] {
            assert!(
                lines.iter().any(|line| {
                    let fields = line.split('\t').collect::<Vec<_>>();
                    fields[0] == "same" && fields[4] == "unfold" && fields[7] == expected
                }),
                "{expected}: {lines:#?}"
            );
        }
    }

    #[test]
    fn an_unfolded_struct_range_keeps_its_declared_stride() {
        let records = round_trip_records(
            "struct_span.md",
            r#"
```c filename=span.c
struct pair { unsigned long first; unsigned long second; };
void inspect(struct pair *p, int32 n) { (void)p; (void)n; }
```
```click
verifying "span.c";
resource span(p: struct pair*, n: int32) {
    owns p[0..n];
}
void inspect(struct pair* p, int32 n) {
    requires 0 <= n;
    owns span(p, n);
} by {
    unfold(span(p, n));
    have viewable(p[0..n]) by close();
    fold(span(p, n));
    step_until(function.exit);
    close();
}
```
```expect
pass
```
"#,
        );
        assert!(
            records
                .iter()
                .any(|row| row[2] == "MemoryLoadable" && row[7] == "viewable(p[0..n])"),
            "{records:#?}"
        );
        assert!(records.iter().all(|row| row[0] == "same"), "{records:#?}");
    }

    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: audit the intermediate goals of three variadic call proofs"]
    #[test]
    fn rewritten_format_fields_and_output_lengths_round_trip() {
        for (name, source, marker) in [
            (
                "an_integer_stated_body_fact_assembles_a_c_string_view.md",
                include_str!(
                    "../../../mdtests/an_integer_stated_body_fact_assembles_a_c_string_view.md"
                ),
                "buffer_fields(",
            ),
            (
                "snprintf_with_a_literal_format_states_each_character.md",
                include_str!(
                    "../../../mdtests/snprintf_with_a_literal_format_states_each_character.md"
                ),
                "output_byte(",
            ),
            (
                "snprintf_call_map_names_a_local_c_string.md",
                include_str!("../../../mdtests/snprintf_call_map_names_a_local_c_string.md"),
                "output_size(",
            ),
        ] {
            let records = round_trip_records(name, source);
            assert!(
                records
                    .iter()
                    .any(|row| row[4] == "rewrite" && row[6].contains(marker)),
                "{name} did not exercise {marker}"
            );
            for row in records {
                assert_eq!(row[0], "same", "{name}: {row:#?}");
            }
        }
    }

    #[test]
    fn a_defined_byte_read_keeps_its_computed_index() {
        let records = round_trip_records(
            "snprintf_counts_the_characters_that_do_not_fit.md",
            include_str!("../../../mdtests/snprintf_counts_the_characters_that_do_not_fit.md"),
        );
        let indexed = records
            .iter()
            .filter(|row| {
                row[2] == "implies/MemoryReadDefined"
                    && row[6]
                        .contains("defined(buf[(statement(0).call(snprintf, 0).result as uint64)])")
            })
            .collect::<Vec<_>>();
        assert!(!indexed.is_empty(), "{records:#?}");
        assert!(indexed.iter().all(|row| row[0] == "same"), "{indexed:#?}");
    }

    #[test]
    fn a_disjoint_address_or_uses_the_base_as_written() {
        let records = round_trip_records(
            "disjoint_address.md",
            r#"
```c filename=tag.c
struct node { unsigned long word; };
void mark(struct node *node, struct node *child) { node->word |= 1; }
```
```click
verifying "tag.c";
void mark(struct node* node, struct node* child) {
    owns node->word;
    requires (address(child) & 1u64) == 0u64;
    requires node->word == (address(child) | (node->word & 1u64));
    ensures true;
} by {
    step_until(function.exit);
    have node->word == (at(function.entry, node->word) | 1u64) by close();
    have node->word == (address(child) | 1u64) by {
        rewrite(node->word, at(function.entry, node->word) | 1u64);
        deduce(
            (address(child) & 1u64) == 0u64,
            at(function.entry, node->word) == (address(child) | (at(function.entry, node->word) & 1u64))
        );
    }
}
```
"#,
        );
        assert!(records.iter().any(|row| row[4] == "apply"), "{records:#?}");
        assert!(records.iter().all(|row| row[0] == "same"), "{records:#?}");
    }

    #[test]
    fn a_constructor_keeps_its_pointer_cast_from_a_recorded_word() {
        let records = round_trip_records(
            "constructor_pointer_cast.md",
            r#"
```c filename=masked_null.c
struct node { unsigned long word; };
void inspect(struct node *node) { (void)node; }
```
```click
verifying "masked_null.c";
spec enum Label { At(struct node*) }
function label(ptr: struct node*) -> Label { Label::At(ptr) }
void inspect(struct node* node) {
    views node->word;
    requires ((node->word & ~3u64) as (struct node *)) != 0;
    ensures ((node->word & ~3u64) as (struct node *)) != 0;
} by {
    step_until(function.exit);
    have ((node->word & ~3u64) as (struct node *)) != 0 by close();
    reveal(label((node->word & ~3u64) as (struct node *)));
    close();
}
```
```expect
pass
```
"#,
        );
        assert!(
            records.iter().any(|record| record[0] == "same"
                && record[2] == "equal:algebraic"
                && record[4] == "reveal"
                && record[7].contains("Label::At")),
            "{records:#?}"
        );
    }

    #[test]
    fn rewriting_the_boolean_guard_selects_the_cast_result() {
        let records = round_trip_records(
            "rewritten_boolean_guard.md",
            r#"
```click
theorem cast_guard(a: int32*, b: int32*, other: Bool) {
    requires address(a) == address(b);
    ensures 1 == (if address(a) == address(b) { true } else { other }) as int32 by {
        rewrite(address(a), address(b));
        close();
    }
}
```
```expect
pass
```
"#,
        );
        assert!(
            records
                .iter()
                .any(|row| row[4] == "rewrite" && row[7] == "true"),
            "{records:#?}"
        );
        assert!(records.iter().all(|row| row[0] == "same"), "{records:#?}");
    }

    #[test]
    fn a_null_test_raises_the_pointer_cast_from_its_recorded_word() {
        let records = round_trip_records(
            "masked_null.md",
            r#"
```c filename=masked_null.c
struct node { unsigned long word; };
void inspect(struct node *node) { (void)node; }
```
```click
verifying "masked_null.c";
void inspect(struct node* node) {
    views node->word;
    requires ((node->word & ~3u64) as (struct node *)) != 0;
    ensures ((node->word & ~3u64) as (struct node *)) != 0;
} by {
    step_until(function.exit);
    have ((node->word & ~3u64) as (struct node *)) != 0 by close();
    close();
}
```
```expect
pass
```
"#,
        );
        assert!(
            records.iter().any(|row| row[2] == "condition:AddressEqual"
                && row[6].contains("18446744073709551612u64")),
            "{records:#?}"
        );
        assert!(records.iter().all(|row| row[0] == "same"), "{records:#?}");
    }

    #[test]
    fn a_thin_pointer_rewrite_preserves_an_unrelated_slice_value() {
        let records = round_trip_records(
            "rewrite_slice_provenance.md",
            r#"
```click
import click::rust::slice;
function extent(s: Slice<uint8>) -> Integer { to_integer(slice::len(s)) }
function probe(p: uint8*) -> Integer { 0 }
theorem unrelated_origin(s: Slice<uint8>, q: uint8*) {
    requires 2u64 <= slice::len(s);
    requires slice::as_ptr(s) + 1u64 == q;
    requires extent(s) == probe(q);
    ensures extent(s) == probe(slice::as_ptr(s) + 1u64) by {
        rewrite(slice::as_ptr(s) + 1u64, q);
        close();
    }
}
```
```expect
pass
```
"#,
        );
        let rewritten = records
            .iter()
            .find(|row| row[1] == "goal" && row[4] == "rewrite");
        let rewritten = rewritten.unwrap_or_else(|| panic!("{records:#?}"));
        assert_eq!(rewritten[0], "same", "{rewritten:#?}");
        assert_eq!(rewritten[7], "extent(s) == probe(q)", "{rewritten:#?}");
    }

    #[test]
    fn rewrite_of_a_masked_word_to_null_raises_as_true() {
        let records = round_trip_records(
            "rewrite_masked_word_null.md",
            r#"
```c filename=returns.c
struct node { unsigned long word; };
int returns(struct node *p) { return 0; }
```
```click
verifying "returns.c";
int32 returns(struct node* p) {
    views p->word;
    requires p->word == 0u64;
    ensures result == 0;
} by {
    step_until(function.exit);
    have ((p->word & ~3) as (struct node *)) == 0 by {
        rewrite(p->word, 0u64);
        close();
    }
}
```
```expect
pass
```
"#,
        );
        let rewritten = records
            .iter()
            .find(|row| row[1] == "goal" && row[4] == "rewrite");
        let rewritten = rewritten.unwrap_or_else(|| panic!("{records:#?}"));
        assert_eq!(rewritten[0], "same", "{rewritten:#?}");
        assert_eq!(rewritten[7], "true", "{rewritten:#?}");
    }

    #[test]
    fn a_numeric_pointer_address_raises_from_the_masked_word() {
        let c = include_str!("../../../examples/marked-linked-list/list_next.c");
        let source = r#"
import click::integer;
verifying "list_next.c";
resource marked_list(node: struct node*) {
    if node != 0 {
        owns allocation(node, sizeof(struct node));
        owns *node;
        fact aligned(node, 8);
        let next: struct node* where aligned(next, 8)
            and node->word == address(next) + (node->word & 1)
            and ((node->word & ~1) as (struct node *)) == next;
        owns marked_list(next);
    }
}
struct node* list_next(struct node* node) {
    requires node != 0;
    views marked_list(node);
    ensures address(result) == (node->word & ~1);
    ensures aligned(result, 8);
} by {
    observe(marked_list(node));
    step_until(function.exit);
    have address(result) == (node->word & ~1) by {
        deduce(aligned(result, 8), node->word == address(result) + (node->word & 1));
    }
}
"#;
        let lines = capture(|| {
            crate::surface::verify_c_sources(source, &[("list_next.c", c)]).unwrap();
        });
        let addresses = lines
            .iter()
            .map(|line| line.split('\t').collect::<Vec<_>>())
            .filter(|fields| fields[6].contains("$integer-address("))
            .collect::<Vec<_>>();
        assert!(!addresses.is_empty(), "{lines:#?}");
        assert!(
            addresses
                .iter()
                .all(|fields| fields[0] == "same" && fields[7].contains("as Pointer")),
            "{addresses:#?}"
        );
    }

    #[test]
    fn a_returned_witness_stays_bound_when_the_resource_is_observed() {
        let records = round_trip_records(
            "returned_resource_witness.md",
            r#"
```c filename=client.c
struct node { unsigned long word; };
void pass(struct node *p) { return; }
void inspect(struct node *p) { pass(p); }
```
```click
verifying "client.c";
resource chain(p: struct node*) {
    if p != 0 {
        owns *p;
        let next: struct node* where aligned(next, 8)
            and p->word == address(next) + (p->word & 1u64)
            and ((p->word & ~1u64) as (struct node*)) == next;
        owns chain(next);
    }
}
void pass(struct node* p) {
    requires p != 0;
    owns chain(p);
}
void inspect(struct node* p) {
    requires p != 0;
    owns chain(p);
} by {
    step();
    have exists (tail: struct node*) { contains(chain(p), chain(tail)) } by {
        let child = obtain(exists (next: struct node*) { contains(chain(p), chain(next)) });
        witness(child);
        close();
    }
    observe(chain(p));
}
```
```expect
pass
```
"#,
        );
        assert!(
            records.iter().any(|row| {
                row[4] == "step"
                    && row[2] == "exists/ResourceContains"
                    && row[7].contains("contains(chain(p), chain(next))")
            }),
            "{records:#?}"
        );
        assert!(records.iter().all(|row| row[0] == "same"), "{records:#?}");
    }

    #[test]
    fn a_bare_unfold_names_its_selected_witness() {
        let c = "struct node { unsigned long word; };\nvoid inspect(struct node *p) { return; }";
        let source = r#"verifying "inspect.c";
resource chain(p: struct node*) {
    if p != 0 {
        owns *p;
        let next: struct node* where aligned(next, 8)
            and p->word == address(next) + (p->word & 1u64)
            and ((p->word & ~1u64) as (struct node*)) == next;
        owns chain(next);
    }
}
void inspect(struct node* p) {
    requires p != 0;
    owns chain(p);
} by {
    unfold(chain(p));
    have contains(chain(p), chain(chain(p).next)) by close();
    fold(chain(p));
}
"#;
        let lines = capture(|| {
            crate::surface::verify_c_sources(source, &[("inspect.c", c)]).unwrap();
        });
        let containment = lines
            .iter()
            .map(|line| line.split('\t').collect::<Vec<_>>())
            .find(|fields| fields[2] == "ResourceContains");
        let containment = containment.unwrap_or_else(|| panic!("{lines:#?}"));
        assert_eq!(containment[0], "same", "{containment:#?}");
        assert_eq!(containment[7], "contains(chain(p), chain(chain(p).next))");
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: audits a complete tree traversal proof"]
    fn a_constructor_pointer_cast_can_name_a_saved_word_address() {
        let records = round_trip_records(
            "rb_next_rejects_a_dropped_context.md",
            include_str!("../../../mdtests/rb_next_rejects_a_dropped_context.md"),
        );
        let casts = records
            .iter()
            .filter(|row| {
                row[2] == "equal:algebraic"
                    && row[7].contains("RbTree::Node(")
                    && row[7].contains("let saved_pointer: Pointer")
            })
            .collect::<Vec<_>>();
        assert!(!casts.is_empty(), "{records:#?}");
        assert!(casts.iter().all(|row| row[0] == "same"), "{casts:#?}");
    }

    #[test]
    fn a_refold_binds_the_closed_bodys_private_witness() {
        let records = round_trip_records(
            "named_witness_only_resource_refolds.md",
            include_str!("../../../mdtests/named_witness_only_resource_refolds.md"),
        );
        let refold = records
            .iter()
            .find(|row| row[1] == "fact" && row[4] == "fold");
        let refold = refold.unwrap_or_else(|| panic!("{records:#?}"));
        assert_eq!(refold[0], "same", "{refold:#?}");
        assert!(refold[7].contains("exists (cell:"), "{refold:#?}");
    }

    #[test]
    fn an_aggregate_containment_range_uses_the_declared_record_stride() {
        let records = round_trip_records(
            "aggregate_array_view_explicit_transport_crosses_a_separated_store.md",
            include_str!(
                "../../../mdtests/aggregate_array_view_explicit_transport_crosses_a_separated_store.md"
            ),
        );
        let contains = records
            .iter()
            .find(|row| row[2] == "ResourceContains" && row[6].contains("memory(owner[0..2])"));
        let contains = contains.unwrap_or_else(|| panic!("{records:#?}"));
        assert_eq!(contains[0], "same", "{contains:#?}");
    }

    #[test]
    fn a_theorems_record_range_keeps_its_parameter_layout() {
        let records = round_trip_records(
            "generic_pointer_struct_parameters.md",
            include_str!("../../../mdtests/generic_pointer_struct_parameters.md"),
        );
        let ranges = records
            .iter()
            .filter(|row| {
                row[1] == "goal" && row[2] == "ResourceContains" && row[11].contains("(in padded)")
            })
            .collect::<Vec<_>>();
        assert!(!ranges.is_empty(), "{records:#?}");
        assert!(
            ranges
                .iter()
                .all(|row| row[0] == "same" && row[7].contains("memory(p[0..4])")),
            "{ranges:#?}"
        );
    }

    #[test]
    fn a_member_range_raises_through_its_own_pointer() {
        let records = round_trip_records(
            "folding_a_member_pointer_inside_its_subobject.md",
            include_str!("../../../mdtests/folding_a_member_pointer_inside_its_subobject.md"),
        );
        let contains = records
            .iter()
            .find(|row| row[2] == "ResourceContains" && row[4] == "unfold");
        let contains = contains.unwrap_or_else(|| panic!("{records:#?}"));
        assert_eq!(contains[0], "same", "{contains:#?}");
        assert_eq!(contains[7], "contains(one(q), memory(q[0..1]))");
    }

    #[test]
    fn a_named_viewable_range_keeps_its_saved_end() {
        let records = round_trip_records(
            "iterated_ownership_released_cells_feed_an_external_claim.md",
            include_str!(
                "../../../mdtests/iterated_ownership_released_cells_feed_an_external_claim.md"
            ),
        );
        let ranges = records
            .iter()
            .filter(|row| row[2] == "MemoryLoadable" && row[6].contains("old(gap.next)"))
            .collect::<Vec<_>>();
        assert!(!ranges.is_empty(), "{records:#?}");
        assert!(
            ranges.iter().all(|row| {
                row[0] == "same" && row[7].contains("memory(data[(a + 1)..gap.next])")
            }),
            "{ranges:#?}"
        );
    }

    #[test]
    fn a_viewable_range_counts_from_the_saved_loop_bound() {
        let records = round_trip_records(
            "loop_entry_memory_capture_countdown.md",
            include_str!("../../../mdtests/loop_entry_memory_capture_countdown.md"),
        );
        let range = records
            .iter()
            .find(|row| row[2] == "MemoryLoadable" && row[6].contains("at(loop(0).head, n) - 1"))
            .unwrap_or_else(|| panic!("{records:#?}"));
        assert_eq!(range[0], "same", "{range:#?}");
        assert_eq!(range[7], "viewable(p[0..n])");
    }

    #[test]
    fn a_viewable_range_uses_the_link_read_that_supplied_its_base() {
        let c = r#"
struct node { int value; struct node *next; };
struct holder { struct node *head; };
void advance(struct holder *list) { list->head = list->head->next; }
"#;
        let source = r#"verifying "next.c";
resource leaf(p: struct node*) {
    field value: int32;
    owns allocation(p, sizeof(struct node));
    owns *p;
    fact p->value == value;
}
resource link(p: struct node*) {
    field value: int32;
    owns *p;
    owns tail: leaf(p->next);
    fact tail.value == value;
}
void advance(struct holder* list) {
    owns list->head;
    consumes previous: link(list->head);
    produces next: leaf(list->head);
    ensures next.value == old(previous.value);
    ensures 1 == 1;
} by {
    let { tail: next } = unfold(previous);
    step_until(function.exit);
    unfold(next);
    let next = fold(leaf(list->head), {value: old(previous.value)});
    close();
}
"#;
        let lines = capture(|| {
            crate::surface::verify_c_sources(source, &[("next.c", c)]).unwrap();
        });
        let range = lines.iter().find(|line| {
            line.contains("\tMemoryLoadable\t") && line.contains("old(list->head->next)")
        });
        let range = range.unwrap_or_else(|| panic!("{lines:#?}"));
        assert!(range.starts_with("same\t"), "{range}");
        assert!(range.contains("\tviewable(memory(old("), "{range}");
    }

    #[test]
    fn observing_a_private_child_publishes_an_existential_containment_fact() {
        let c = r#"
struct node { unsigned long word; };
void inspect(struct node *p) { }
"#;
        let source = r#"verifying "node.c";
resource chain(p: struct node*) {
    if p != 0 {
        owns allocation(p, sizeof(struct node));
        owns *p;
        let next: struct node* where aligned(next, 8)
            and p->word == address(next) + (p->word & 1)
            and ((p->word & ~1) as (struct node *)) == next;
        owns chain(next);
    }
}
void inspect(struct node* p) {
    requires p != 0;
    views chain(p);
    ensures 1 == 1;
} by {
    observe(chain(p));
    have exists (child: struct node*) { contains(chain(p), chain(child)) } by close();
    let child = obtain(exists (link: struct node*) { contains(chain(p), chain(link)) });
    have contains(chain(p), chain(child)) by close();
}
"#;
        let lines = capture(|| {
            crate::surface::verify_c_sources(source, &[("node.c", c)]).unwrap();
        });
        for tactic in ["observe", "have"] {
            assert!(
                lines.iter().any(|line| {
                    let fields = line.split('\t').collect::<Vec<_>>();
                    fields[0] == "same"
                        && fields[2] == "exists/ResourceContains"
                        && fields[4] == tactic
                        && fields[7].contains("contains(chain(p), chain(")
                }),
                "{lines:#?}"
            );
        }
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: verifies a resource-bearing loop"]
    fn fields_reached_through_saved_pointers_round_trip_as_viewable() {
        let records = round_trip_records(
            "equal_object_origins_frame_neighbor_fields.md",
            include_str!("../../../mdtests/equal_object_origins_frame_neighbor_fields.md"),
        );
        let ranges: Vec<_> = records
            .iter()
            .filter(|fields| fields[2] == "MemoryLoadable" && fields[6].contains("byte_offset"))
            .collect();
        assert_eq!(ranges.len(), 4, "{records:#?}");
        assert!(
            ranges
                .iter()
                .all(|fields| fields[0] == "same" && fields[7].contains("byte_offset")),
            "{ranges:#?}"
        );
    }

    #[test]
    fn a_saved_pointer_range_round_trips_with_its_symbolic_endpoints() {
        let records = round_trip_records(
            "arena_prefix_free_reads_region_arena.md",
            include_str!("../../../mdtests/arena_prefix_free_reads_region_arena.md"),
        );
        let range = records.iter().find(|fields| {
            fields[2] == "MemoryLoadable"
                && fields[4] == "unfold"
                && fields[6].contains("region->arena->data + s")
        });
        let range = range.unwrap_or_else(|| panic!("{records:#?}"));
        assert_eq!(range[0], "same", "{range:#?}");
        assert!(range[7].contains("[s..e]"), "{range:#?}");
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: verifies a resource-bearing loop"]
    fn saved_pointer_ranges_preserve_historical_bounds_and_empty_spans() {
        let records = round_trip_records(
            "empty_loop_footprint_preserves_nested_read_transport.md",
            include_str!(
                "../../../mdtests/empty_loop_footprint_preserves_nested_read_transport.md"
            ),
        );
        for (original, raised) in [
            ("old(arena->occupied)", "[0..old(arena->capacity)]"),
            ("old(arena->data) + i", "[i..i]"),
        ] {
            let range = records.iter().find(|fields| {
                fields[2] == "MemoryLoadable"
                    && fields[4] == "unfold"
                    && fields[6].contains(original)
            });
            let range = range.unwrap_or_else(|| panic!("{records:#?}"));
            assert_eq!(range[0], "same", "{range:#?}");
            assert!(range[7].contains(raised), "{range:#?}");
        }
    }

    #[test]
    fn a_fixed_span_round_trips_through_a_symbolically_shifted_saved_pointer() {
        let records = round_trip_records(
            "owned_range_fact_across_a_preserved_pointer_call.md",
            include_str!("../../../mdtests/owned_range_fact_across_a_preserved_pointer_call.md"),
        );
        let range = records.iter().find(|fields| {
            fields[2] == "MemoryLoadable"
                && fields[4] == "unfold"
                && fields[6].contains("old(box->p) + k")
        });
        let range = range.unwrap_or_else(|| panic!("{records:#?}"));
        assert_eq!(range[0], "same", "{range:#?}");
        assert!(range[7].contains("+ k))[0..1]"), "{range:#?}");
    }

    #[test]
    fn a_range_ending_at_a_call_result_round_trips() {
        let records = round_trip_records(
            "a_written_viewable_range_states_its_span_in_the_signed_spelling.md",
            include_str!(
                "../../../mdtests/a_written_viewable_range_states_its_span_in_the_signed_spelling.md"
            ),
        );
        let range = records.iter().find(|fields| {
            fields[2] == "MemoryLoadable"
                && fields[4] == "step"
                && fields[6].contains(".call(prefix, 0).result")
        });
        let range = range.unwrap_or_else(|| panic!("{records:#?}"));
        assert_eq!(range[0], "same", "{range:#?}");
        assert!(range[7].starts_with("viewable(memory(a[0.."), "{range:#?}");
    }

    #[test]
    fn bytes_of_a_static_struct_array_round_trip() {
        let records = raised_round_trips(
            "static_struct_array_byte_reads.md",
            r#"
```c filename=counter.c
#include <stdint.h>
struct counter { int32_t value; uint8_t name; };
struct counter counters[] = {{10, 97}, {20, 98}};
int lookup(void) { return counters[0].name; }
```
```click
verifying "counter.c";

int32 lookup() {
    requires counters[0].name == 97;
    requires counters[1].name == 98;
    ensures result == 97;
    ensures counters[1].name == 98;
}
```
"#,
        );
        let byte_reads: Vec<_> = records
            .iter()
            .filter(|(_, raised)| raised.contains("load<uint8>") && raised.contains("counters"))
            .collect();
        assert_eq!(byte_reads.len(), 2, "{records:#?}");
        assert!(
            byte_reads.iter().all(|(outcome, _)| outcome == "same"),
            "{byte_reads:#?}"
        );
    }

    #[test]
    fn a_pointer_rewritten_to_null_raises_as_a_null_test() {
        let records = round_trip_records(
            "rewritten_null.md",
            r#"
```click
spec enum Part { Empty, Full(int32*) }
function root(tree: Part) -> int32* {
    match tree { Part::Empty => 0, Part::Full(p) => p }
}
theorem empty_root(p: int32*) {
    requires p == 0;
    ensures root(Part::Empty) == p by {
        reveal(root(Part::Empty));
        rewrite(root(Part::Empty), 0);
        close();
    }
}
```
"#,
        );
        assert!(
            records
                .iter()
                .any(|row| { row[0] == "same" && row[4] == "rewrite" && row[7] == "p == 0" }),
            "{records:#?}"
        );
    }

    #[test]
    fn a_defined_read_rewritten_to_null_round_trips_as_false() {
        let records = round_trip_records(
            "pointer_existential_deref_requires_viewable.md",
            include_str!("../../../mdtests/pointer_existential_deref_requires_viewable.md"),
        );
        let rewritten: Vec<_> = records
            .iter()
            .filter(|fields| fields[1] == "goal" && fields[4] == "rewrite")
            .collect();
        assert!(!rewritten.is_empty(), "{records:#?}");
        assert!(
            rewritten
                .iter()
                .all(|fields| fields[0] == "same" && fields[7] == "false"),
            "{rewritten:#?}"
        );
    }

    #[test]
    fn implicit_return_model_match_names_the_folded_field() {
        for (name, text, expected) in [
            (
                "open_scope_model_match_terminal.md",
                include_str!("../../../mdtests/open_scope_model_match_terminal.md"),
                2,
            ),
            (
                "open_scope_model_match_rejects_bad_arm.md",
                include_str!("../../../mdtests/open_scope_model_match_rejects_bad_arm.md"),
                1,
            ),
        ] {
            let records = round_trip_records(name, text);
            let outcomes = records
                .iter()
                .filter(|fields| {
                    fields[2] == "equal:algebraic" && fields[4] == "have" && fields[5] == "smart"
                })
                .collect::<Vec<_>>();
            assert_eq!(outcomes.len(), expected, "{name}: {records:?}");
            for outcome in outcomes {
                assert_eq!(outcome[0], "same", "{name}: {outcome:?}");
                assert_eq!(outcome[7], "c.model == old(c.model)", "{name}: {outcome:?}");
            }
        }
    }

    #[test]
    fn revealed_predicates_round_trip_explicit_count_arguments() {
        let records = round_trip_records(
            "authority_predicate_precondition_preserves_count.md",
            include_str!("../../../mdtests/authority_predicate_precondition_preserves_count.md"),
        );
        let predicate_facts = records
            .iter()
            .filter(|fields| fields[4] == "reveal" && fields[6].contains("valid_pool"))
            .collect::<Vec<_>>();
        assert_eq!(predicate_facts.len(), 3, "{records:#?}");
        assert!(
            predicate_facts.iter().all(|fields| fields[0] == "same"),
            "{predicate_facts:#?}"
        );
    }

    #[test]
    fn predicates_keep_count_arguments_at_the_same_program_point() {
        let records = round_trip_records(
            "predicate_retains_an_explicit_population_count.md",
            include_str!("../../../mdtests/predicate_retains_an_explicit_population_count.md"),
        );
        assert!(
            records.iter().any(|fields| {
                fields[0] == "same"
                    && fields[4] == "have"
                    && fields[7].contains("one((old(count(ticket(owner))) + 1))")
            }),
            "{records:#?}"
        );
        assert!(
            records.iter().all(|fields| fields[0] == "same"),
            "{records:#?}"
        );
    }

    #[test]
    fn declared_iterated_clause_containment_round_trips() {
        let name = "iterated_ownership_released_cells_feed_an_external_claim.md";
        let records = round_trip_records(
            name,
            include_str!(
                "../../../mdtests/iterated_ownership_released_cells_feed_an_external_claim.md"
            ),
        );
        let outcome = records.iter().find(|fields| {
            fields[2] == "ResourceContains"
                && fields[6].starts_with("contains(arena_cells(data, occupied, capacity), forall ")
        });
        let outcome = outcome.expect("call should publish containment of the iterated clause");
        assert_eq!(outcome[0], "same", "{outcome:?}");
        assert!(
            outcome[7].contains("arena_cells(data, occupied, capacity)[..]"),
            "{outcome:?}"
        );
    }

    #[test]
    fn mutex_guard_containment_round_trips() {
        for (name, text) in [
            (
                "mutex_guard_direct_contract.md",
                include_str!("../../../mdtests/mutex_guard_direct_contract.md"),
            ),
            (
                "mutex_guard_abstract_matched_body.md",
                include_str!("../../../mdtests/mutex_guard_abstract_matched_body.md"),
            ),
            (
                "authority_verified_helper_borrows_guard.md",
                include_str!("../../../mdtests/authority_verified_helper_borrows_guard.md"),
            ),
        ] {
            let records = round_trips(name, text);
            let guards = records
                .iter()
                .filter(|(_, fact)| fact.starts_with("contains(") && fact.contains("mutex_guard("))
                .collect::<Vec<_>>();
            assert!(!guards.is_empty(), "{name}: {records:?}");
            assert!(
                guards.iter().all(|(outcome, _)| outcome == "same"),
                "{name}: {guards:?}"
            );
        }
    }

    #[test]
    fn mutex_live_footprints_round_trip_after_destruction() {
        let records = round_trip_records(
            "mutex_use_mixed.md",
            include_str!("../../../mdtests/mutex_use_mixed.md"),
        );
        let lifetimes = records
            .iter()
            .filter(|fields| fields[2] == "ResourceContains" && fields[6].contains("mutex_live("))
            .collect::<Vec<_>>();
        assert!(lifetimes.len() >= 3, "{records:?}");
        assert!(
            lifetimes.iter().all(|fields| fields[0] == "same"),
            "{lifetimes:?}"
        );
        assert!(
            lifetimes
                .iter()
                .any(|fields| { fields[4] == "have" && fields[7].contains(".entry, mutex_live(") }),
            "{lifetimes:?}"
        );
    }

    #[test]
    fn rewritten_ieee_inequalities_round_trip_in_both_polarities() {
        let records = round_trip_records(
            "float_inequality_keeps_polarity.md",
            include_str!("../../../mdtests/float_inequality_keeps_polarity.md"),
        );
        let outcomes = records
            .iter()
            .filter(|fields| {
                fields[1] == "goal"
                    && matches!(
                        fields[2].as_str(),
                        "condition:Float32" | "condition:Float64"
                    )
                    && fields[4] == "rewrite"
            })
            .map(|fields| fields[0].as_str())
            .collect::<Vec<_>>();
        assert_eq!(outcomes, ["same"; 6], "{records:#?}");
    }

    #[test]
    fn type_evidence_for_a_null_pointer_round_trips_at_its_carrier_type() {
        let records = round_trip_records(
            "nullable.md",
            r#"
```c filename=nullable.c
struct node { int32 value; };
int32 example(void) { return 0; }
```
```click
verifying "nullable.c";

spec enum NodeRef { Empty, At(struct node*), }
resource nullable(p: struct node*) {
    field model: NodeRef;
    match model {
        NodeRef::Empty => { fact p == 0; },
        NodeRef::At(q) => { fact p == q; },
    }
}
int32 example() { ensures result == 0; } by {
    let cell = fold(nullable(0), { model: NodeRef::Empty });
    unfold(cell);
    step();
}
```
"#,
        );
        let receipt = records.iter().find(|fields| {
            fields[2] == "predicate" && fields[4] == "unfold" && fields[6] == "is_a<struct node>(0)"
        });
        let receipt = receipt.unwrap_or_else(|| panic!("{records:#?}"));
        assert_eq!(receipt[0], "same", "{receipt:#?}");
        assert!(receipt[7].contains("0 as (int32 *)"), "{receipt:#?}");
    }

    /// A null pointer in a constructor's pointer field raises as the literal
    /// `0` source writes there, which lowers to the field type's null. It
    /// raised as an `int32` zero value, which also prints `0` but does not
    /// fit the field, so the constructor lowered to no path.
    #[test]
    fn a_null_constructor_pointer_field_round_trips() {
        let text = r#"
```c filename=keep.c
int32 keep(int32* p) {
    return 0;
}
```
```click
verifying "keep.c";
spec enum Link {
    End,
    Node(int32*, int32*, int32),
}

int32 keep(int32* p) {
    ensures result == 0;
} by {
    have Link::Node(p, 0, 1) != Link::End by close();
    step();
}
```
"#;
        let records = round_trip_records("keep.md", text);
        let constructor = records
            .iter()
            .filter(|fields| fields[6].contains("Link::Node"))
            .map(|fields| (fields[0].as_str(), fields[7].as_str()))
            .collect::<Vec<_>>();
        assert_eq!(
            constructor,
            [("same", "not Link::Node(p, 0, 1) == Link::End()")],
            "{records:?}"
        );
    }

    #[test]
    fn a_constructor_pointer_field_keeps_its_parameter_struct_cast() {
        let records = round_trip_records(
            "model_pointer_c_calls_accept_known_null.md",
            include_str!("../../../mdtests/model_pointer_c_calls_accept_known_null.md"),
        );
        let constructor = records.iter().find(|fields| {
            fields[2] == "equal:algebraic"
                && fields[4] == "step"
                && fields[6].starts_with("held.model == NodeRef::At(")
        });
        let constructor = constructor.unwrap_or_else(|| panic!("{records:#?}"));
        assert_eq!(constructor[0], "same", "{constructor:#?}");
        assert!(
            constructor[7].contains("p as (struct model_node *)"),
            "{constructor:#?}"
        );
    }

    /// A `have` beside a match binder: `byte_offset` over a recorded call
    /// result keeps its placeholder C operand through binder substitution,
    /// so the fact lowers and round-trips.
    #[test]
    fn a_byte_offset_over_a_call_result_round_trips_beside_a_match_binder() {
        let lines = round_trips(
            "a_byte_offset_over_a_call_result_beside_a_match_binder.md",
            include_str!(
                "../../../mdtests/a_byte_offset_over_a_call_result_beside_a_match_binder.md"
            ),
        );
        assert!(
            lines
                .iter()
                .any(|(outcome, original)| outcome == "same" && original.contains("== v")),
            "{lines:#?}"
        );
        assert!(
            lines.iter().all(|(outcome, _)| outcome != "unlowered"),
            "{lines:#?}"
        );
    }

    /// A pure proof's `match` arm binds a pointer, an Integer and an
    /// algebraic payload. Each raises by the name the arm gives it, as in a
    /// program proof, so every fact about them round-trips.
    #[test]
    fn pure_match_payloads_raise_by_their_arm_names() {
        let lines = round_trips(
            "pure_match_payloads.md",
            "```click\n\
             spec enum Shade { Red, Black }\n\
             spec enum Link { Empty, Hold(int32*, Integer, Shade) }\n\
             theorem link_self(item: Link) {\n\
             ensures item == item by {\n\
             match item {\n\
             Link::Empty => { close(); },\n\
             Link::Hold(pointer, count, shade) => {\n\
             rewrite(item, Link::Hold(pointer, count, shade)); close();\n\
             },\n\
             }\n\
             }\n\
             }\n\
             ```\n\
             ```expect\npass\n```\n",
        );
        assert!(
            lines
                .iter()
                .any(|(_, fact)| fact.contains("Link::Hold(pointer, count, shade)")),
            "{lines:#?}"
        );
        assert!(
            lines.iter().all(|(outcome, _)| outcome == "same"),
            "{lines:#?}"
        );
    }

    /// A proof names `p[i]` for the `i` saved at a statement exit, after `i` has moved
    /// on. That index is a call's result, so the element's memory is
    /// `p[region(1).result]`, as a proof writes it, and lowers back.
    #[test]
    fn a_parameter_element_at_a_saved_index_raises_by_its_index_name() {
        let text = "```c filename=pick.c\n\
             int32 pick(void);\n\
             void bump(int32 *p) { int32 i; i = pick(); p[i] = 5; i = i + 1; }\n\
             ```\n\
             ```click\n\
             verifying \"pick.c\";\n\
             extern int32 pick() { ensures result == 0; }\n\
             void bump(int32 *p) {\n\
             consumes p[0..2];\n\
             } by {\n\
             step(); step(); step(); step();\n\
             let stored = statement(2).exit;\n\
             step();\n\
             have at(stored, i) != i by close();\n\
             have separate(memory(p[at(stored, i)]), memory(p[i])) by {\n\
             apply(click::separation::separate_elements(p, at(stored, i), i));\n\
             }\n\
             }\n\
             ```\n\
             ```expect\npass\n```\n";
        let lines = raised_round_trips("pick.md", text);
        assert!(
            lines.iter().any(|(outcome, raised)| outcome == "same"
                && raised.contains("memory(p[statement(1).call(pick, 0).result])")),
            "{lines:#?}"
        );
        assert!(
            lines.iter().all(|(outcome, _)| outcome != "unraised"),
            "{lines:#?}"
        );
    }

    /// An element of a static array at an index the kernel introduced (`j`
    /// after a loop) raises as the array's storage stepped by the index the
    /// source names, and lowers back to the same base and scaled offset. It
    /// used to embed the raw address, whose index printed as `…`.
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 6s in the parallel gate"]
    fn a_static_array_element_at_a_loop_index_raises_its_index() {
        let lines = raised_round_trips(
            "a_static_array_read_at_a_loop_index_expands.md",
            include_str!("../../../mdtests/a_static_array_read_at_a_loop_index_expands.md"),
        );
        let element = |raised: &str| raised.contains(".storage()") && raised.contains("+ j");
        assert!(
            lines.iter().any(|(_, raised)| element(raised)),
            "{lines:#?}"
        );
        assert!(
            lines
                .iter()
                .filter(|(_, raised)| element(raised))
                .all(|(outcome, _)| outcome == "same"),
            "{lines:#?}"
        );
        assert!(
            lines.iter().all(|(_, raised)| !raised.contains('…')),
            "{lines:#?}"
        );
    }

    /// A struct element's member is the element's pointer displaced by the
    /// member's offset, `byte_offset((p + i), 8)`, the form a member address
    /// raises to elsewhere.
    #[test]
    fn a_member_of_a_parameter_element_raises_as_its_byte_offset() {
        let lines = raised_round_trips(
            "symbolic_struct_range_at.md",
            include_str!("../../../mdtests/symbolic_struct_range_at.md"),
        );
        assert!(
            lines
                .iter()
                .any(|(outcome, raised)| outcome == "same"
                    && raised.contains("byte_offset((p + i), 8)")),
            "{lines:#?}"
        );
        assert!(
            lines.iter().all(|(outcome, _)| outcome != "unraised"),
            "{lines:#?}"
        );
    }

    /// A constant count of elements added to a pointer that already has an
    /// index raises as written, `(bytes + prefix) + 3`.
    #[test]
    fn a_constant_count_after_an_index_raises_as_written() {
        let lines = raised_round_trips(
            "constant_count_after_an_index.md",
            "```click\n\
             theorem suffix(bytes: uint8[], prefix: uint64) {\n\
             requires (bytes + prefix)[3] == 7;\n\
             ensures (bytes + prefix)[3] + 0 == 7 by {\n\
             have (bytes + prefix)[3] == 7;\n\
             close();\n\
             }\n\
             }\n\
             ```\n",
        );
        assert!(
            lines
                .iter()
                .any(|(outcome, raised)| outcome == "same"
                    && raised.contains("((bytes + prefix) + 3)")),
            "{lines:#?}"
        );
        assert!(
            lines.iter().all(|(outcome, _)| outcome == "same"),
            "{lines:#?}"
        );
    }

    #[test]
    fn separate_pointer_additions_round_trip_without_combining_indices() {
        let rows = round_trip_records(
            "byte_pointer_association_theorem.md",
            include_str!("../../../mdtests/byte_pointer_association_theorem.md"),
        );
        let comparisons = rows
            .iter()
            .filter(|row| row[2] == "condition:AddressEqual")
            .collect::<Vec<_>>();
        assert!(
            comparisons
                .iter()
                .any(|row| row[7].contains("((base + index) + 4)")
                    && row[7].contains("(base + (index + 4))")),
            "{comparisons:#?}"
        );
        assert!(
            comparisons.iter().all(|row| row[0] == "same"),
            "{comparisons:#?}"
        );
    }

    #[test]
    fn a_member_array_step_round_trips_after_its_index() {
        let records = round_trip_records(
            "a_loop_walking_a_member_array_stays_in_it.md",
            include_str!("../../../mdtests/a_loop_walking_a_member_array_stays_in_it.md"),
        );
        assert!(
            records.iter().any(|row| {
                row[0] == "same"
                    && row[2] == "condition:AddressEqual"
                    && row[7].contains("&(r->arr[0]) + at(loop(0).head, i) + 1")
            }),
            "{records:#?}"
        );
        assert!(records.iter().all(|row| row[0] == "same"), "{records:#?}");
    }

    #[test]
    fn a_loaded_pointer_keeps_its_unsigned_index_read() {
        let rows = round_trip_records(
            "a_field_pointer_plus_offset_indexes_as_a_pointer.md",
            include_str!("../../../mdtests/a_field_pointer_plus_offset_indexes_as_a_pointer.md"),
        );
        let comparisons = rows
            .iter()
            .filter(|row| row[2] == "or/condition:Compare(uint64 >=)")
            .collect::<Vec<_>>();
        assert!(!comparisons.is_empty(), "{rows:#?}");
        assert!(
            comparisons
                .iter()
                .all(|row| row[0] == "same" && row[7].contains("b->content + b->offset")),
            "{comparisons:#?}"
        );
    }

    /// A C++ class template's member sits at its layout's symbolic offset,
    /// `this + offsetof(L, second)`, which has no number. It raises as the
    /// member, `this->second`, which the parser lowers back to that offset.
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.6s in the parallel gate"]
    fn a_template_member_raises_as_its_address() {
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("mdtests/cpp_class_template_size_depends_on_its_arguments.md");
        let target = crate::cli::load_target_inputs(&path, None).unwrap();
        let lines = capture(|| {
            // `Pair<T>::swap`, by its exported name.
            let _ = crate::surface::verify_project_functions(
                &target.project,
                &target.inputs.program_inputs(),
                ["__cpp_q_X7_506169723c543e_I4_swap".to_string()],
            );
        });
        let lines = lines
            .iter()
            .map(|line| {
                let fields = line.split('\t').collect::<Vec<_>>();
                (fields[0].to_string(), fields[7].to_string())
            })
            .collect::<Vec<_>>();
        assert!(
            lines
                .iter()
                .any(|(outcome, raised)| outcome == "same" && raised.contains("this->second")),
            "{lines:#?}"
        );
        assert!(
            lines.iter().all(|(outcome, _)| outcome == "same"),
            "{lines:#?}"
        );
    }

    /// A pure theorem's array names an index added to a pointer that
    /// already has one, `(bytes + prefix) + suffix`, as written, and an
    /// element at an index only a function names, `xs + first(xs)`.
    #[test]
    fn nested_and_named_indices_of_a_theorem_array_raise_as_written() {
        let lines = raised_round_trips(
            "theorem_array_indices.md",
            "```click\n\
             function first(xs: int32[]) -> int32 { xs[0] }\n\
             theorem nested(bytes: uint8[], prefix: uint64, suffix: uint64) {\n\
             requires (bytes + prefix)[suffix] == 3;\n\
             ensures (bytes + prefix)[suffix] + 0 == 3 by {\n\
             have (bytes + prefix)[suffix] == 3;\n\
             close();\n\
             }\n\
             }\n\
             theorem picked(xs: int32[]) {\n\
             requires xs[first(xs)] == 3;\n\
             ensures xs[first(xs)] + 0 == 3 by {\n\
             have xs[first(xs)] == 3;\n\
             close();\n\
             }\n\
             }\n\
             ```\n\
             ```expect\npass\n```\n",
        );
        for spelling in ["((bytes + prefix) + suffix)", "(xs + first(xs)"] {
            assert!(
                lines
                    .iter()
                    .any(|(outcome, raised)| outcome == "same" && raised.contains(spelling)),
                "{spelling}: {lines:#?}"
            );
        }
        assert!(
            lines.iter().all(|(outcome, _)| outcome != "unraised"),
            "{lines:#?}"
        );
    }

    #[test]
    fn viewability_over_a_recorded_call_result_round_trips() {
        let records = round_trip_records(
            "result.md",
            r#"
```c filename=result.c
int32* echo(int32 *p) { return p; }
void caller(int32 *p) {
    int32 *copy = echo(p);
}
```
```click
verifying "result.c";
int32* echo(int32 *p) {
    views p[0..1];
    ensures viewable(result[0..1]);
}
void caller(int32 *p) {
    views p[0..1];
} by {
    step_until(function.exit);
    close();
}
```
"#,
        );
        let view = records.iter().find(|fields| {
            fields[1] == "fact" && fields[2] == "MemoryLoadable" && fields[4] == "step"
        });
        let view = view.unwrap_or_else(|| panic!("{records:#?}"));
        assert_eq!(view[0], "same", "{view:#?}");
        assert!(view[7].contains("memory(at("), "{view:#?}");
        assert!(view[7].contains(".result)[0..1]"), "{view:#?}");
    }

    #[test]
    fn a_predicate_array_argument_raises_through_its_current_version() {
        let records = round_trip_records(
            "array.md",
            r#"
```c filename=array.c
int32 fill(int32 *p) {
    int32 i = 0;
    while (i < 2) {
        if (i == 0) {
            p[0] = 7;
        }
        i = i + 1;
    }
    return p[0];
}
```
```click
verifying "array.c";
predicate first_is_seven(p: int32[]) { p[0] == 7 }
int32 fill(int32* p) {
    owns p[0..1];
    ensures result == 7;
} by {
    step_until(function.exit);
    have first_is_seven(p) by { reveal(first_is_seven(p)); close(); }
    close();
}
```
"#,
        );
        let fact = records
            .iter()
            .find(|fields| fields[1] == "fact" && fields[2] == "predicate" && fields[4] == "have");
        let fact = fact.unwrap_or_else(|| panic!("{records:#?}"));
        assert_eq!(fact[0], "same", "{fact:#?}");
        assert_eq!(fact[7], "first_is_seven(p)", "{fact:#?}");
    }

    #[test]
    fn a_pure_function_array_argument_raises_through_its_current_version() {
        let records = round_trip_records(
            "bubble_sort3_loop_permutation.md",
            include_str!("../../../mdtests/bubble_sort3_loop_permutation.md"),
        );
        assert!(
            records
                .iter()
                .any(|row| row[7].contains("permutation::count")),
            "{records:#?}"
        );
        assert!(records.iter().all(|row| row[0] == "same"), "{records:#?}");
    }

    #[test]
    fn a_tactic_output_raises_at_the_entry_of_the_call_using_it() {
        let records = round_trip_records(
            "cell.md",
            r#"
```c filename=cell.c
struct slot { int32 value; };
int32 read_slot(struct slot *p) { return p->value; }
int32 caller(struct slot *p) { return read_slot(p); }
```
```click
verifying "cell.c";
resource cell(p: struct slot*) {
    field tag: int32;
    owns p->value;
}
tactic remake(p: struct slot*) {
    consumes before: cell(p);
    produces after: cell(p);
} by {
    unfold(before);
    let after = fold(cell(p), { tag: 0 });
}
int32 read_slot(struct slot* p) {
    owns state: cell(p);
    requires p->value == 5;
    ensures result == 5;
} by {
    unfold(state);
    step();
    fold(state);
    close();
}
int32 caller(struct slot* p) {
    consumes input_cell: cell(p);
    produces output_cell: cell(p);
    requires p->value == 5;
    ensures result == 5;
} by {
    let { after: output_cell } = remake(p, { before: input_cell });
    step(read_slot, { state: output_cell });
    step_until(function.exit);
    close();
}
```
"#,
        );
        let containment = records.iter().find(|fields| {
            fields[2] == "ResourceContains"
                && fields[4] == "step"
                && fields[6].contains(".footprint")
        });
        let containment = containment.unwrap_or_else(|| panic!("{records:#?}"));
        assert_eq!(containment[0], "same", "{containment:#?}");
        assert!(
            containment[7].contains(".entry, output_cell)"),
            "{containment:#?}"
        );
    }

    #[test]
    fn a_pure_call_argument_keeps_its_struct_pointer_allocation_view() {
        let records = round_trip_records(
            "argument.md",
            r#"
```c filename=argument.c
struct node { int32 value; };
void check(struct node *node) {}
```
```click
verifying "argument.c";
function pointer_value(p: struct node*) -> int32 { if p == 0 { 0 } else { 1 } }
void check(struct node* node) {
    views *node;
    requires node != 0;
} by {
    have pointer_value((node as (uint8 *)) as (struct node *)) == 1 by {
        reveal(pointer_value((node as (uint8 *)) as (struct node *)));
        close();
    }
    step_until(function.exit);
    close();
}
```
"#,
        );
        let call = records.iter().find(|fields| {
            fields[1] == "fact" && fields[4] == "have" && fields[6] == "pointer_value(node) == 1"
        });
        let call = call.unwrap_or_else(|| panic!("{records:#?}"));
        assert_eq!(call[0], "same", "{call:#?}");
        assert!(
            call[7].contains("((node as (uint8 *)) as (struct node *))"),
            "{call:#?}"
        );
    }

    #[test]
    fn a_complete_word_cast_round_trips_at_each_selected_point() {
        let lines = round_trips(
            "a_packed_pointer_cast_keeps_its_complete_word_point.md",
            include_str!("../../../mdtests/a_packed_pointer_cast_keeps_its_complete_word_point.md"),
        );
        let casts: Vec<_> = lines
            .iter()
            .filter(|(_, fact)| fact.contains(" as (uint64 *))"))
            .collect();
        assert_eq!(casts.len(), 3, "{lines:#?}");
        assert!(
            casts.iter().all(|(result, _)| result == "same"),
            "{casts:#?}"
        );
    }

    #[test]
    fn a_rewritten_pointer_word_keeps_the_cast_provenance() {
        let records = round_trip_records(
            "a_word_pointer_fact_survives_a_store_through_an_alias.md",
            include_str!(
                "../../../mdtests/a_word_pointer_fact_survives_a_store_through_an_alias.md"
            ),
        );
        assert!(
            records.iter().any(|row| {
                row[0] == "same"
                    && row[2] == "condition:PointerEqual"
                    && row[7].contains("with_address(")
            }),
            "{records:#?}"
        );
        assert!(records.iter().all(|row| row[0] == "same"), "{records:#?}");
    }

    #[test]
    fn a_masked_word_cast_names_its_nested_read_at_the_call_effect() {
        let records = round_trip_records(
            "nested_call_word.md",
            r#"
```c filename=nested.c
void keep(unsigned long *p, unsigned long *q) {}
void outer(unsigned long **box, unsigned long *q) { keep(*box, q); }
```
```click
verifying "nested.c";
void keep(uint64 *p, uint64 *q) {
    owns p[0];
    requires ((load<uint64>(p) & ~3u64) as (uint64 *)) == q;
    ensures ((load<uint64>(p) & ~3u64) as (uint64 *)) == q;
}
void outer(uint64 **box, uint64 *q) {
    views box[0];
    owns *((*box) as (uint64 *));
    requires ((load<uint64>(*box) & ~3u64) as (uint64 *)) == q;
    ensures ((load<uint64>(*box) & ~3u64) as (uint64 *)) == q;
} by {
    step();
    have ((load<uint64>(*box) & ~3u64) as (uint64 *)) == q by close();
    have ((((load<uint64>(*box) & ~3u64) as (uint64 *)) as (uint8 *)) as (uint64 *)) == ((q as (uint8 *)) as (uint64 *)) by {
        rewrite(((load<uint64>(*box) & ~3u64) as (uint64 *)), q);
        close();
    }
    step_until(function.exit);
    close();
}
```
```expect
pass
```
"#,
        );
        let cast = records
            .iter()
            .find(|row| row[2] == "condition:PointerEqual" && row[4] == "step")
            .unwrap_or_else(|| panic!("{records:#?}"));
        assert_eq!(cast[0], "same", "{cast:#?}");
        assert!(
            cast[7].contains(".effect, ((exact(load<uint64>"),
            "{cast:#?}"
        );
        assert!(records.iter().all(|row| row[0] == "same"), "{records:#?}");
    }

    #[test]
    fn a_complete_word_cast_raises_after_its_c_place_leaves_scope() {
        let records = round_trip_records(
            "list_prepend.md",
            r#"
```c filename=list_prepend.c
struct node {
    int32 value;
    unsigned long word;
};

struct node *list_prepend(int32 value, struct node *tail) {
    struct node *node = malloc(sizeof(struct node));
    if (node == 0) {
        return tail;
    }
    node->value = value;
    node->word = (unsigned long)tail;
    return node;
}
```
```click
import click::separation;
import click::integer;

resource marked_list(node: struct node*) {
    if node != 0 {
        owns allocation(node, sizeof(struct node));
        owns *node;
        fact aligned(node, 8);
        let next: struct node* where aligned(next, 8) and node->word == address(next) + (node->word & 1) and ((node->word & ~1) as (struct node *)) == next;
        owns marked_list(next);
    }
}

verifying "list_prepend.c";
struct node* list_prepend(int32 value, struct node* tail) {
    requires aligned(tail, 8);
    consumes marked_list(tail);
    produces marked_list(result);
    ensures result == tail or result != 0;
    ensures aligned(result, 8);
} by {
    step_until(statement(1).entry);
    if node == 0 {
        step_until(function.exit);
    } else {
        step_until(function.exit);
        have aligned(tail, 8) by close();
        have result->word == address(tail) by close();
        have (result->word & 1) == 0u64 by {
            rewrite(result->word, address(tail));
            deduce(aligned(tail, 8));
        }
        have result->word == address(tail) + (result->word & 1) by {
            rewrite((result->word & 1), 0u64);
            rewrite(result->word, address(tail));
            close();
        }
        have (result->word & ~1) == address(tail) by {
            rewrite(result->word, address(tail));
            deduce(aligned(tail, 8));
        }
        have ((result->word & ~1) as (struct node *)) == tail by { close(); }
        fold(marked_list(result));
    }
}
```
"#,
        );
        let cast = records.iter().find(|fields| {
            fields[1] == "fact" && fields[2] == "condition:PointerEqual" && fields[4] == "have"
        });
        let cast = cast.unwrap_or_else(|| panic!("{records:#?}"));
        assert_eq!(cast[0], "same", "{cast:#?}");
        assert!(
            cast[7].starts_with(
                "(let saved_pointer: Pointer = byte_offset(region(1).allocation, 8); "
            ) && cast[7].contains("load<uint64>(saved_pointer) & "),
            "{cast:#?}"
        );
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.6s in the parallel gate"]
    fn a_rewritten_guarded_constructor_match_round_trips() {
        let lines = round_trips(
            "algebraic_match_bound_guards.md",
            include_str!("../../../mdtests/algebraic_match_bound_guards.md"),
        );
        let rewritten_matches = lines
            .iter()
            .filter(|(_, original)| original.contains("match NumberInput::Hold(true, 7)"))
            .collect::<Vec<_>>();
        assert!(!rewritten_matches.is_empty(), "{lines:#?}");
        assert!(
            rewritten_matches
                .iter()
                .all(|(outcome, _)| outcome == "same"),
            "{rewritten_matches:#?}"
        );
    }

    #[test]
    fn a_boolean_match_argument_round_trips_after_rewrite() {
        let name = "a_boolean_match_argument_round_trips_after_rewrite.md";
        let lines = round_trips(
            name,
            include_str!("../../../mdtests/a_boolean_match_argument_round_trips_after_rewrite.md"),
        );
        let matches = lines
            .iter()
            .filter(|(_, original)| original.starts_with("match T::Node(flag, T::Empty)"))
            .collect::<Vec<_>>();
        assert!(!matches.is_empty(), "{lines:#?}");
        assert!(
            matches.iter().all(|(outcome, _)| outcome == "same"),
            "{matches:#?}"
        );
    }

    #[test]
    fn a_non_int32_machine_constructor_field_round_trips() {
        // An `int32` widened to an `int64` field raised to nothing, with no
        // reason noted; so did a `uint8` byte read as a `List<uint8>` field.
        let lines = round_trips(
            "a_constructor_field_takes_an_exact_widening.md",
            include_str!("../../../mdtests/a_constructor_field_takes_an_exact_widening.md"),
        );
        let constructors = lines
            .iter()
            .filter(|(_, original)| original.contains("Seq::Cons(x as int64"))
            .collect::<Vec<_>>();
        assert!(!constructors.is_empty(), "{lines:#?}");
        assert!(
            constructors.iter().all(|(outcome, _)| outcome == "same"),
            "{constructors:#?}"
        );
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.77s in the parallel gate"]
    fn a_narrow_call_with_a_compound_argument_round_trips() {
        // A `uint8` library result whose argument is an arithmetic word is
        // retained as a mixed call, not a captured application; it was
        // refused as a narrow observation and raised to nothing.
        let name = "retained_call_arguments_preserve_mathematical_conditional_guards.md";
        let lines = round_trips(
            name,
            include_str!(
                "../../../mdtests/retained_call_arguments_preserve_mathematical_conditional_guards.md"
            ),
        );
        let calls = lines
            .iter()
            .filter(|(_, original)| original.contains("decimal_digit(v, k - "))
            .collect::<Vec<_>>();
        assert!(calls.len() >= 8, "{lines:#?}");
        assert!(
            calls.iter().all(|(outcome, _)| outcome == "same"),
            "{calls:#?}"
        );
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 2.6s in the parallel gate"]
    fn a_match_over_an_observed_pointer_binder_round_trips() {
        // A goal matching on a model whose arm binds a pointer field raised
        // to nothing: the binder's declaration is an observed pointer, whose
        // binder variable was not read through it.
        let lines = round_trips(
            "a_match_over_an_observed_pointer_binder_raises.md",
            include_str!("../../../mdtests/a_match_over_an_observed_pointer_binder_raises.md"),
        );
        let matches = lines
            .iter()
            .filter(|(_, original)| original.contains("match old(s.model)"))
            .collect::<Vec<_>>();
        assert!(!matches.is_empty(), "{lines:#?}");
        assert!(
            matches.iter().all(|(outcome, _)| outcome == "same"),
            "{matches:#?}"
        );
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.84s in the parallel gate"]
    fn a_match_rewritten_onto_a_constructor_round_trips() {
        // A rewrite keeps a match on a constructor as written. Its arms
        // re-use C payload binders as constructor fields, which lowering
        // casts to their own types, so lowering's evaluation found no
        // retained form and selected the arm.
        let lines = round_trips(
            "normalize_algebraic_match_after_rewrite.md",
            include_str!("../../../mdtests/normalize_algebraic_match_after_rewrite.md"),
        );
        let matches = lines
            .iter()
            .filter(|(_, original)| original.starts_with("match Payload::At("))
            .collect::<Vec<_>>();
        assert!(!matches.is_empty(), "{lines:#?}");
        assert!(
            matches.iter().all(|(outcome, _)| outcome == "same"),
            "{matches:#?}"
        );
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.57s in the parallel gate"]
    fn an_algebraic_parameter_shadowed_by_an_intro_round_trips() {
        // Under `intro(n)`, a fact about the algebraic parameter `n` raised
        // as `n`, which lowers to the introduced binder: its retained
        // `outer.n` alias was not read for an algebraic declaration.
        let lines = round_trips(
            "intro_name_shadows_outer_binding.md",
            include_str!("../../../mdtests/intro_name_shadows_outer_binding.md"),
        );
        let shadowed = lines
            .iter()
            .filter(|(_, original)| original.contains("Outcome::Zero"))
            .collect::<Vec<_>>();
        assert!(!shadowed.is_empty(), "{lines:#?}");
        assert!(
            shadowed.iter().all(|(outcome, _)| outcome == "same"),
            "{shadowed:#?}"
        );
    }

    #[test]
    fn a_narrow_library_call_result_round_trips() {
        // A `uint8` result of a Click function raised to nothing, with no
        // reason noted: a narrow machine observation was refused before its
        // captured call was looked at.
        let lines = round_trips(
            "narrow_arithmetic_at_a_narrow_result_or_parameter_is_native.md",
            include_str!(
                "../../../mdtests/narrow_arithmetic_at_a_narrow_result_or_parameter_is_native.md"
            ),
        );
        let calls = lines
            .iter()
            .filter(|(_, original)| {
                original.starts_with("add8(200u8, 100u8)") || original.starts_with("id8(")
            })
            .collect::<Vec<_>>();
        assert!(calls.len() >= 2, "{lines:#?}");
        assert!(
            calls.iter().all(|(outcome, _)| outcome == "same"),
            "{calls:#?}"
        );
    }

    #[test]
    fn an_unsigned_comparison_of_a_state_relative_read_round_trips() {
        // A uint32 comparison whose operand reads `at(state, x)` raised to
        // nothing: the operand was refused rather than spelled in its state.
        // The havocked `x` is named where the loop's head introduced it.
        let lines = round_trips(
            "an_unsigned_loop_to_a_variable_bound_owes_an_unsigned_descent.md",
            include_str!(
                "../../../mdtests/an_unsigned_loop_to_a_variable_bound_owes_an_unsigned_descent.md"
            ),
        );
        let compared = lines
            .iter()
            .filter(|(_, original)| original.contains("at(loop(0).head, x)"))
            .collect::<Vec<_>>();
        assert!(!compared.is_empty(), "{lines:#?}");
        assert!(
            compared.iter().all(|(outcome, _)| outcome == "same"),
            "{compared:#?}"
        );
    }

    #[test]
    fn a_loop_head_value_stored_in_a_field_round_trips() {
        // After the loop, `out->end = i` stores the head's `i`, and the
        // fold carries it in `outcome.model`. That model names the exact
        // constructor with the loop-head value. The C field on the other
        // side names the read at return.
        let lines = round_trip_records(
            "a_loop_head_value_stored_in_a_field_raises_at_the_head.md",
            include_str!(
                "../../../mdtests/a_loop_head_value_stored_in_a_field_raises_at_the_head.md"
            ),
        );
        assert!(
            lines.iter().any(|line| {
                line[6].starts_with("ScanOutcome::Reached(at(loop(0).head, i)) ==")
                    && line[7] == "outcome.model == ScanOutcome::Reached(out->end)"
            }),
            "{lines:#?}"
        );
        assert!(lines.iter().all(|line| line[0] == "same"), "{lines:#?}");
    }

    #[test]
    fn an_execution_theorem_names_its_target_binder_entry_model() {
        // `lift` executes against `Progress`, whose `owns cell` the
        // conclusion renames `k`. The entry model of `k` was minted with the
        // contract's schema, and only the verified function's own binders
        // were registered, so every fact over it raised to nothing. The
        // theorem registers its target's binders where it builds its proof.
        let lines = round_trips(
            "c_contract_executes_counter.md",
            include_str!("../../../mdtests/c_contract_executes_counter.md"),
        );
        let entry = lines
            .iter()
            .filter(|(_, original)| original.contains("old(k.revision)"))
            .collect::<Vec<_>>();
        assert!(!entry.is_empty(), "{lines:#?}");
        assert!(
            lines.iter().all(|(outcome, _)| outcome == "same"),
            "{lines:#?}"
        );
    }

    #[test]
    fn a_uint32_comparison_over_a_computed_word_round_trips() {
        // After `x--` the local `x` holds `x0 - 1u32`. A written `x < K`
        // compares two `uint32` values, so it lowers to the `uint32`
        // comparison whatever `x` holds, and the execution's machine
        // comparison over that word raises to `x < K` and lowers back to it,
        // as a comparison over leaves, such as `0u32 < at(entry, x)`, does.
        let text = r#"
```c filename=drain.c
int32 drain(uint32 x) {
    while (x > 0u) {
        x--;
    }
    return 0;
}
```
```click
verifying "drain.c";

int32 drain(uint32 x) {
    ensures result == 0;
} by {
    loop {
        decreases x;
        initialize by { close(); }
        maintain by {
            step();
            have 0u32 < at(statement(0).statement(0).entry, x);
            have x < 4294967295u32;
            close();
        }
    }
}
```
"#;
        let records = round_trip_records("drain.md", text);
        let uint32 = records
            .iter()
            .filter(|fields| fields[2] == "condition:Compare(uint32 <)")
            .map(|fields| {
                (
                    fields[0].as_str(),
                    fields.get(10).map_or("", String::as_str),
                    fields[6].as_str(),
                )
            })
            .collect::<Vec<_>>();
        assert!(
            uint32.iter().all(|(outcome, _, _)| *outcome != "differs"),
            "{uint32:#?}"
        );
        let computed = uint32
            .iter()
            .filter(|(_, _, original)| original.contains("- 1u32"))
            .collect::<Vec<_>>();
        assert!(!computed.is_empty(), "{uint32:#?}");
        assert!(
            computed.iter().all(|(outcome, _, _)| *outcome == "same"),
            "{computed:#?}"
        );
        assert!(
            uint32
                .iter()
                .any(|(outcome, _, original)| *outcome == "same"
                    && original.starts_with("0u32 < at(")),
            "{uint32:#?}"
        );
    }

    #[test]
    fn integer_and_algebraic_quantifiers_round_trip() {
        // A quantifier over Integer or an algebraic type raised to nothing,
        // with no reason noted: only machine-integer and slice binders were
        // raised.
        for (name, text, quantifier) in [
            (
                "integer_exists_choose.md",
                include_str!("../../../mdtests/integer_exists_choose.md"),
                "exists (",
            ),
            (
                "have_algebraic_existential_implication_alpha.md",
                include_str!("../../../mdtests/have_algebraic_existential_implication_alpha.md"),
                "exists (caller_path: Nat)",
            ),
        ] {
            let lines = round_trips(name, text);
            let quantified = lines
                .iter()
                .filter(|(_, original)| original.contains(quantifier))
                .collect::<Vec<_>>();
            assert!(!quantified.is_empty(), "{lines:#?}");
            assert!(
                quantified.iter().all(|(outcome, _)| outcome == "same"),
                "{quantified:#?}"
            );
        }
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.7s in the parallel gate"]
    fn copied_parameter_pointer_definedness_round_trips() {
        let fixture = crate::cli::parse_mdtest(
            std::path::Path::new("copied_parameter_pointer_definedness_round_trips.md"),
            include_str!("../../../mdtests/copied_parameter_pointer_definedness_round_trips.md"),
        )
        .unwrap();
        let sources = fixture
            .c_sources
            .iter()
            .map(|(name, source)| (name.as_str(), source.as_str()))
            .collect::<Vec<_>>();
        let lines = capture(|| {
            crate::surface::verify_c_sources(fixture.click_source.as_deref().unwrap(), &sources)
                .unwrap();
        });
        let caller = crate::surface::claim_labels::claim(
            fixture.click_source.as_deref().unwrap(),
            &sources,
            "step_until(call(0).entry);",
        );
        assert!(
            lines.iter().any(|line| {
                line.starts_with(&format!("same\tfact\tMemoryReadDefined\t{caller}\tstep\t"))
                    && line
                        .split('\t')
                        .nth(7)
                        .is_some_and(|raised| raised.contains(".parameter(b).data) + k"))
            }),
            "{lines:#?}"
        );
        // Every fact about the prepared parameter object raises.
        assert!(
            !lines.iter().any(|line| line.starts_with("unraised\t")),
            "{lines:#?}"
        );
    }

    #[test]
    fn an_implicit_copy_read_uses_its_retained_point() {
        let lines = round_trips(
            "const_pointer_fields.md",
            include_str!("../../../mdtests/const_pointer_fields.md"),
        );
        for source in ["h", "original"] {
            let fact = format!("defined(at(statement(1).region(0).exit, {source}))");
            assert!(
                lines.contains(&("same".to_string(), fact)),
                "{source}: {lines:#?}"
            );
        }
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.5s in the parallel gate"]
    fn reads_at_symbolic_indices_through_a_call_result_round_trip() {
        let c = r#"
uint8* make(uint64 n);
struct holder { uint8* p; };
int32 f(struct holder* h, uint64 n, uint64 k) {
    h->p = make(n);
    free(h->p);
    return 0;
}
"#;
        let source = r#"
extern uint8* make(uint64 n) {
    produces allocation(result, n);
    produces result[0..n];
    ensures forall (i: uint64) { 0u64 <= i and i < n implies defined(load<uint8>(result + i)) };
}
verifying "indexed.c";
int32 f(struct holder* h, uint64 n, uint64 k) {
    owns h->p;
    requires n <= 100u64;
    requires k < n;
    ensures result >= 0;
} by {
    step();
    have defined(load<uint8>(statement(0).call(make, 0).result + k)) by {
        instantiate(forall (i: uint64) { 0u64 <= i and i < n implies defined(load<uint8>(statement(0).call(make, 0).result + i)) }, k);
        close();
    }
    step_until(function.exit);
}
"#;
        let lines = capture(|| {
            crate::surface::verify_c_sources(source, &[("indexed.c", c)]).unwrap();
        });
        for kind in [
            "forall/implies/MemoryReadDefined",
            "implies/MemoryReadDefined",
            "MemoryReadDefined",
        ] {
            let prefix = format!(
                "same\tfact\t{kind}\t{}\t",
                crate::surface::claim_labels::claim(source, &[("indexed.c", c)], "step();")
            );
            assert!(
                lines.iter().any(|line| line.starts_with(&prefix)
                    && line
                        .split('\t')
                        .nth(7)
                        .is_some_and(|raised| raised.contains(".result + "))),
                "missing {kind} round trip in {lines:#?}"
            );
        }
    }

    /// A pointer a call returned raises as that call's result, and a read
    /// at an earlier point as `at(point, ..)`: the audit raises with the
    /// path's recorded points, as goal presentation does. The earlier read
    /// is taken before a store to the same cell; a free through the pointer
    /// leaves the cell itself unchanged, so it alone gives no earlier read.
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.9s in the parallel gate"]
    fn call_result_pointers_and_earlier_reads_round_trip() {
        let lines = round_trips(
            "a_call_result_is_spelled_by_its_call.md",
            include_str!("../../../mdtests/a_call_result_is_spelled_by_its_call.md"),
        );
        let original = "statement(0).call(make, 0).result == h->p";
        assert!(
            lines.contains(&("same".to_string(), original.to_string())),
            "{original}: {lines:#?}"
        );
        let lines = round_trips(
            "an_earlier_read_of_a_stored_pointer_raises_at_its_point.md",
            include_str!(
                "../../../mdtests/an_earlier_read_of_a_stored_pointer_raises_at_its_point.md"
            ),
        );
        let original = "at(statement(0).exit, h->p) == statement(0).call(make, 0).result";
        assert!(
            lines.contains(&("same".to_string(), original.to_string())),
            "{original}: {lines:#?}"
        );
        let lines = round_trips(
            "a_guarded_memset_value_claim_crosses_a_disjoint_store.md",
            include_str!(
                "../../../mdtests/a_guarded_memset_value_claim_crosses_a_disjoint_store.md"
            ),
        );
        assert!(
            lines.contains(&("same".to_string(), "statement(0).result == dst".to_string())),
            "{lines:#?}"
        );
    }

    /// A 64-bit equality reads both words at its format, so a `uint64`
    /// call in it raises as the call, not cast to `int64`, which would lower
    /// to a different proposition.
    #[test]
    fn a_wide_call_result_equality_round_trips_without_a_cast() {
        let lines = round_trips(
            "a_wide_call_result_equality_raises_without_a_cast.md",
            include_str!("../../../mdtests/a_wide_call_result_equality_raises_without_a_cast.md"),
        );
        let fact = "statement(0).call(add, 0).result == click::integer::uint64_wrapping_add(a, b)";
        assert!(
            lines.contains(&("same".to_string(), fact.to_string())),
            "{lines:#?}"
        );
    }

    /// A conditional operand of a 64-bit equality raises with its arms as
    /// written: `if flag { x } else { 3u64 }` and a call declared `uint64`,
    /// not converted to the equality's `int64` filing, which lowers to a
    /// different term.
    /// A `uint64` call whose argument is a constructor with fields keeps its
    /// arguments as the call captures them: the raised `second(Pair::Pair(a,
    /// 7u64)) == 7u64` lowers through the mixed-call carrier rather than
    /// panicking for want of one.
    #[test]
    fn a_wide_call_on_a_constructed_value_lowers_from_its_raised_form() {
        let lines = raised_round_trips(
            "a_library_field_function_of_a_constructed_value_stays_a_call.md",
            include_str!(
                "../../../mdtests/a_library_field_function_of_a_constructed_value_stays_a_call.md"
            ),
        );
        assert!(
            lines.iter().all(|(outcome, _)| outcome == "same"),
            "{lines:#?}"
        );
        assert!(
            lines
                .iter()
                .any(|(_, line)| line == "second(Pair::Pair(a, 7u64)) == 7u64"),
            "{lines:#?}"
        );
    }

    #[test]
    fn a_conditional_in_a_wide_equality_round_trips_with_its_arms_as_written() {
        let lines = raised_round_trips(
            "a_conditional_in_a_wide_equality_raises_its_arms_as_written.md",
            include_str!(
                "../../../mdtests/a_conditional_in_a_wide_equality_raises_its_arms_as_written.md"
            ),
        );
        assert!(
            lines.iter().all(|(outcome, _)| outcome == "same"),
            "{lines:#?}"
        );
        for raised in [
            "(if flag == true { x } else { 3u64 }) == x",
            "(if flag == true { 3u64 } else { wide_step(x) }) == wide_step(x)",
            "(if (~z as uint64) < (y as uint64) { z } else { 3u64 }) == 3u64",
        ] {
            assert!(
                lines.iter().any(|(_, line)| line == raised),
                "{raised}: {lines:#?}"
            );
        }
    }

    #[test]
    fn a_signed_conditional_equality_round_trips_at_its_comparison_type() {
        let records = round_trip_records(
            "a_wrong_scalar_if_over_a_by_value_record_field_is_refused_at_its_claim.md",
            include_str!(
                "../../../mdtests/a_wrong_scalar_if_over_a_by_value_record_field_is_refused_at_its_claim.md"
            ),
        );
        let comparisons = records
            .iter()
            .filter(|row| {
                row[2] == "condition:Compare(int32 ==)"
                    && row[6].starts_with("old(p.flag) as int32 == (if ")
            })
            .collect::<Vec<_>>();
        assert!(!comparisons.is_empty(), "{records:#?}");
        assert!(
            comparisons.iter().all(|row| row[0] == "same"),
            "{comparisons:#?}"
        );
    }

    /// A read in a 64-bit equality raises as the read as written, not as a
    /// typed word read at the equality's signedness (`load<int64>(..)`),
    /// which lowers to a different read: `left()`'s result equals the
    /// counter it read after the call.
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 1.5s in the parallel gate"]
    fn a_wide_read_equality_round_trips_as_the_written_read() {
        let lines = round_trips(
            "private_state_mutation_reset.md",
            include_str!("../../../mdtests/private_state_mutation_reset.md"),
        );
        let fact =
            "statement(4).call(left, 0).result == at(statement(4).call(left, 0).effect, state[0])";
        assert!(
            lines
                .iter()
                .any(|(outcome, original)| outcome == "same" && original.starts_with(fact)),
            "{lines:#?}"
        );
    }

    #[test]
    fn an_unsigned_wide_literal_keeps_the_adjacent_read_unsigned() {
        let records = round_trip_records(
            "private_state_wide_return.md",
            include_str!("../../../mdtests/private_state_wide_return.md"),
        );
        let fact = "at(statement(1).call(right, 0).effect, state[0]) == 41u64";
        assert!(
            records.iter().any(|fields| {
                fields[0] == "same" && fields[6] == fact && fields[7].starts_with("load<uint64>(")
            }),
            "{records:#?}"
        );
    }

    /// A read of a file-static struct's field raises as the field,
    /// `"left.c"::static(0).value`, not as a typed read of the object's
    /// storage, `load<int64>("left.c"::static(0).storage() as (uint8 *))`,
    /// which lowers to a different equality.
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 1.5s in the parallel gate"]
    fn a_static_struct_field_read_round_trips_as_the_field() {
        let lines = round_trips(
            "private_state_mutation_reset.md",
            include_str!("../../../mdtests/private_state_mutation_reset.md"),
        );
        let fact = "at(statement(0).call(bump, 0).effect, state.value) == \
                    click::integer::uint64_wrapping_add(old(state.value), 1u64)";
        assert!(
            lines.contains(&("same".to_string(), fact.to_string())),
            "{lines:#?}"
        );
    }

    /// A 64-bit read of an `unsigned long` field beside a `uint64` call
    /// raises as the field, `rng->state`: a signed `load<int64>(rng)` makes
    /// C convert the call's side, which lowers to a different equality.
    #[test]
    fn an_unsigned_field_beside_an_unsigned_call_round_trips_as_the_field() {
        let lines = round_trips(
            "a_saved_uint64_field_read_survives_a_struct_store.md",
            include_str!("../../../mdtests/a_saved_uint64_field_read_survives_a_struct_store.md"),
        );
        let fact = "at(statement(1).exit, rng->state) == \
                    click::integer::uint64_wrapping_add(old(rng->state), old(rng->inc))";
        assert!(
            lines.contains(&("same".to_string(), fact.to_string())),
            "{lines:#?}"
        );
    }

    /// An exact read of a cell the path left unchanged is a different load
    /// from the place's plain read, which names the cell's entry version: it
    /// raises as `exact(h->next)`, the spelling that lowers back to it, and
    /// the plain read beside it as `h->next`.
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.7s in the parallel gate"]
    fn an_exact_read_of_an_unchanged_cell_round_trips_as_exact() {
        let lines = raised_round_trips(
            "an_exact_read_takes_a_field_or_a_dereference.md",
            include_str!("../../../mdtests/an_exact_read_takes_a_field_or_a_dereference.md"),
        );
        assert!(
            lines.contains(&("same".to_string(), "exact(h->next) == h->next".to_string())),
            "{lines:#?}"
        );
        assert!(
            lines.iter().all(|(outcome, _)| outcome == "same"),
            "{lines:#?}"
        );
    }

    /// A field read through a parameter the loop then reassigns raises at
    /// the passed pointer, not as `p->parent_word`, whose bare `p` now names
    /// the new pointer.
    #[test]
    fn a_field_read_through_a_reassigned_parameter_round_trips() {
        let lines = round_trips(
            "model_pointer_fields_keep_object_class.md",
            include_str!("../../../mdtests/model_pointer_fields_keep_object_class.md"),
        );
        let fact = "old(p->parent_word) == q as uint64";
        assert!(
            lines.contains(&("same".to_string(), fact.to_string())),
            "{lines:#?}"
        );
    }

    /// Beside a signed operand, a 64-bit read of an `unsigned long` field
    /// stays the signed `load<int64>(node)`: the field there would make C
    /// convert the address, a different equality.
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 1.7s in the parallel gate"]
    fn an_unsigned_field_beside_a_signed_operand_round_trips() {
        let lines = round_trips("rb_next.md", include_str!("../../../mdtests/rb_next.md"));
        let fact = "old(node->__rb_parent_color) != node as uint64";
        assert!(
            lines.contains(&("same".to_string(), fact.to_string())),
            "{lines:#?}"
        );
    }

    /// A parameter named `result` raises as `program::result`, so a read
    /// through it lowers back to that parameter, not to the returned
    /// pointer that bare `result` names after the return.
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 2.0s in the parallel gate"]
    fn a_parameter_named_result_round_trips_as_program_result() {
        let lines = round_trips(
            "result_parameter_false_field_postcondition.md",
            include_str!("../../../mdtests/result_parameter_false_field_postcondition.md"),
        );
        assert!(!lines.is_empty());
        assert!(
            lines.iter().all(|(outcome, _)| outcome == "same"),
            "{lines:#?}"
        );
    }

    /// `rewrite` states its result in the one form for a comparison of
    /// exact observations: substituting into `to_integer(x) ==
    /// to_integer(y)` leaves `old(n[0]) == 0`, not `to_integer(old(n[0]))
    /// == 0`, which lowers to the native comparison and would not round-trip.
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 4.5s in the parallel gate"]
    fn rewritten_observation_comparisons_round_trip() {
        let fixture = crate::cli::parse_mdtest(
            std::path::Path::new("a_loop_condition_s_call_and_test_are_the_loop_s_own.md"),
            include_str!("../../../mdtests/a_loop_condition_s_call_and_test_are_the_loop_s_own.md"),
        )
        .unwrap();
        let sources = fixture
            .c_sources
            .iter()
            .map(|(name, source)| (name.as_str(), source.as_str()))
            .collect::<Vec<_>>();
        let lines = capture(|| {
            let _ = crate::surface::verify_c_sources(
                fixture.click_source.as_deref().unwrap(),
                &sources,
            );
        });
        let rewrites = lines
            .iter()
            .map(|line| line.split('\t').collect::<Vec<_>>())
            .filter(|fields| fields[4] == "rewrite")
            .collect::<Vec<_>>();
        assert!(!rewrites.is_empty());
        assert!(
            rewrites.iter().all(|fields| fields[0] == "same"),
            "{rewrites:#?}"
        );
    }

    /// A signed machine comparison over C arithmetic raises as an Integer
    /// comparison of observations, `to_integer(y + z) == to_integer(y + z)`,
    /// which lowers back to the same fact. The C cast `(y + z) as int32`
    /// lowers to a different term.
    #[test]
    fn a_signed_arithmetic_comparison_round_trips_as_observations() {
        let text = r#"```c filename=defined.c
int32 f(int32 x, int32 y, int32 z) { return y + z; }
int32 g(int32 y) { return y; }
```
```click
verifying "defined.c";
int32 f(int32 x, int32 y, int32 z) {
  requires x == y;
  requires defined(x + z);
  ensures to_integer(result) == to_integer(y + z);
}
int32 g(int32 y) {
  requires y < 100;
  ensures to_integer(result) < to_integer(y + 1);
}
```
```expect
pass
```
"#;
        let lines = round_trips("signed_arithmetic_comparison.md", text);
        for fact in [
            "to_integer(y + z) == to_integer(y + z)",
            "y < to_integer(y + 1)",
        ] {
            assert!(
                lines.contains(&("same".to_string(), fact.to_string())),
                "{fact}: {lines:#?}"
            );
            assert!(
                lines
                    .iter()
                    .all(|(result, original)| original != fact || result == "same"),
                "{fact}: {lines:#?}"
            );
        }
    }

    /// After `i++`, the store holds `at(.., i) + 1` under the name `i`, so
    /// the C arithmetic in `i + 1 <= n` raises as the name. The kernel term
    /// decides the spelling: `to_integer(i) <= to_integer(n)` lowers back to
    /// the signed machine comparison, where `i <= n` would lower to an
    /// Integer comparison of the names.
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 2.7s in the parallel gate"]
    fn named_signed_arithmetic_round_trips_as_observations() {
        let text = r#"```c filename=count.c
int32 count_to_n(int32 n) {
    int32 i;
    i = 0;
    while (i < n) {
        i++;
    }
    return i;
}
```
```click
verifying "count.c";
int32 count_to_n(int32 n) {
    requires n >= 0;
    ensures result == n;
} by {
    step();
    step();
    loop {
        decreases n - i;
        invariant i >= 0;
        invariant i <= n;
        initialize by close();
        maintain by {
            step();
        }
    }
    step();
    close();
}
```
```expect
pass
```
"#;
        let lines = round_trips("named_signed_arithmetic.md", text);
        let named = |original: &str| {
            original.starts_with("to_integer(at(") && original.ends_with(", i) + 1) <= n")
        };
        assert!(
            lines.iter().any(|(_, original)| named(original)),
            "{lines:#?}"
        );
        assert!(
            lines
                .iter()
                .all(|(result, original)| !named(original) || result == "same"),
            "{lines:#?}"
        );
    }

    /// An unsigned comparison over `uint64` arithmetic, `lo <= hi - 1u64`,
    /// raises with observations, `to_integer(lo) <= to_integer((hi - 1u64))`,
    /// as a signed one does. A cast `(hi - 1u64) as uint64` or the bare
    /// arithmetic lowers to an Integer comparison instead.
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 1.1s in the parallel gate"]
    fn unsigned_arithmetic_comparison_round_trips_as_observations() {
        let text = r#"```click
function tally(lo: uint64, hi: uint64) -> Integer {
    (lo..hi).fold(0, |acc, k| { acc + 1 })
}

theorem tally_append(lo: uint64, hi: uint64) {
    requires lo < hi;
    ensures tally(lo, hi) == tally(lo, hi - 1u64) + 1 by {
        apply(integer_range_fold_append(tally(lo, hi - 1u64)));
        close();
    }
}
```
```expect
pass
```
"#;
        let lines = round_trips("unsigned_arithmetic_comparison.md", text);
        for fact in [
            "lo <= to_integer(hi - 1u64)",
            "to_integer(hi - 1u64) < 18446744073709551615u64",
        ] {
            assert!(
                lines.contains(&("same".to_string(), fact.to_string())),
                "{fact}: {lines:#?}"
            );
            assert!(
                lines
                    .iter()
                    .all(|(result, original)| original != fact || result == "same"),
                "{fact}: {lines:#?}"
            );
        }
    }

    /// A machine comparison over a conversion to its own format, the int32
    /// comparison `x as uint8 as int32 == x` that the returned byte's
    /// widening states, lowers as an Integer comparison of observations. It
    /// raises with `to_integer(..)` on both sides, as C arithmetic does.
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.5s alone"]
    fn widened_conversion_comparison_round_trips_as_observations() {
        let text = r#"```c filename=narrow.c
uint8 narrow_return(int32 x) {
    return x;
}
```
```click
verifying "narrow.c";
uint8 narrow_return(int32 x) {
    requires x >= 0;
    requires x <= 255;
    ensures result == x;
}
```
```expect
pass
```
"#;
        let lines = round_trips("widened_conversion_comparison.md", text);
        let fact = "x as uint8 as int32 == x";
        assert!(
            lines.contains(&("same".to_string(), fact.to_string())),
            "{lines:#?}"
        );
        assert!(
            lines
                .iter()
                .all(|(result, original)| original != fact || result == "same"),
            "{lines:#?}"
        );
    }

    #[test]
    fn a_narrowed_unsigned_sum_raises_with_its_signed_comparison() {
        let records = round_trip_records(
            "narrowing_retains_opaque_length_equalities.md",
            include_str!("../../../mdtests/narrowing_retains_opaque_length_equalities.md"),
        );
        let sums = records
            .iter()
            .filter(|fields| {
                fields[2] == "condition:Compare(int32 ==)"
                    && fields[6].contains("1u32 + click::c::stdio::padded_length")
            })
            .collect::<Vec<_>>();
        assert!(!sums.is_empty(), "{records:#?}");
        assert!(
            sums.iter().all(|fields| {
                fields[0] == "same"
                    && fields[7].contains("1u64 + click::c::stdio::padded_length")
                    && fields[7].contains(") as int32) == 4")
            }),
            "{sums:#?}"
        );
    }

    /// A by-value struct parameter's field at entry raises as `old(p.a)`,
    /// the field of the input object the fact reads. Once the body has
    /// bound its own copy, the bare `p.a` names the copy, so `p.a` (spelled
    /// from the current state's locals) lowered to a different read.
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: audits a whole mdtest"]
    fn a_by_value_parameter_field_at_entry_raises_as_old() {
        let records = round_trip_records(
            "a_by_value_struct_parameter_is_one_value_in_its_own_proof.md",
            include_str!(
                "../../../mdtests/a_by_value_struct_parameter_is_one_value_in_its_own_proof.md"
            ),
        );
        let fact = "0 <= to_integer(old(p.a)) + 1";
        let rows = records
            .iter()
            .filter(|fields| fields[6] == fact)
            .map(|fields| (fields[0].as_str(), fields[7].as_str()))
            .collect::<Vec<_>>();
        assert!(!rows.is_empty(), "{records:#?}");
        assert!(
            rows.iter()
                .all(|(outcome, raised)| *outcome == "same" && raised.contains("old(")),
            "{rows:#?}"
        );
    }

    #[test]
    fn a_returned_copy_names_the_by_value_input_field() {
        let records = round_trip_records(
            "struct_union_by_value_copy.md",
            include_str!("../../../mdtests/struct_union_by_value_copy.md"),
        );
        assert!(
            records.iter().any(|row| {
                row[0] == "same" && row[6].contains("old(value.tag)") && row[7].contains("old(")
            }),
            "{records:#?}"
        );
    }

    /// A `uint32` equality over `uint32` arithmetic,
    /// `to_integer(n + n) == to_integer(n + n)`, raises with observations as
    /// at every other format. The arithmetic given an explicit `uint32` cast,
    /// `((n + n) as uint32) == ((n + n) as uint32)`, lowers to an Integer
    /// comparison instead.
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.6s alone"]
    fn a_uint32_arithmetic_equality_round_trips_as_observations() {
        let text = r#"```c filename=twice.c
unsigned int twice(unsigned int n) {
    return n + n;
}
```
```click
verifying "twice.c";
uint32 twice(uint32 n) {
    requires n <= 1000u32;
    ensures to_integer(result) == to_integer(n + n);
}
```
```expect
pass
```
"#;
        let lines = round_trips("uint32_arithmetic_equality.md", text);
        let fact = "to_integer(n + n) == to_integer(n + n)";
        assert!(
            lines.contains(&("same".to_string(), fact.to_string())),
            "{lines:#?}"
        );
        assert!(
            lines
                .iter()
                .all(|(result, original)| original != fact || result == "same"),
            "{lines:#?}"
        );
    }

    /// An Integer comparison over a C conditional raises with machine
    /// operands, `(if old(n[0]) == 0 { 0 } else { 1 }) == 1`: lowering keeps
    /// that comparison Integer, as the fact is. Explicit `to_integer`
    /// observations would lower to the native comparison instead.
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 4.9s in the parallel gate"]
    fn an_integer_comparison_over_a_conditional_round_trips() {
        let lines = round_trips(
            "a_loop_condition_s_call_and_test_are_the_loop_s_own.md",
            include_str!("../../../mdtests/a_loop_condition_s_call_and_test_are_the_loop_s_own.md"),
        );
        let fact = "1 == (if old(n[0]) == 0 { 0 } else { 1 })";
        assert!(
            lines.contains(&("same".to_string(), fact.to_string())),
            "{lines:#?}"
        );
        assert!(
            !lines.contains(&("differs".to_string(), fact.to_string())),
            "{lines:#?}"
        );
    }

    /// A goal naming an `intro` binder raises through that binder's name,
    /// as premise raising does: `0 <= k and k < 3` after `intro()`.
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 4.1s in the parallel gate"]
    fn an_intro_binder_goal_raises_with_its_binder_name() {
        let lines = round_trips(
            "copy3_array_demo.md",
            include_str!("../../../mdtests/copy3_array_demo.md"),
        );
        let goal = "0 <= k and k < 3";
        assert!(
            lines.contains(&("same".to_string(), goal.to_string())),
            "{lines:#?}"
        );
        assert!(
            !lines.contains(&("unraised".to_string(), goal.to_string())),
            "{lines:#?}"
        );
    }

    /// A resource fact over a declared composite raises as the composite's
    /// name applied to its arguments, a local's storage as `&pool`:
    /// `contains(slot(&pool, p), memory(p[0]))`.
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.9s in the parallel gate"]
    fn a_declared_composite_resource_fact_round_trips() {
        let lines = round_trips(
            "authority_wildcard_create_private_body.md",
            include_str!("../../../mdtests/authority_wildcard_create_private_body.md"),
        );
        let fact = "contains(slot(&pool, p), memory(p[0]))";
        assert!(
            lines.contains(&("same".to_string(), fact.to_string())),
            "{lines:#?}"
        );
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.6s in the parallel gate"]
    fn a_checked_step_records_how_each_added_fact_round_trips() {
        let fixture = crate::cli::parse_mdtest(
            std::path::Path::new("a_hidden_record_is_shown_beside_its_resource.md"),
            include_str!("../../../mdtests/a_hidden_record_is_shown_beside_its_resource.md"),
        )
        .unwrap();
        let sources = fixture
            .c_sources
            .iter()
            .map(|(name, source)| (name.as_str(), source.as_str()))
            .collect::<Vec<_>>();
        let lines = capture(|| {
            let _ = crate::surface::verify_c_sources(
                fixture.click_source.as_deref().unwrap(),
                &sources,
            );
        });
        let unfold = |outcome: &str, original: &str| {
            lines.iter().any(|line| {
                let fields = line.split('\t').collect::<Vec<_>>();
                fields[0] == outcome
                    && fields[1] == "fact"
                    && fields[4] == "unfold"
                    && fields[6] == original
            })
        };
        // The unfolded viewability round-trips, and so does the hidden
        // record's value. Both are the contract's entry state: the
        // diagnostic spells them `at(function.entry, viewable(..))` and
        // `old(pair(p).first.v)`.
        assert!(
            unfold(
                "same",
                "at(function.entry, viewable((p as (uint8 *))[0..8]))"
            ),
            "{lines:#?}"
        );
        assert!(unfold("same", "old(pair(p).first.v) >= 0"), "{lines:#?}");
    }

    /// A struct pointer's range counts whole structs, so the second
    /// four-byte field of an eight-byte struct is not `p[1..2]`: a tactic's
    /// struct-pointer parameter carries its declared layout, and the raised
    /// range lowers back to the same bytes.
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.7s in the parallel gate"]
    fn a_tactic_struct_pointer_range_raises_by_the_struct_width() {
        let c = "struct pr { int32 a; int32 b; };\nvoid split(struct pr *p) {}\n";
        let source = r#"verifying "split.c";
resource both(p: struct pr*) { field tag: int32; owns p->a; owns p->b; }
resource first(p: struct pr*) { field tag: int32; owns p->a; }
resource second(p: struct pr*) { field tag: int32; owns p->b; }
tactic divide(p: struct pr*) {
    consumes x: both(p);
    produces y: first(p);
    produces z: second(p);
} by {
    unfold(x);
    let y = fold(first(p), { tag: 0 });
    let z = fold(second(p), { tag: 0 });
}
void split(struct pr* p) {
    consumes x: both(p);
    produces y: first(p);
    produces z: second(p);
} by {
    step_until(function.exit);
    let { y: y, z: z } = divide(p, { x: x });
}
"#;
        let lines = capture(|| {
            crate::surface::verify_c_sources(source, &[("split.c", c)]).unwrap();
        });
        let divide = crate::surface::claim_labels::claim(
            source,
            &[("split.c", c)],
            "produces z: second(p);\n} ‸by {\n    unfold(x);",
        );
        let loadable = lines
            .iter()
            .filter(|line| {
                let fields = line.split('\t').collect::<Vec<_>>();
                fields.get(2) == Some(&"MemoryLoadable") && fields.get(3) == Some(&divide.as_str())
            })
            .collect::<Vec<_>>();
        assert!(loadable.len() >= 2, "{lines:#?}");
        assert!(
            loadable.iter().all(|line| line.starts_with("same\t")),
            "{loadable:#?}"
        );
    }

    /// A range over a struct's array member is formed through the member,
    /// whose subobject carries it; it raises as `p->data[a..b]` or the one
    /// element `p->data[j]`, which lower back to that member subobject,
    /// rather than as a byte view of the owner's own pointer.
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.8s in the parallel gate"]
    fn a_member_array_range_raises_through_its_member() {
        let c = "struct bytes { int32 tag; uint8 data[4]; };\n\
                 uint8 set_pointer(struct bytes* p, uint8 value) {\n\
                 \x20   p->data[2] = value;\n\
                 \x20   return p->data[1];\n\
                 }\n";
        let source = r#"verifying "bytes.c";
uint8 set_pointer(struct bytes* p, uint8 value) {
    views p->data[1..2];
    owns p->data[2..3];
    ensures p->data[2] == value;
    ensures result == old(p->data[1]);
} by {
    have contains(memory(p->data[2..3]), memory(p->data[2])) by { close(); }
    have separate(memory(p->data[2]), memory(p->data[1..2])) by {
        apply(click::separation::separate_restrict(memory(p->data[2..3]), memory(p->data[1..2]), memory(p->data[2]), memory(p->data[1..2])));
    }
    step() by { close(); }
    step_until(function.exit);
}
"#;
        let lines = capture(|| {
            crate::surface::verify_c_sources(source, &[("bytes.c", c)]).unwrap();
        });
        let resources = lines
            .iter()
            .filter(|line| {
                line.split('\t')
                    .nth(2)
                    .is_some_and(|kind| kind == "ResourceContains" || kind == "ResourceSeparate")
            })
            .collect::<Vec<_>>();
        assert!(resources.len() >= 2, "{lines:#?}");
        assert!(
            resources.iter().all(|line| line.starts_with("same\t")),
            "{resources:#?}"
        );
        assert!(
            resources.iter().any(|line| line
                .split('\t')
                .nth(7)
                .is_some_and(|raised| raised.contains("p->data[1..2]"))),
            "{resources:#?}"
        );
    }

    /// A pointer parameter named like the contract result is read through
    /// `program::result`, so the raised form lowers to the parameter, not
    /// to the result the contract returns.
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.6s in the parallel gate"]
    fn a_parameter_named_result_raises_through_program() {
        let c = "int32 *select(int32 *result, int32 *next) { return next; }\n";
        let source = r#"verifying "select.c";
int32 *select(int32 *result, int32 *next) {
    views result[0..1];
    views next[0..1];
    requires program::result[0] == 3 and next[0] == 7;
    ensures load<int32>(program::result) == 3;
    ensures address(program::result) == address(program::result);
}
"#;
        let lines = capture(|| {
            crate::surface::verify_c_sources(source, &[("select.c", c)]).unwrap();
        });
        let rows = lines
            .iter()
            .filter(|line| {
                line.split('\t')
                    .nth(6)
                    .is_some_and(|original| original.contains("result"))
            })
            .collect::<Vec<_>>();
        assert!(!rows.is_empty(), "{lines:#?}");
        assert!(
            rows.iter().all(|line| line.starts_with("same\t")),
            "{rows:#?}"
        );
    }

    #[test]
    fn an_introduced_generated_algebraic_binder_lowers_in_the_facts_that_name_it() {
        // Solve proves `unfold`'s definedness requirement for `depth`'s
        // `Node` arm. The theorem's `left` takes the arm's field name, so the
        // requirement binds its fields with generated binders, which solve
        // introduces with `intro()`. Each introduced fact naming a generated
        // `Tree` binder lowers back.
        let source = r#"spec enum Tree {
    Leaf,
    Node(int, Tree, Tree),
}

function depth(tree: Tree) -> int
    decreases tree
{
    match tree {
        Tree::Leaf => 0,
        Tree::Node(value, left, right) => depth(left) + 1,
    }
}

theorem leaf_depth(left: Tree) {
    requires left == Tree::Leaf;
    ensures depth(left) == 0;
}
"#;
        let lines = capture(|| {
            crate::surface::verify_c_sources(source, &[]).unwrap();
        });
        let introduced = lines
            .iter()
            .filter(|line| line.contains("\tintro()\t") && line.contains("Tree::Node("))
            .collect::<Vec<_>>();
        assert!(!introduced.is_empty(), "{lines:#?}");
        assert!(
            introduced.iter().all(|line| line.starts_with("same\t")),
            "{introduced:#?}"
        );
    }
}
