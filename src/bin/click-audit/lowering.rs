//! `click audit raise-lower` and `click audit fact-stability`: the lowering
//! audits (`docs/internals/raise-lower-principle.md`). Each verifies every
//! proof container the expansion audit walks with its records switched on,
//! then reports one headline: how many of the items it checked fail.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use click::cli::{self, MdTestExpectation, VerificationInput, source_refs};
use click::instrumentation::LoweringAudit;

use super::{
    AuditSource, LoweringArguments, audit_targets, canonicalize_location, load_audit_source,
    mdtest_expectation,
};

/// The outcome of one lowering audit run.
pub(super) struct LoweringReport {
    pub(super) headline: String,
    /// The failures in full, or the first of them, with reproduce commands.
    pub(super) failures: String,
    /// Containers that did not verify as their expectation says. The gate
    /// and the slow-tests job own those verdicts; the audit lists them so a
    /// count it reports can be read beside them.
    pub(super) unexpected_outcomes: Vec<String>,
    /// The command that audits the containers this run left, when
    /// `--max-sites` or `--time-limit` stopped it before the last.
    pub(super) resume: Option<String>,
    /// Why the run stopped short at its `--time-limit`, which fails it.
    pub(super) stopped: Option<String>,
}

pub(super) fn name(audit: LoweringAudit) -> &'static str {
    match audit {
        LoweringAudit::RaiseLower => "raise-lower",
        LoweringAudit::FactStability => "fact-stability",
    }
}

/// Runs `audit` over the selected proof containers under `arguments.path`,
/// recording to `records`. `--start-at` and `--max-sites` select a run of
/// containers in path order; at `--time-limit` the run starts no further
/// container, lets those it started finish, and names the next in its resume
/// command.
pub(super) fn run(
    audit: LoweringAudit,
    arguments: &LoweringArguments,
    records: &Path,
) -> Result<LoweringReport, String> {
    let started = Instant::now();
    let all_targets = audit_targets(&arguments.path)?;
    let first = match &arguments.start_at {
        Some(start_at) => {
            let start = canonicalize_location(start_at)?.path;
            if !all_targets.contains(&start) {
                return Err(format!(
                    "`--start-at` path `{}` is not a proof container in `{}`",
                    start_at.path.display(),
                    arguments.path.display()
                ));
            }
            all_targets.partition_point(|target| *target < start)
        }
        None => 0,
    };
    let end = arguments.max_containers.map_or(all_targets.len(), |count| {
        all_targets.len().min(first + count)
    });
    let targets = &all_targets[first..end];
    // A selected claim is resolved as the expansion audit and `click expand`
    // resolve it, so a claim's printed name, its bare identity, or any
    // location in its clause or proof selects it.
    let claims = super::resolve_audit_claims(&all_targets, &arguments.claims)?
        .into_iter()
        .map(|claim| claim.label)
        .collect::<Vec<_>>();
    if let Some(parent) = records.parent() {
        fs::create_dir_all(parent)
            .map_err(|error| format!("failed to create `{}`: {error}", parent.display()))?;
    }
    if records.exists() {
        fs::remove_file(records)
            .map_err(|error| format!("failed to replace `{}`: {error}", records.display()))?;
    }
    audit
        .record_to(Some(records))
        .map_err(|error| format!("failed to open `{}`: {error}", records.display()))?;
    if targets.len() == all_targets.len() {
        println!(
            "{} audit: verifying {} proof containers",
            name(audit),
            targets.len()
        );
    } else {
        println!(
            "{} audit: verifying {} of {} proof containers",
            name(audit),
            targets.len(),
            all_targets.len()
        );
    }
    let deadline = arguments.time_limit.map(|limit| started + limit);
    // Containers are started in order, so those the deadline left unstarted
    // are every one from the first of them.
    let unstarted = AtomicUsize::new(targets.len());
    let indices = (0..targets.len()).collect::<Vec<_>>();
    let workers = std::thread::available_parallelism().map_or(1, usize::from);
    let unexpected = cli::run_parallel(&indices, workers, |&index| {
        if deadline.is_some_and(|deadline| Instant::now() >= deadline) {
            unstarted.fetch_min(index, Ordering::Relaxed);
            return Ok(());
        }
        verify_target(targets[index].as_path())
    });
    let unstarted = unstarted.into_inner();
    let next = if unstarted < targets.len() {
        Some(first + unstarted)
    } else {
        (end < all_targets.len()).then_some(end)
    };
    let resume = next.map(|next| resume_command(audit, arguments, &all_targets[next]));
    let stopped = (unstarted < targets.len()).then(|| {
        format!(
            "{} audit stopped at its {} wall-clock run bound after {unstarted} of {} selected \
             proof containers; this bound paces a long audit and is not a verdict about any \
             proof, so resume with the command above",
            name(audit),
            cli::format_duration(arguments.time_limit.expect("only a time limit stops a run")),
            targets.len()
        )
    });
    // A run that covers only some containers says so in its headline.
    let coverage = (unstarted < all_targets.len()).then_some((unstarted, all_targets.len()));
    let checked = audit.checked();
    audit
        .record_to(None)
        .map_err(|error| format!("failed to close `{}`: {error}", records.display()))?;
    let mut lines = fs::read_to_string(records).unwrap_or_default();
    if !claims.is_empty() && audit == LoweringAudit::RaiseLower {
        lines = lines
            .lines()
            .filter(|line| {
                line.split('\t')
                    .nth(3)
                    .is_some_and(|claim| claims.iter().any(|selected| selected == claim))
            })
            .map(|line| format!("{line}\n"))
            .collect();
    }
    let counts = match audit {
        LoweringAudit::RaiseLower => raise_lower_counts(&lines),
        LoweringAudit::FactStability => fact_stability_counts(&lines, checked),
    };
    let failures = match audit {
        LoweringAudit::RaiseLower => raise_lower_failures(&lines),
        LoweringAudit::FactStability => fact_stability_failures(&lines),
    };
    write_failures(audit, &failures, records)?;
    let unexpected_outcomes = unexpected
        .into_iter()
        .map(|(index, message)| format!("{}: {message}", targets[index].display()))
        .collect::<Vec<_>>();
    write_counts(audit, &counts, unexpected_outcomes.len(), records)?;
    let changed_path = records.with_extension("unexpected.tsv");
    fs::write(
        &changed_path,
        unexpected_outcomes
            .iter()
            .map(|line| format!("{line}\n"))
            .collect::<String>(),
    )
    .map_err(|error| format!("failed to write `{}`: {error}", changed_path.display()))?;
    let mut headline = headline(audit, &counts, records);
    if let Some((verified, total)) = coverage {
        headline.push_str(&format!("; covers {verified} of {total} proof containers"));
    }
    Ok(LoweringReport {
        headline,
        failures: render_failures(audit, &failures, records),
        unexpected_outcomes,
        resume,
        stopped,
    })
}

/// The command that runs `audit` again from `next`, inclusively, with the
/// options that selected this run.
fn resume_command(audit: LoweringAudit, arguments: &LoweringArguments, next: &Path) -> String {
    let mut words = vec![
        "click".to_string(),
        "audit".to_string(),
        name(audit).to_string(),
    ];
    for claim in &arguments.claims {
        words.push("--claim".to_string());
        words.push(claim.clone());
    }
    if let Some(limit) = arguments.time_limit {
        words.push("--time-limit".to_string());
        words.push(cli::format_duration(limit));
    }
    if let Some(count) = arguments.max_containers {
        words.push("--max-sites".to_string());
        words.push(count.to_string());
    }
    words.push("--start-at".to_string());
    words.push(format!("{}:1:1", relative_path(next).display()));
    words.push(arguments.path.display().to_string());
    words
        .iter()
        .map(|word| cli::shell_quote(word))
        .collect::<Vec<_>>()
        .join(" ")
}

/// `path` relative to the current directory when it lies under it, without
/// a leading `./`.
fn relative_path(path: &Path) -> PathBuf {
    let relative = std::env::current_dir()
        .ok()
        .and_then(|directory| path.strip_prefix(directory).ok().map(Path::to_path_buf))
        .unwrap_or_else(|| path.to_path_buf());
    relative
        .strip_prefix(".")
        .map(Path::to_path_buf)
        .unwrap_or(relative)
}

/// How many failures a run prints in full; the rest are in the failures file.
const PRINTED_FAILURES: usize = 10;

/// One distinct failing fact (raise-lower) or lowering (fact stability), as
/// a reader picks it to fix.
struct Failure {
    outcome: String,
    /// The fact's kind (raise-lower), or the lowering site (fact stability):
    /// what failures of one shape share.
    kind: String,
    container: String,
    /// The raise-lower claim's identity, which `--claim` selects, or the
    /// fact-stability lowering site.
    place: String,
    /// How the failure names its place: the claim as messages print it
    /// (`identity (in owner)`), or the lowering site.
    shown: String,
    original: String,
    /// The raised Surface form, or the fact-free lowering.
    other: String,
    /// What the raised form lowered to, for `differs`.
    lowered: String,
}

impl Failure {
    /// The command that checks just this failure's container (and claim).
    fn reproduce(&self, audit: LoweringAudit) -> String {
        let container = cli::shell_quote(&self.container);
        match audit {
            LoweringAudit::RaiseLower => format!(
                "click audit raise-lower --claim {} {container}",
                cli::shell_quote(&self.place)
            ),
            LoweringAudit::FactStability => format!("click audit fact-stability {container}"),
        }
    }
}

/// Each distinct failing raise-lower fact, in record order.
fn raise_lower_failures(lines: &str) -> Vec<Failure> {
    let mut seen = BTreeSet::new();
    let mut failures = Vec::new();
    for line in lines.lines() {
        let fields = line.split('\t').collect::<Vec<_>>();
        let [outcome, _, kind, claim, _, _, original, raised, lowered, ..] = fields[..] else {
            continue;
        };
        let container = fields.get(9).copied().unwrap_or("");
        let shown = fields
            .get(11)
            .copied()
            .filter(|printed| !printed.is_empty())
            .unwrap_or(claim);
        if FAILING_ROUND_TRIPS.contains(&outcome) && seen.insert((container, claim, original)) {
            failures.push(Failure {
                outcome: outcome.to_string(),
                kind: kind.to_string(),
                container: container.to_string(),
                place: claim.to_string(),
                shown: shown.to_string(),
                original: original.to_string(),
                other: raised.to_string(),
                lowered: lowered.to_string(),
            });
        }
    }
    failures
}

/// Each distinct fact-dependent lowering, in record order.
fn fact_stability_failures(lines: &str) -> Vec<Failure> {
    let mut seen = BTreeSet::new();
    let mut failures = Vec::new();
    for line in lines.lines() {
        let fields = line.split('\t').collect::<Vec<_>>();
        let [outcome, site, with_facts, fact_free, container, ..] = fields[..] else {
            continue;
        };
        if (outcome == "differs" || outcome.starts_with("paths:"))
            && seen.insert((container, site, with_facts))
        {
            failures.push(Failure {
                outcome: outcome.to_string(),
                kind: site.to_string(),
                container: container.to_string(),
                place: site.to_string(),
                shown: site.to_string(),
                original: with_facts.to_string(),
                other: fact_free.to_string(),
                lowered: String::new(),
            });
        }
    }
    failures
}

/// `<records>.failures.tsv`: outcome, kind, container, claim or site,
/// original, raised form or fact-free lowering, lowered form, and the
/// command that reproduces it, one failure per line.
fn write_failures(
    audit: LoweringAudit,
    failures: &[Failure],
    records: &Path,
) -> Result<(), String> {
    let path = records.with_extension("failures.tsv");
    let text = failures
        .iter()
        .map(|failure| {
            format!(
                "{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\n",
                failure.outcome,
                failure.kind,
                failure.container,
                failure.place,
                failure.original,
                failure.other,
                failure.lowered,
                failure.reproduce(audit)
            )
        })
        .collect::<String>();
    fs::write(&path, text).map_err(|error| format!("failed to write `{}`: {error}", path.display()))
}

/// The failures a run prints: each in full when there are few, otherwise
/// the first few and where the rest are.
fn render_failures(audit: LoweringAudit, failures: &[Failure], records: &Path) -> String {
    let (original, other) = match audit {
        LoweringAudit::RaiseLower => ("fact", "raised"),
        LoweringAudit::FactStability => ("with facts", "without facts"),
    };
    let mut text = String::new();
    for (index, failure) in failures.iter().take(PRINTED_FAILURES).enumerate() {
        text.push_str(&format!(
            "  {}. {} in `{}` ({})\n       {original}: {}\n",
            index + 1,
            failure.outcome,
            failure.shown,
            failure.container,
            failure.original,
        ));
        if !failure.other.is_empty() {
            text.push_str(&format!("       {other}: {}\n", failure.other));
        }
        if !failure.lowered.is_empty() {
            text.push_str(&format!("       lowered: {}\n", failure.lowered));
        }
        text.push_str(&format!("       reproduce: {}\n", failure.reproduce(audit)));
    }
    if failures.len() > PRINTED_FAILURES {
        text.push_str(&format!(
            "  ... and {} more; each with its reproduce command in {}\n",
            failures.len() - PRINTED_FAILURES,
            records.with_extension("failures.tsv").display()
        ));
    }
    text
}

/// What one lowering audit counted.
struct Counts {
    failing: usize,
    checked: usize,
    /// Raise-lower facts at no fixed state; fact-stability `refused`
    /// lowerings. Both are tracked, not failing.
    tracked: usize,
    /// Each outcome's count of distinct items.
    outcomes: BTreeMap<String, usize>,
}

/// `<records>.counts.tsv`, `outcome<TAB>count`: the headline's numbers,
/// `failing`, `checked`, `tracked` and `unexpected` (containers that did not
/// verify as their expectation says), then each outcome's count, for the
/// nightly report.
fn write_counts(
    audit: LoweringAudit,
    counts: &Counts,
    unexpected: usize,
    records: &Path,
) -> Result<(), String> {
    let path = records.with_extension("counts.tsv");
    let mut text = format!(
        "failing\t{}\nchecked\t{}\ntracked\t{}\nunexpected\t{unexpected}\n",
        counts.failing, counts.checked, counts.tracked
    );
    for (outcome, count) in &counts.outcomes {
        text.push_str(&format!("{outcome}\t{count}\n"));
    }
    fs::write(&path, text).map_err(|error| {
        format!(
            "failed to write the {} counts `{}`: {error}",
            name(audit),
            path.display()
        )
    })
}

fn headline(audit: LoweringAudit, counts: &Counts, records: &Path) -> String {
    match audit {
        LoweringAudit::RaiseLower => format!(
            "raise-lower audit: {} failing of {} facts checked ({}); {} not checkable (no fixed state); {}; records: {}",
            counts.failing,
            counts.checked,
            percent(counts.failing, counts.checked),
            counts.tracked,
            breakdown(&counts.outcomes),
            records.display()
        ),
        LoweringAudit::FactStability => format!(
            "fact-stability audit: {} failing of {} lowerings and reads checked ({}); {} refused without facts (tracked); {} refused but fact-chosen; {} read-resolved (tracked); program reads: {}; records: {}",
            counts.failing,
            counts.checked,
            percent(counts.failing, counts.checked),
            counts.tracked,
            counts.outcomes.get("fact-chosen").copied().unwrap_or(0),
            counts.outcomes.get("read-resolved").copied().unwrap_or(0),
            PROGRAM_READ_CAUSES
                .iter()
                .map(|cause| format!(
                    "{} {cause}",
                    counts
                        .outcomes
                        .get(&format!("read {cause}"))
                        .copied()
                        .unwrap_or(0)
                ))
                .collect::<Vec<_>>()
                .join(", "),
            records.display()
        ),
    }
}

/// Verifies one container on a named verifier thread, so each record names
/// the container it came from. An outcome its expectation does not predict
/// is returned as an error.
fn verify_target(target: &Path) -> Result<(), String> {
    // The thread's name names the container in each record, as the path a
    // reproduce command takes from where the audit ran.
    let thread = relative_path(target).display().to_string();
    let path = target.to_path_buf();
    let outcome = std::thread::Builder::new()
        .name(thread)
        .stack_size(64 * 1024 * 1024)
        .spawn(
            move || -> Result<(Result<(), String>, Option<MdTestExpectation>), String> {
                // A container that does not load, such as a fixture whose
                // Click is deliberately a syntax error, is judged by its
                // expectation like any other failure.
                let source = match load_audit_source(&path) {
                    Ok(source) => source,
                    Err(error) => return Ok((Err(error), mdtest_expectation(&path)?)),
                };
                let expectation = source
                    .mdtest
                    .as_ref()
                    .and_then(|mdtest| mdtest.expectation.clone());
                let verdict = if source
                    .mdtest
                    .as_ref()
                    .is_some_and(|mdtest| mdtest.checked_only)
                {
                    click::surface::without_proof_search(|| verify_source(&source))
                } else {
                    verify_source(&source)
                };
                Ok((verdict, expectation))
            },
        )
        .map_err(|error| format!("failed to start a verifier thread: {error}"))?
        .join()
        .map_err(|_| "the verifier thread panicked".to_string())??;
    match outcome {
        (Ok(()), Some(MdTestExpectation::FailContains(expected))) => Err(format!(
            "verified, but its expectation is a failure containing `{expected}`"
        )),
        (Err(error), None | Some(MdTestExpectation::Pass)) => Err(format!(
            "failed to verify: {}",
            error.lines().next().unwrap_or_default()
        )),
        _ => Ok(()),
    }
}

/// Verifies a whole proof container, as `click verify` and the mdtest
/// harness do.
fn verify_source(source: &AuditSource) -> Result<(), String> {
    use click::surface::{verify_c_sources, verify_project_with_summary};
    match (&source.project, &source.inputs) {
        (Some(project), inputs) => {
            let (_, verification) = verify_project_with_summary(project, &inputs.program_inputs())
                .map_err(|error| error.report())?;
            verification.map(|_| ()).map_err(|error| error.report())
        }
        (None, VerificationInput::Bundle(sources)) => {
            verify_c_sources(&source.click_source, &source_refs(sources))
                .map(|_| ())
                .map_err(|error| error.report())
        }
        (None, _) => Err("a prepared program needs a Click project".to_string()),
    }
}

/// The raise-lower outcomes that break the principle: no raised form, a
/// raised form that does not lower, or one that lowers to another term.
const FAILING_ROUND_TRIPS: [&str; 4] = ["unraised", "unlowered", "differs", "polarity"];

/// The distinct facts and goals the audit checked: a fact is counted once
/// per container, claim and rendering, however many steps restate it.
fn raise_lower_counts(lines: &str) -> Counts {
    let mut checked = BTreeSet::new();
    let mut failing = BTreeSet::new();
    let mut unchecked = BTreeSet::new();
    let mut by_outcome = BTreeMap::<&str, BTreeSet<(&str, &str, &str)>>::new();
    for line in lines.lines() {
        let fields = line.split('\t').collect::<Vec<_>>();
        let [outcome, _, _, claim, _, _, original, ..] = fields[..] else {
            continue;
        };
        let container = fields.get(9).copied().unwrap_or("");
        let key = (container, claim, original);
        by_outcome.entry(outcome).or_default().insert(key);
        if outcome == "no-state" {
            unchecked.insert(key);
            continue;
        }
        checked.insert(key);
        if FAILING_ROUND_TRIPS.contains(&outcome) {
            failing.insert(key);
        }
    }
    Counts {
        failing: failing.len(),
        checked: checked.len(),
        tracked: unchecked.difference(&checked).count(),
        outcomes: by_outcome
            .into_iter()
            .map(|(outcome, keys)| (outcome.to_string(), keys.len()))
            .collect(),
    }
}

/// The causes a program read's `differs` line names, in headline order.
const PROGRAM_READ_CAUSES: [&str; 5] = [
    "prune",
    "definedness",
    "version-alias",
    "value-fold",
    "id-only",
];

/// A lowering fails when facts changed its term or chose among its paths.
/// A program read fails as `differs`, and also counts under its cause.
fn fact_stability_counts(lines: &str, checked: usize) -> Counts {
    let mut outcomes = BTreeMap::<String, usize>::new();
    for line in lines.lines() {
        let mut fields = line.split('\t');
        let outcome = fields.next().unwrap_or("");
        let outcome = if outcome.starts_with("paths:") {
            "paths"
        } else {
            outcome
        };
        *outcomes.entry(outcome.to_string()).or_default() += 1;
        let site = fields.next().unwrap_or("");
        if let Some(cause) = site.strip_prefix("program read: ") {
            *outcomes.entry(format!("read {cause}")).or_default() += 1;
        }
        if site.starts_with("fact-chosen (") {
            *outcomes.entry("fact-chosen".to_string()).or_default() += 1;
        }
    }
    let count = |outcome: &str| outcomes.get(outcome).copied().unwrap_or(0);
    Counts {
        failing: count("differs") + count("paths"),
        checked,
        tracked: count("refused"),
        outcomes,
    }
}

fn percent(part: usize, whole: usize) -> String {
    if whole == 0 {
        return "0%".to_string();
    }
    format!("{:.1}%", 100.0 * part as f64 / whole as f64)
}

fn breakdown(outcomes: &BTreeMap<String, usize>) -> String {
    FAILING_ROUND_TRIPS
        .iter()
        .map(|outcome| format!("{} {outcome}", outcomes.get(*outcome).copied().unwrap_or(0)))
        .collect::<Vec<_>>()
        .join(", ")
}

#[cfg(test)]
mod tests {
    use super::super::SourceLocation;
    use super::*;

    fn record(outcome: &str, claim: &str, original: &str, container: &str) -> String {
        format!("{outcome}\tfact\tkind\t{claim}\tstep\twritten\t{original}\t\t\t{container}\n")
    }

    #[test]
    fn lowering_audits_honor_the_verification_mode_of_each_markdown_block() {
        let directory = tempfile::tempdir().unwrap();
        let path = directory.path().join("bound.md");
        for (mode, expected) in [
            (" checked-only", "fail: requires the current goal"),
            ("", "pass"),
        ] {
            let fixture = format!(
                "```click{mode}\ntheorem bound(x: int32) {{\n    requires x <= 5;\n    ensures x <= 10 by close();\n}}\n```\n\n```expect\n{expected}\n```\n"
            );
            fs::write(&path, fixture).unwrap();
            verify_target(&path).unwrap();
        }
    }

    /// A container that fails to load is judged by its expectation: a
    /// syntax error a negative fixture expects is not an unexpected outcome,
    /// and one in a container expected to pass still is.
    #[test]
    fn lowering_audits_judge_a_syntax_error_by_the_expectation() {
        let directory = tempfile::tempdir().unwrap();
        let path = directory.path().join("ampersands.md");
        let fixture = |expected: &str| {
            format!(
                "```click\ntheorem bound(x: int32) {{\n    requires x <= 5 && x >= 0;\n    ensures x <= 10;\n}}\n```\n\n```expect\n{expected}\n```\n"
            )
        };
        fs::write(&path, fixture("fail: Click writes conjunction as `and`")).unwrap();
        verify_target(&path).unwrap();
        fs::write(&path, fixture("pass")).unwrap();
        let error = verify_target(&path).unwrap_err();
        assert!(error.contains("syntax error"), "{error}");
    }

    /// `--start-at` and `--max-sites` select a run of containers in path
    /// order, `--time-limit` stops starting them, and each partial run names
    /// the next container in an inclusive resume command.
    #[test]
    fn lowering_audits_select_and_pace_whole_containers() {
        let directory = tempfile::tempdir().unwrap();
        for name in ["a.md", "b.md", "c.md"] {
            fs::write(
                directory.path().join(name),
                "```click\ntheorem bound(x: int32) {\n    requires x <= 5;\n    ensures x <= 10;\n}\n```\n",
            )
            .unwrap();
        }
        let records = directory.path().join("records/raise-lower.tsv");
        let path = directory.path().to_path_buf();
        let start = |name: &str| SourceLocation {
            path: directory.path().join(name),
            line: 7,
            column: 3,
        };
        let audit = |arguments: LoweringArguments| {
            run(LoweringAudit::RaiseLower, &arguments, &records).unwrap()
        };
        let resume_at = |name: &str| {
            let location = format!("{}:1:1", directory.path().join(name).display());
            format!(
                "--start-at {} {}",
                cli::shell_quote(&location),
                cli::shell_quote(&path.display().to_string())
            )
        };

        let whole = audit(LoweringArguments {
            path: path.clone(),
            ..LoweringArguments::default()
        });
        assert!(!whole.headline.contains("covers"), "{}", whole.headline);
        assert_eq!((whole.resume, whole.stopped), (None, None));

        let bounded = audit(LoweringArguments {
            path: path.clone(),
            start_at: Some(start("b.md")),
            max_containers: Some(1),
            ..LoweringArguments::default()
        });
        assert!(
            bounded.headline.ends_with("covers 1 of 3 proof containers"),
            "{}",
            bounded.headline
        );
        assert_eq!(bounded.stopped, None);
        let resume = bounded.resume.unwrap();
        assert!(
            resume.starts_with("click audit raise-lower --max-sites 1 "),
            "{resume}"
        );
        assert!(resume.ends_with(&resume_at("c.md")), "{resume}");

        let out_of_time = audit(LoweringArguments {
            path: path.clone(),
            claims: vec!["3:1".to_string()],
            time_limit: Some(std::time::Duration::ZERO),
            ..LoweringArguments::default()
        });
        assert!(
            out_of_time
                .headline
                .ends_with("covers 0 of 3 proof containers"),
            "{}",
            out_of_time.headline
        );
        assert!(
            out_of_time
                .stopped
                .unwrap()
                .contains("after 0 of 3 selected proof containers")
        );
        let resume = out_of_time.resume.unwrap();
        assert!(
            resume.starts_with("click audit raise-lower --claim 3:1 --time-limit 0s "),
            "{resume}"
        );
        assert!(resume.ends_with(&resume_at("a.md")), "{resume}");

        let Err(error) = run(
            LoweringAudit::RaiseLower,
            &LoweringArguments {
                path,
                start_at: Some(start("records/raise-lower.tsv")),
                ..LoweringArguments::default()
            },
            &records,
        ) else {
            panic!("a cursor at no proof container is refused");
        };
        assert!(error.contains("is not a proof container"), "{error}");
    }

    /// An mdtest's claims are named as `click verify` names them, by the
    /// Markdown file and its line, and a failure's reproduce command selects
    /// exactly that claim's records, as do its printed name and a location
    /// in its clause.
    #[test]
    fn an_mdtest_failure_reproduce_command_selects_its_claim() {
        let directory = tempfile::tempdir().unwrap();
        let fixture = "# Two claims\n\n```click\ntheorem low(x: int32) {\n    requires x <= 5;\n    ensures x <= 10;\n}\ntheorem high(x: int32) {\n    requires x <= 50;\n    ensures x <= 100;\n}\n```\n";
        for name in ["a.md", "b.md"] {
            fs::write(directory.path().join(name), fixture).unwrap();
        }
        let records = directory.path().join("records/raise-lower.tsv");
        let audit = |claims: Vec<String>| {
            let report = run(
                LoweringAudit::RaiseLower,
                &LoweringArguments {
                    path: directory.path().to_path_buf(),
                    claims,
                    ..LoweringArguments::default()
                },
                &records,
            )
            .unwrap();
            (report.headline, fs::read_to_string(&records).unwrap())
        };
        let (whole_headline, whole) = audit(Vec::new());
        // `high`'s claim is its `ensures`, on line 10 of the Markdown file.
        let identity = "a.md:10:5";
        let record = whole
            .lines()
            .find(|line| line.split('\t').nth(3) == Some(identity))
            .unwrap_or_else(|| panic!("{whole}"));
        let printed = record.split('\t').nth(11).unwrap().to_string();
        assert_eq!(printed, "a.md:10:5 (in high)");
        // A failure built from one of its records prints the claim's name
        // and reproduces with a command whose `--claim` is its identity.
        let failure = &raise_lower_failures(&format!(
            "differs\t{}\n",
            record.split_once('\t').unwrap().1
        ))[0];
        assert_eq!(failure.shown, printed);
        let reproduce = failure.reproduce(LoweringAudit::RaiseLower);
        let requested = reproduce
            .strip_prefix("click audit raise-lower --claim ")
            .and_then(|rest| rest.split_once(' '))
            .map(|(claim, _)| claim.to_string())
            .unwrap_or_else(|| panic!("{reproduce}"));
        assert_eq!(requested, identity);
        // The claim's records, counted as the report counts them.
        let selected = whole
            .lines()
            .filter(|line| line.split('\t').nth(3) == Some(identity))
            .map(|line| format!("{line}\n"))
            .collect::<String>();
        let counts = raise_lower_counts(&selected);
        assert!(counts.checked > 0, "{whole}");
        for requested in [requested, printed, "a.md:10".to_string()] {
            let (headline, _) = audit(vec![requested.clone()]);
            assert!(
                headline.contains(&format!("of {} facts checked", counts.checked))
                    && headline != whole_headline,
                "`{requested}` selects exactly the claim's records: {headline}\n{selected}"
            );
        }
        let (other, _) = audit(vec!["b.md:6:5".to_string()]);
        assert!(other.contains("facts checked"), "{other}");
    }

    /// A fact counts once per container, claim and rendering; a fact at no
    /// fixed state counts only as not checkable.
    #[test]
    fn the_raise_lower_headline_counts_distinct_facts() {
        let lines = [
            record("same", "4:1", "x == 1", "a.md"),
            record("same", "4:1", "x == 1", "a.md"),
            record("unraised", "4:1", "y == 2", "a.md"),
            record("unraised", "4:1", "y == 2", "a.md"),
            record("differs", "4:1", "y == 2", "b.md"),
            record("no-state", "9:1", "z == 3", "a.md"),
        ]
        .concat();
        let headline = headline(
            LoweringAudit::RaiseLower,
            &raise_lower_counts(&lines),
            Path::new("r.tsv"),
        );
        assert!(
            headline.starts_with(
                "raise-lower audit: 2 failing of 3 facts checked (66.7%); 1 not checkable"
            ),
            "{headline}"
        );
        assert!(
            headline.contains("1 unraised, 0 unlowered, 1 differs, 0 polarity"),
            "{headline}"
        );
    }

    /// A fact-dependent term or path choice fails; a refusal is tracked.
    #[test]
    fn the_fact_stability_headline_counts_failing_lowerings() {
        let lines = "differs\ts\ta\tb\tt\npaths:2\ts\ta\t\tt\nrefused\ts\ta\t\tt\n\
                     differs\tprogram read: prune\ta\tb\tt\n\
                     differs\tprogram read: version-alias\ta\tb\tt\n\
                     differs\tprogram read: version-alias\tc\td\tt\n\
                     differs\tfact-chosen (r): s\ta\t\tt\n\
                     read-resolved\ts\ta\tb\tt\n";
        let counts = fact_stability_counts(lines, 40);
        let headline = headline(LoweringAudit::FactStability, &counts, Path::new("f.tsv"));
        assert!(
            headline.starts_with(
                "fact-stability audit: 6 failing of 40 lowerings and reads checked (15.0%); 1 refused without facts (tracked); 1 refused but fact-chosen; 1 read-resolved (tracked);"
            ),
            "{headline}"
        );
        assert!(
            headline.contains(
                "program reads: 1 prune, 0 definedness, 2 version-alias, 0 value-fold, 0 id-only;"
            ),
            "{headline}"
        );
        assert_eq!(counts.outcomes["read version-alias"], 2);
    }
}
