# `click audit` command

`click audit` checks three promises Click makes about every proof in the
selected proof containers. Each audit ends with one headline: how many of the
items it checked fail.

| Audit | Checks | Items |
|---|---|---|
| `expansion` | every smart tactic expands to a simple proof that verifies | smart-tactic sites |
| `raise-lower` | every fact and goal a step holds raises to Surface syntax that lowers back to the same term ([raise-lower principle](../../internals/raise-lower-principle.md)) | distinct facts and goals |
| `fact-stability` | lowering and C program reads never depend on the facts available ([fact-stable lowering](../../internals/raise-lower-principle.md#lowering-is-fact-stable)) | lowerings and reads |

With no audit named, all three run on the same target and the run ends with
an `AUDITS:` block of their headlines. Only the expansion audit's failures
fail the command; the lowering audits are tracked. Any audit that stops at its
`--time-limit` also fails it.

## Synopsis

```text
usage: click audit [expansion|raise-lower|fact-stability] [OPTIONS] <sidecar.click|example-project|examples-directory|mdtest.md|mdtests-directory|repository-root>
```

## Lowering audits

`raise-lower` and `fact-stability` verify each selected proof container once,
on its own verifier thread, with their records on. They write
`raise-lower.tsv` and `fact-stability.tsv` under `--records DIR` (default
`target/click-audit`); each record's last field names its container.

They take the options all three audits share, applied to whole proof
containers in path order. A lowering audit always verifies every selected container, so
`--keep-going` is its default and has no effect. `--start-at PATH:LINE:COLUMN`
resumes at the container `PATH`, ignoring the line and column, and is refused
when `PATH` is not one of the audited containers. `--max-sites COUNT` verifies
at most `COUNT` containers. `--time-limit` has no default here: when given, the
audit starts no further container once it has passed, lets the containers
already started finish, and fails the run. A run that
covers only some containers ends its headline with `covers N of M proof
containers` and prints a `RESUME:` command that starts at the next one. Each
run replaces the records, so a resumed run's records and headline cover only
the containers it verified. The expansion audit's other options are refused
when a lowering audit runs alone, and apply only to the expansion audit when
all three run.

The raise-lower headline counts a fact once per container, claim and
rendering, however many steps restate it. A fact fails when it has no raised
form (`unraised`), its raised form does not lower (`unlowered`), or it lowers
to another term (`differs`) or the other polarity of the same comparison
(`polarity`). A pure proof (a theorem, a lemma, a termination check) raises
and lowers in its own context; a program proof's fact at no fixed program
state cannot be raised there and is reported as not checkable. The fact-stability headline counts lowerings
whose term facts changed (`differs`) or among whose paths facts chose
(`paths`), and C program reads whose outcomes facts changed, which are
`differs` lines at site `program read: <cause>`; `refused` lowerings are
tracked. A lowering refused without facts whose term under facts took a
route where facts chose part of it (a rewrite through a recorded equality,
say) is not merely refused: it is a `differs` line at site
`fact-chosen (<routes>): <site>`, counted as `refused but fact-chosen`. It
then counts the failing program reads by cause: `prune` (facts
chose among the read's cases), `definedness` (facts decided that it is
defined), `version-alias` (facts selected the cell or version it reads),
`value-fold` (facts replaced it by another value) and `id-only` (equal but for
shared-term allocation ids; a shared term prints its content fingerprint). The causes are defined in
[fact-stable lowering](../../internals/raise-lower-principle.md#lowering-is-fact-stable).
Each proposition is also lowered without facts a second time with every read
kept as written; a different result is a `read-resolved` line, a lowering that
decided something by the value a store left in a cell. These are tracked.

```text
fact-stability audit: 418 failing of 570416 lowerings and reads checked (0.1%); 516 refused without facts (tracked); 0 refused but fact-chosen; 0 read-resolved (tracked); program reads: 212 prune, 0 definedness, 161 version-alias, 41 value-fold, 0 id-only; records: target/click-audit/fact-stability.tsv
```

### Reading and reproducing failures

After its headline, a lowering audit prints its first ten failures in full:
the outcome, the claim (raise-lower) or lowering site (fact stability), the
container, the fact as rendered, its raised form or fact-free lowering, what
that lowered to for `differs`, and a command that reproduces just that
failure:

```text
raise-lower audit: 4 failing of 22 facts checked (18.2%); 6 not checkable (no fixed state); ...
  4. unraised in `arena_prefix_free_reads_region_arena.md:78:3 (in arena_release)` (arena_prefix_free_reads_region_arena.md)
       fact: viewable((byte_offset(old(region->arena), s * 4) as (uint8 *))[0..(e - s) * 4])
       reproduce: click audit raise-lower --claim arena_prefix_free_reads_region_arena.md:78:3 arena_prefix_free_reads_region_arena.md
```

Every failure, with its reproduce command, is in `raise-lower.failures.tsv` or
`fact-stability.failures.tsv` beside the records: outcome, container, claim or
site, fact, raised form or fact-free lowering, lowered form, command. A
reproduce command audits only that container, and `--claim CLAIM` (repeatable)
counts and lists only that claim's raise-lower facts. The expansion audit
prints a reproduce command for each failing site, and writes every failing
site or container to `expansion.failures.tsv` in the same columns.

Each `raise-lower.tsv` record ends with the reasons the raiser noted for
reads it could not spell while raising that fact, for an `unraised` record
with no such reason the innermost term it could not spell, and, for an
`unlowered` record, the lowering error, separated by `; ` (the eleventh field,
empty when there are none), then the claim's printed name,
`PATH:LINE:COLUMN (in OWNER)` (the twelfth field; the claim field holds the
bare `PATH:LINE:COLUMN` that `--claim` takes):

| Reason | Meaning |
|---|---|
| `point read: its version point has no name` | the read's version point is no recorded point, so no selector names it |
| `point read: its named point has no recorded state` | a selector names the version point, but no state is recorded under it |
| `point read: the recorded state at its point selects another version` | the point is named, but a read there names the cell at another version |
| `point read: no place spells its cell at its point` | no declaration or address expression spells the cell |
| `pointer load at a point: ...`, `pointer load at a snapshot: ...` | a loaded pointer inside an address that no route spelled, with whether its point is named or its memory matches a recorded point |
| `lowering: ...` | on an `unlowered` record, the first line of the error lowering the raised form reported: the step and its cause |
| `unspelled: <sort> <constructor>` | on an `unraised` record no other reason explains, the innermost term the raiser failed to spell on the chain that failed: its sort (`proposition`, `term`, `machine`, `integer`, `bool`, `algebraic`, `pointer`) and kernel constructor, such as `unspelled: machine IntegerAddress`; a proposition names its census kind, such as `unspelled: proposition condition:Compare(int32 <=)`, when no term in it failed |

Count them over a run with, for example,
`awk -F'\t' '$1 != "same" && $11 != "" { n[$11]++ } END { for (r in n) print n[r], r }' raise-lower.tsv`.

A container that does not verify as its expectation says is counted after
the headline and listed in `raise-lower.unexpected.tsv` or
`fact-stability.unexpected.tsv`. The audit does not judge it: the gate and the
nightly tests own verification verdicts.

## Expansion audit

The expansion audit inventories source-addressable smart tactics, expands
selected sites, and verifies each rewritten proof unit. A whole-claim rewrite
must verify with search disabled. This lets a written `close()` check a fact
directly, as it does in an expanded certificate.

## Target selection

`TARGET` can be a sidecar, example project, examples directory, mdtest,
mdtests directory, or repository root. A repository-root audit covers both
`examples/` and `mdtests/`. `--claim`, `--changed-since`, and `--start-at`
narrow that target; their exact interaction and defaults are listed below.
For a sidecar with Click imports, the inventory contains only smart sites owned
by the selected entry module. Its imports resolve within its project root,
as under `click verify`. The retained session keeps imported interfaces
fixed while checking each rewritten local proof; audit the library path itself
to select library sites.

Expected-failure mdtests are excluded before runtime discovery or input
preparation. They contribute no audit sites, including when selected alone.
A mixed selection still audits its positive sources, and syntax or input
errors in a positive fixture fail the audit.

The inventory includes smart tactics inside ordinary `have` bodies, including
nested bodies and checked proof arms. A smart container owns its body: its
inner aliases count as one site. Audit and profile use the same source table
as location-based expansion.

A claim with no smart site can still rely on the implicit closer. It proves a bare simple tactic's open
requirement, such as a `step()`'s
precondition or a `fold`'s body fact. The inventory finds these claims by
verifying each source once and lists each as one `implicit closer` site, so
they are audited too. A source with no smart site that fails this verification
fails the audit; one with smart sites is reported by its session.

## Checks

A wholly selected claim is expanded once with all its smart sites. The
rewrite must pass retained and cold verification.
Cold replay disables proof search inside the selected claim and its nested
proofs. It also rejects monitored discovery, including ambient and
proposition search. Neighboring claims and modeled
workers keep their ordinary verification policy. A selected claim that cold
replay did not visit fails the audit.

A cursor, site cap, or changed-source selection can select part of a claim.
Audit rewrites the selected sites together and checks that the emitted regions
contain only simple tactics. An emitted `close()` must check its goal directly
during cold verification. The rewritten unit also passes retained verification.
Unselected automation is available in both checks.

Each phase has a deterministic work budget. Replay uses the usual per-tactic
budgets and the input-sized work allowances of the checked operations that
define them. An allowance failure identifies the operation and its enclosing
tactic when available. Use the verifier's scaling tests to measure work across
multiple input and context sizes.

The verbose report shows original and rewritten cold work, the number of
lines containing written tactic tokens, and the selected proof's lines per
second. About 300 lines per second is acceptable and 700 is good. Audit
highlights a work increase above both twice the original and the configured
slack. These measurements are diagnostic. Phase time limits contain hung or
starved runs. The whole-run deadline interrupts phases cooperatively and leaves
the phase watchdog's configured time limit in place.

## Options and defaults

| Option | Default | Meaning |
| --- | ---: | --- |
| `--session-work-limit UNITS` | `100000000` | Budget each source's smart-site inventory, and each original-sidecar session initialization. |
| `--expansion-work-limit UNITS` | `50000000` | Budget the deterministic work of one expansion or re-expansion. |
| `--verification-work-limit UNITS` | `50000000` | Budget the deterministic work of one retained or cold proof-unit verification. |
| `--performance-slack UNITS` | `10000` | Set the minimum work increase to highlight in the report. |
| `--slow-site-limit UNITS` | `10000` | Deprecated alias for `--performance-slack`. |
| `--session-time-limit DURATION` | `10m` | Contain a hung inventory or session initialization. |
| `--discovery-time-limit DURATION` | `10m` | Compatibility alias for `--session-time-limit`. |
| `--expansion-time-limit DURATION` | `10m` | Contain a hung expansion or re-expansion. |
| `--verification-time-limit DURATION` | `10m` | Contain a hung proof-unit verification. |
| `--time-limit DURATION` | `10m` (expansion), none (lowering) | Limit the whole audit, including inventory; print a resume cursor when sites are known. A lowering audit stops starting containers. |
| `--start-at PATH:LINE:COLUMN` | none | Resume inclusively at a source location; a lowering audit resumes at the container `PATH`. |
| `--claim CLAIM` | all | Select a claim by its [name](expand.md#claim-names), `PATH:LINE[:COLUMN]`: the claim whose clause or proof covers that line of an audited sidecar or mdtest (Markdown lines), as `click expand --claim` resolves it, except that a line of a loop phase written in a `loop` tactic selects the proof that writes the tactic, whose sites include the phase's. Repeat the option to select several claims. |
| `--changed-since REVISION` | none | Select claims affected since a Git revision. |
| `--verbose` | off | Include phase costs, proof size, and throughput for each claim batch. |
| `--keep-going` | off (expansion), on (lowering) | Continue after failures instead of stopping at the first failure. |
| `--exclude PATH` | none | Leave out a proof container, or every one under a directory. Repeat the option for several. A path that matches nothing in the audited path is an error. |
| `--max-sites COUNT` | unlimited | Run a positive bounded number of sites (proof containers, for a lowering audit) and print the next cursor. |
| `-h`, `--help` | none | Print command help and exit successfully. |

Duplicate claim selection, a zero site count, an unknown claim, and an
ambiguous claim across sidecars are errors.

## Output and exit behavior

Passing progress is one row per claim. A claim failure prints a command for
that selection and an inclusive resume command for the larger run. A bounded
or timed-out run prints a resumable command with its selection and output mode. After inventory, its `--start-at` cursor retries the unfinished site
inclusively. If preparation is interrupted before sites are known, the summary
reports that no sites were audited and the command restarts the same selection,
retaining an existing cursor if one was supplied. The summary distinguishes
passing sites, site failures, claim failures, session failures, and incomplete
work.

The command exits with status 1 for any audit failure or exhausted hard limit.
The full audit runs in the nightly workflow and is a release check.

## Example

Audit all examples and mdtests, continuing long enough to collect independent
failures:

```console
click audit --keep-going .
```

## Related commands

Use [`click verify`](verify.md) for ordinary correctness and
[`click profile`](profile.md) for performance diagnosis. The
[auditing concept](../../concepts/audit.md) explains how audit extends the
checks performed by [`click expand`](expand.md).
