# `click expand` command

`click expand` replaces selected smart proof source with the checked operations
attributed to that success, rendered as an explicit Surface Click proof. It
verifies the selected proof unit before emitting the complete rewritten file.
Other proof units in that file can still fail. Run [`click verify`](verify.md)
on the rewritten file to check them all.

Use expansion to optimize or audit a proof that already verifies. Repair
failing proofs before expanding them.

The rewrite removes avoidable planning and search while retaining the
unavoidable cost of parsing and directly checking the selected operations. A
smart hotspot should become approximately as cheap as that explicit checked
proof permits. A slow emitted simple operation is a verifier defect rather than
another expansion candidate.

An unnamed resource witness can be rendered as `result` when it is exactly
the checked return pointer. Expansion rechecks that this form denotes
the same premise, including inside address casts and `at(...)` expressions.

## Synopsis

```text
usage: click expand [--work-limit <UNITS>] [--time-limit <DURATION>] [--output <PATH> | --in-place] <sidecar.click|mdtest.md>:<line>[:<column>]
       click expand --claim <PATH:LINE[:COLUMN]|program.termination> [--work-limit <UNITS>] [--time-limit <DURATION>] [--output <PATH> | --in-place] <sidecar.click|mdtest.md>
```

Replace the following:

- `UNITS`: the deterministic work budget of each of the command's two
  phases, generating the expansion and checking it; the default is
  `50000000`, `click verify`'s budget.
- `DURATION`: the whole command's wall-clock crash-containment bound; the
  default is `10m`.
- `PATH`: a path beside the input for the complete rewritten sidecar or mdtest.
- `LINE` and `COLUMN`: one-based coordinates selecting a smart tactic. The
  column may be omitted when the line starts exactly one smart tactic.
- `--claim PATH:LINE[:COLUMN]` selects the innermost claim whose clause or
  proof covers that line of the target, and all of its smart tactics. A
  claim's printed name is such a location; see [Claim names](#claim-names).

## Selection

The location form selects one smart tactic by where it is written, at any
nesting depth: in a proof `branch`, `if`, `cases`, or `match` arm, a call's
`outcomes` arm, a loop's `initialize` or `maintain` phase, or the body of a
`have`. Coordinates in an mdtest refer to the Markdown file, not to the
extracted Click block.

- `PATH:LINE:COLUMN` selects the innermost smart tactic whose source text
  contains that position, so any column inside the tactic works, not only its
  first character.
- `PATH:LINE` selects the one smart tactic that starts on that line. When the
  line starts several, the command fails and lists each candidate as a
  `PATH:LINE:COLUMN` location to rerun with.
- The implicit tail is written as nothing, so it is selected where it would
  be written: at the claim of an omitted proof, at the closing brace of a
  grouped contract whose proof is omitted, and at the closing brace of a
  written `by { ... }` script, whose tail runs the C the script leaves and
  closes what is still open. Expanding a script's tail writes what it did
  after the script's last written tactic: the steps and splits that run the
  C it left, or, where the script already reaches function exit, the
  closers. Closers after a split stay with the rewritten script's own tail,
  which `--claim` writes out.
- A loop phase's `by { ... }` script is the exception: its closing brace
  selects nothing, and the closer that ends the phase at the back edge has
  no location of its own. Expand it through the phase claim, `--claim` at
  the `initialize` or `maintain` keyword, which rewrites the whole phase from
  its checked certificate. Selecting a `maintain` script's written trailing
  `close()` also rewrites the whole phase, so each closer stays with the
  states and premises it used.
- A location outside every smart tactic, such as a blank column or the brace
  that closes a non-smart `have`, fails with a diagnostic instead of selecting
  a neighbor.

The locations `click verify` prints are accepted as written: the `--> PATH:LINE:COLUMN`
line of a diagnostic, and the `LINE` of its `tactic@LINE` or
`tactic@LINE:COLUMN` heading, which carries a column exactly when its line
starts more than one tactic.

Expansion writes what a site's search found. A smart tactic (`close()`,
`deduce`, `step_until`, or the implicit tail that ends every script and
is all of an omitted proof) is replaced by the simple steps it checked: for the
tail, the steps, splits, and closers that run the remaining C and close each
goal, and at a loop back edge one `have <member> by { ... }` per invariant
bundle member not already available as a fact. Expansion keeps a named theorem application as `apply(t(x))` and retains
proofs of its open requirements in `have` steps.
Expansion writes checked goal closers as `close()`. Handwritten tactics
outside the selected replacement keep their spelling.
Whole-claim expansion replays the selected proof with proof search disabled.
Use [`click verify --checked-only`](verify.md) to repeat that check after editing
an expanded proof. Expanding one tactic allows the untouched tactics in the
same proof to use their existing search.

The implicit closer that proves a `step()` or `fold` requirement is written
into that step, as
`step() by { ... }` or as its `requires` entries.

A `close()` inside a written `have` body can be selected at its own
location. Expansion rewrites the selected tactic and preserves its neighbors.
A closer that succeeds on the direct check can expand to itself. The same
selection works inside an `if` or `cases` arm in a `have` body, and in a
`have` in a loop's `initialize` phase. A smart `all` whose site owns its
body expands as a whole.

The claim form expands every smart tactic in one named claim and is
useful when aggregate smart work matters even though no individual site is
slow. The claim is selected by its [name](#claim-names) or by any location
its clause or proof covers: `--claim PATH:LINE` or `--claim
PATH:LINE:COLUMN`, where `PATH` is the target
sidecar or mdtest (in Markdown coordinates for an mdtest). A claim covers its
source from the clause keyword (`ensures`, `owns`, `produces`, `exceptional
ensures`) through the end of its `by`, a loop phase's proof, or a function's
grouped proof; a clause without its own `by` that the grouped proof covers
selects that grouped proof. A loop phase's proof written in a `loop` tactic,
from its `initialize` or `maintain` keyword through the end of its `by`, is a
claim inside the proof that writes it, and a location there selects the phase
rather than that proof. The `loop` keyword selects the first of `initialize`
and `maintain` that the tactic leaves to automation. Without a column the line must touch exactly one claim, not
counting a claim around another one the line touches; otherwise the command
fails and lists each claim as a `PATH:LINE:COLUMN` location to rerun with. A
line that no claim covers fails with `no claim's clause or proof covers this
line`. Source-cursor and claim expansion use the same checked theorem verification
path.

A loop phase claim rewrites only that phase: its written `by` clause becomes
the phase's checked certificate, and a phase the `loop` tactic leaves to
automation is written out as an explicit `initialize by { ... }` or
`maintain by { ... }` at the end of the tactic's body. The rest of the proof is
left as written, and the proof that writes the `loop` tactic is verified with
the rewrite. A `loop` tactic does not write which C loop it proves; checked
execution binds it, so expanding a phase checks that proof. Expanding the
`loop` keyword again writes the next omitted phase. As for any claim, a phase
without smart tactics is rewritten as its checked certificate.

### Claim names

Click names each proof obligation by where it is written, as
`PATH:LINE:COLUMN`. Diagnostics, `click profile`, and `click audit` print the
name, and `click expand --claim` and `click audit --claim` accept it, or any
other location the claim covers. `click verify --trace-proof` takes the
function, theorem, or user-defined tactic that owns the claim.

| Written at | Claim |
| --- | --- |
| An `ensures`, `owns`, or `produces` keyword | That clause. An `owns` clause's claim is its return obligation: the function gives back what it was lent. A clause that names an aggregate resource is one claim however many members it covers. |
| An `exceptional` keyword | That `exceptional ensures` clause. |
| The `by` of a grouped proof (`{ ... } by { ... }`) | The grouped proof, which proves every clause without its own `by` and any inherited guarantees; also a tactic's proof. |
| The closing brace of a contract | The implicit proof of its inherited guarantees, when it has no grouped proof. |
| An `initialize` or `maintain` keyword in a `loop` tactic | That loop phase's proof. |
| A `loop` tactic's keyword | The first of its `initialize` and `maintain` phases the tactic leaves to automation. |
| A function's name | The body-safety obligation of a contract that states no claim. |
| `program.termination` | The whole-program termination claim. |

An inherited guarantee belongs to the implementation's grouped proof,
including when the implementation leaves that proof implicit. A failure
reports the interface clause that supplied the guarantee. `consumes`, `views`,
`requires`, and `constructs` state no obligation of their own and have no
name. A generic theorem is proved once, so its claims have one name at every
type.

Generated execution arms may retain logical proof operations after their last
C step, such as revealing a predicate on the returned state. Their checked
entry and join still require the C path to finish; a logical operation cannot
replace a missing C transition. `mdtests/sort3_sorted.md` covers whole-claim
expansion with `reveal` after execution.

Selection never changes how tactics are numbered: `click profile`, `click
audit`, and tactic timing keep their flat per-claim source indices, and a
tactic inside a `have` body is addressed by its enclosing `have`'s index plus
its written position in each body, and, inside an `if` or `cases` arm there,
by which arm and its written position in that arm.

The selected proof unit must verify before rewriting. Click verifies the
complete rewritten proof unit before any output is written. Imported theorem
statements and unselected called-function contracts remain interface
assumptions; their proof bodies are not executed. Only the selected entry
module is rewritten, and imported source text is preserved byte for byte.

Generic theorem bodies are checked with rigid arbitrary type parameters.
Their proofs can be expanded and rechecked without a concrete client or a
selected type instance; expansion preserves the generic declaration.

## Options

| Option | Meaning |
| --- | --- |
| `--claim LABEL` | Expand all smart tactics in one named claim, including one loop phase, instead of selecting a tactic by location. `--claim PATH:LINE[:COLUMN]` names the innermost claim whose clause or proof covers that line of the target. |
| `--work-limit UNITS` | Set the deterministic work budget of each phase. Generating the expansion (reading the inputs, selecting the tactic and finding its certificate) and checking the generated proof are charged to separate budgets of `UNITS` each: finding a proof fits the budget a verification gets, and the expanded proof is valid within that budget on its own. A budget that runs out fails the command with `work limit reached:` and names its phase, `the expansion generation phase` or `the expansion check phase`. The default is `50000000`, `click verify`'s. |
| `--time-limit DURATION` | Set the wall-clock crash-containment bound of the whole command. The default is `10m`. It stops a hung or CPU-starved run and is not a verdict about the proof; smart search inside the expansion is bounded by its deterministic smart work budget, not by a clock. |
| `--output PATH` | Write the complete verified rewrite in the input's directory. |
| `--in-place` | Atomically replace the input only after verification succeeds. |
| `-h`, `--help` | Print command help and exit successfully. |
| `--` | Stop option parsing before the positional target. |

`--output` and `--in-place` are mutually exclusive. Repeating a single-use
option is an error.

## Output location and source context

Write review copies beside the input with `--output`. This preserves the
relative `verifying` and import paths, so you can verify and profile the copy
there and copy it over the original after review. The same directory
requirement applies to Markdown fixtures, which can also use local Click
imports and project configuration.

For a prepared import sidecar, use `--in-place`. To keep a separate baseline
or to benchmark the rewrite in isolation, use a separate checkout with the
input and its dependencies in their original layout.

## Output and exit behavior

Without an output option, the command writes the complete rewritten source to
standard output. An empty expansion deletes the selected tactic because the
smart success contributed no surface-expressible steps. A tactic written inside
a `branch` arm whose C path verification proved infeasible expands the same
way: the arm never runs, so the rewrite removes the tactic rather than
reporting a missing source occurrence.

Arithmetic expansion writes each intermediate derivation once as an ordinary
`have`, then reuses the established fact through explicit premises. A grouped closure proves each open claim in a `have` and
then closes each goal in contract order.

The command exits with status 1 and writes no requested artifact when
selection, expansion extraction, or rewritten proof verification fails, a
work budget is exhausted, the crash-containment bound stops the run, or file
output fails. In-place output uses an adjacent temporary file
and an atomic rename after all checks pass.

Both site and whole-function-claim expansion reject diagnostic-only printed
forms of unnamed kernel values with a missing-surface-name error. Whole-claim
errors also identify the function, claim kind, and original proof location; a
rendered placeholder such as `…` is not reported as a syntax error in a
generated file. For a project, this validation resolves the rewritten entry with
its original import graph, retaining imported resources and declarations.

A claim expansion whose explicit proof would nest `match`, `branch`, and proof
`if` regions past the checked drivers' bound of eleven is refused before it is
rewritten, with the diagnostic verification gives such a proof: move an inner
region into a contracted helper, or prove part of it in a `have`.

A whole-function claim writes sequential early returns one after another:
when a proof `if`'s `then` arm reaches function exit and its `else` arm ends in
the next execution split, that split follows the `if` instead of nesting in
its `else` arm. The tactics after the `if` belong to the one live arm, so the
proof is the same, and its nesting does not grow with the number of returns.

## Examples

Write one expansion to standard output:

```console
click expand path/to/file.click:LINE:COLUMN
```

Select the only smart tactic on a line:

```console
click expand path/to/file.click:LINE
```

Expand one claim into a review file:

```console
click expand --claim path/to/file.click:LINE \
    --output path/to/file.expanded.click path/to/file.click
```

## Related commands

Use a recommendation from [`click profile`](profile.md), then verify the exact
output with [`click verify`](verify.md). [`click audit`](audit.md) applies the
same boundary systematically. The [expansion concept](../../concepts/expansion.md)
explains why the rewrite is trusted only after ordinary verification of the
rewritten source.

Execution-theorem expansion retains the same no-code tactic procedure
signatures and scoped unselected contract interfaces as ordinary verification.
Imported tactic bodies remain separate verification units. Theorem and import
justification cycle checks still apply. The integration regression is
`mdtests/execution_theorem_imported_tactic.md`.
