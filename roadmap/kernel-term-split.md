# KernelTerm / SurfaceTerm: finish the representation split

Soundness: incomplete. Native expression bridges can preserve proof rules that
the common representation does not yet handle directly. Removing a bridge
before its callers move can lose proofs or prevent checked expansion.

The maintainer made this launch work on 2026-11-24 because recurring verifier
bugs trace back to the unfinished split.

## Goal

`SurfaceTerm` represents source expressions. `KernelTerm` is the typed,
immutable expression DAG for supported kernel expressions. Use one
representation for expression children throughout evaluation, storage, checking,
rewriting and raising. Typed views and explicit API adapters can remain.
Memory state, resource, allocation and execution-event identities may remain
opaque semantic payloads.

The two types, the major producer and storage handoffs, and the common raising
and certificate boundaries are in place. Every shared Integer retains one
typed kernel root. Affine checking, fold comparison keys and scoped resource
substitution read retained Integer children. Opaque machine inputs retain
their written operand or observation handle in typed nodes. A call with
an opaque input retains the exact producer's argument slot. Selected readers
still use native views of these operands. Completed slices and their
validation are in the [migration history][history].

## Old names

A type or function named `Old…` belongs to the native representation this
item retires; its replacement is the `KernelTerm` form named beside it.
"Native", "legacy" and "compat" in older names mean the same and are being
renamed to "old". Renamed so far:

| Old | Replacement |
| --- | --- |
| `OldPointer` | Done: deleted. `Pointer`, the written view of the kernel handle `SharedPointer` (node `KernelPointer`; array object `ArrayObject` over `KernelArrayObject`, bounds `SubobjectBounds` over `KernelSubobjectBounds`) |
| `KernelTerm::old_pointer_value`, `old_pointer_argument` | the retained `SharedPointer` itself |
| `OldMachineTerm` | `KernelTerm` machine nodes (`MachineBinary`, `MachineCast`, …) |
| `MachineOperandView::Old`, `MachineLeaf::Old` | `MachineOperandView::Shared` |
| `old_form()` (was `native_compat()`), `old_term()` (was `legacy_term()`) | the retained kernel value |
| `OldConditionTerm` | `KernelTerm` Boolean nodes |
| `OldAddressOffset` | Done: deleted. `AddressOffset`, the written view of `SharedAddressOffset` (node `KernelAddressOffset`) |
| `OldAddress` | Done: deleted. `Address`, the written view of the kernel handle `SharedAddress` (interned block identity, producer atom, shared offset) |
| `old_condition`, `old_boolean_value`, `old_boolean_argument` (were `*_native`) | the retained Boolean `KernelTerm` |

## Closure checklist

| Remaining boundary | Live callers | Close when |
| --- | --- | --- |
| Native expression inputs | [Typed scalar inputs][kernel-term] retain their exact carrier and original expression or producer slot. Opaque C value records and descriptors that the structural importer refuses remain explicit native inputs. Semantic argument observations borrow those inputs. | Complete. The generic expression payload and its Integer and algebraic readers are gone. Fold dependencies and variable collection distinguish typed scalar inputs from opaque call descriptors. |
| Pointer and address expression children | [Retained contract displacements][offsets], address keys and pointer bounds use retained expression keys for their indices and widths. Ownership and aliasing still consume address and state descriptors. Selected read leaves carry the original load identity. | Preserve index identities, widths, pointer metadata and program points through raising, checking and replay. |
| Stored values, calls and proposition operands | [Stored values][descriptor-values] and [resource fields][resource-fields] use retained keys for selected pointer, scalar and call operands. Memory cells can keep numeric producer roots and reuse them for same-type reads. Native descriptor input and output remain available. Selected proposition and [certification][contract-claims] paths still use exact native views. | Preserve fact and certificate identity, exact argument spellings, and supported refusal behavior at the final boundary. |
| Final common boundary | [Surface raising][raising] reads retained Boolean calls, connectives, and stored algebraic equality operands directly. Algebraic constructors use the common renderer for typed fields and literals. Certificate completion classifies retained Boolean conditions without constructing their native connective tree. Selected comparison operands and other family-specific naming and rewrite adapters remain. | Check that supported term operands round-trip through the common representation. Keep introducing names and typed frontend ASTs. Retire duplicate expression conversion paths, then remove this roadmap item after validation. |

## Delivery sequence

1. Completed. Move Integer checking and rewriting to retained operands and
   delete the paired storage and reverse link.
2. Completed. Retire generic native expression payloads and give exact scalar
   call arguments typed views of their producer slots.
3. Move pointer, address, and stored-value identity and exact-cell reads to
   retained expression operands.
4. Close the raising and certificate boundaries, validate, and remove this
   item.

Recent slices: 81794d9a deletes the unused native Boolean payload adapter,
ab99c280 keeps explicitly written machine inputs in typed nodes, and
edaf815f exercises retained Integer readers with equivalent cache state;
later merges retain fold, stored-value and machine-quantity readers.

## Numbered plan for retiring OldMachineTerm and OldConditionTerm

Baseline on 2026-11-29 at master commit `9d01368167`: both enums still
compile, with 20 machine variants and 19 condition variants. Shared nodes,
typed operand views, and several fact indexes already exist. The primary
condition map retains admitted handles. Its ordering and several iterators
still read the old form. A stored condition can still own an old input, and
a shared machine operand can still own or cache an old tree.

Use the step numbers below in PRs and progress reports. Each row targets one
reviewable PR. If inspection uncovers a larger dependency, record the caller
or failing fixture and split that row into 7a, 7b, etc., keeping later numbers
stable. Close a row when its exit condition is verified on master. Record the
merged PR and the deleted dependency. Report variants remaining separately
from steps closed, since deleting a common arithmetic variant can take much
more work than deleting a leaf.

Use typed Boolean and machine handles over kernel roots at the boundary.
A caller that still requires old syntax owns its conversion during migration.
Preserve the producing declaration, type, load selection and written spelling
when two terms share a logical fact key. Every family below includes its
producers, consumers and tests, including surface and language callers.
Where a shared exporter still returns an old variant, list it as a dependency
and remove that arm with its final caller. Moving the old payload behind an
opaque node leaves the variant open.

Use step 4a as an early test of the retirement strategy. Trace every use of
`BoolApplication`, attempt to remove the enum arm, and compile all targets.
If a generic exporter or a stored-value owner makes deletion impossible,
record the exact dependency and bring that part of step 9 forward before
starting the other Boolean families. Apply the same test to `ThreadHandle`
at step 11 before repeating the machine-family work.

The Step 11 deletion probe at `72f1b06244` removed the
`OldMachineTerm::ThreadHandle` arm and ran
`cargo check --all-targets --features fast-gate`. It reported 69 distinct
source lines in 34 files. These interfaces still require old syntax:

- `SharedMachineIntegerTerm::operand_view` calls
  `KernelTerm::machine_conversion_leaf() -> Option<&OldMachineTerm>`.
  The conversion caches an old thread word even for a typed root.
- `KernelTermExport::machine(&KernelTerm) -> Result<OldMachineTerm, _>`
  exports operands recursively. `StoredMachineTerm::old_form() -> &OldMachineTerm`
  and `KernelTerm::program_value_native_compat() -> Option<&ProgramValue>`
  expose that output to descriptor and program-value readers.
- The modeled pthread store uses `ProgramExpression::Value(ProgramValue)`;
  its `UInt64` payload must be an old word. Local and recorded-state naming
  and the scalar storage key also construct an old leaf for a typed handle.

Step 11a moved pending create storage and direct join lookup to the produced
root in [PR 4938](https://github.com/clicklang/click/pull/4938), verified on
master at `14c7209fa3`. Use `MachineOperandView::thread_handle() -> Option<ThreadHandleId>`
to read an opaque identity. `MachineOperandView::written_leaf()` supplies
the literal's written format and low bits, the variable, or the thread ID
for current and recorded local lookup. Use `SharedMachineIntegerTerm::operand_view()`
to borrow an observed word. A join through an alias still consults the
path's equality graph.

Step 11b removed the old thread-ID enum arm in [PR 4944](https://github.com/clicklang/click/pull/4944),
verified on master at `2332aa0d37`. For a still-native
word field, `KernelTerm::retained_machine_leaf()` returns a word containing a
strong reference to the typed producer. `MachineOperandView::from(&word)`
recovers the root without exporting it. The modeled store needs only that
reference inside its `ProgramExpression::Value`. A descriptor that must lend
a `&ProgramValue` caches the wrapper on the descriptor, since caching a
reference to the producer on the producer itself would form a cycle.
Storage keys and recorded names compare `written_leaf()` independently of
the result carrier. That first deletion admitted only thread handles to the
strong-reference adapter.

**Shared machine results (Steps 11, 19 and 20).** The handoff for any machine
family is `StoredMachineTerm::from_root(root) -> Option<StoredMachineTerm>`.
Inspect the result with `operand_view()` or `root()`. For an execution
result use `into_value(self) -> ExecutionValue`, or return
`ExecutionValue::Shared(root)` directly when no stored descriptor is needed.
This preserves the producer's carrier and binders without rebuilding its
children. For a typed pure-call argument use `PureFunctionArgument::SharedMachine`
with `SharedMachineIntegerTerm::from_shared(format, root)`.

- Step 20's [match probe](https://github.com/clicklang/click/pull/4936)
  reaches `KernelTermExport::machine` → `KernelMatch::export_machine` →
  `OldMachineTerm::AlgebraicMatch`. Return the stored word from a rewrite
  or use the typed call argument at an argument boundary. The match worker
  owns arm substitution, binding names and retirement of its native exporter.
- Step 19's [fold probe](https://github.com/clicklang/click/pull/4933)
  reaches `ExecutionValue::into_native` → `KernelTermExport::argument` →
  `KernelTermExport::machine` → `KernelFold::export_machine` →
  `OldMachineTerm::RangeFold`. Keep the execution result as `ExecutionValue`.
  The fold worker can return a `StoredMachineTerm` from a rewrite that
  currently returns a native word, preserving the original bounds, seed,
  body and binders.

A signature that promises `OldMachineTerm`, `&OldMachineTerm` or the
legacy `ProgramValue` still requires its declared output. Move the consuming
boundary to the retained result before removing the corresponding exporter.
The shared-result test covers both families and checks zero machine exports.

Step 11c merged in [PR 4957](https://github.com/clicklang/click/pull/4957)
at `2ccb43da16`. It introduces integer program-expression leaves directly into
execution's typed result path. The producer keeps the written literal
format separately from its carrier, including all 128 payload bits.
A registered load variable follows the selected read at execution
admission. A variable in a bound Surface expression retains its binder.
Use `MachineOperandView::written_word32()` for the exact bits of a
written signed or unsigned 32-bit literal and
`KernelTerm::machine_word(format, bits)` to produce a computed word.
Arithmetic proof and conversion rules use these interfaces for literal
tests and result constants. A legacy 128-bit expression still checks
that its carrier accepts the input before introducing the result.

The Step 11c working branch, based on `dbc5d1be00`, was also compiled
with both the constant and variable enum arms removed. The production library check reported errors at 583
distinct source lines in 114 files. The source AST's numeric
`ProgramValue` fields, literal-pattern macros, substitution, and
proof readers still consume their native forms. The number of compiler
messages includes repeated macro expansions.

The same probe compiled the library test configuration with both arms
deleted. Its 5,278 diagnostics span 4,686 source lines in 552 files.
The remaining callers include test fixtures that build native words directly.

Step 11d merged in [PR 4963](https://github.com/clicklang/click/pull/4963)
at `fd7f02f6c5`. A captured specification value keeps its selected
producer. A written machine leaf keeps its literal spelling or its declared
variable. Evaluating a program expression still selects its recorded
load. Replaying a promoted 8- or 16-bit variable preserves its original
machine comparison. Borrow a variable from a native word slot with
`word.written_variable()` or directly from a typed operand with
`MachineOperandView::variable()`. Trace and source printers use
`written_leaf()` for literal bits and names.

[PR 4979](https://github.com/clicklang/click/pull/4979) merged at
`fb7f984d07`. All ten commits reached master. Use
`StoredProgramValue::producer_root()` on a captured value to retrieve its
producer or introduce its written leaf directly from the descriptor.
`MachineOperandView::written_literal()` reads the literal at its written
format. Its `constant_at(carrier)` method checks whether that spelling
admits the requested numeric observation.

[PR 4985](https://github.com/clicklang/click/pull/4985) merged at
`0084ce2502`. Machine descriptors retain written leaves on their typed
roots. A captured value keeps its selected producer. A substitution that
leaves a declared variable untouched keeps that variable's root. Opening
a binder with a written leaf also renames its occurrences in a read's
stored state. Fold capture and read summaries use the same written-literal
readers on master at `e3039a9a04` in [PR 4995](https://github.com/clicklang/click/pull/4995).

[PR 5001](https://github.com/clicklang/click/pull/5001) merged at
`12831e5a51`. Use `MachineOperandView::written_literal_bits()` to borrow a
word's format and full `u128` payload independently of the enclosing
carrier. Signed division, remainder and wide shifts use this reader.
A shift count retains its own width. The unsized call slots in
[PR 4999](https://github.com/clicklang/click/pull/4999) also preserve high
bits outside the declared format in their storage keys and written outputs.

[PR 5005](https://github.com/clicklang/click/pull/5005) merged at
`bb69f26f74`. A cached read can select its arithmetic root directly. Local
operator lookup indexes the written operator and its operands without
constructing placeholder literal children.

[PR 5009](https://github.com/clicklang/click/pull/5009) merged at
`cdf73c99a4`. An unsized literal slot retains its typed producer through
selection and explicit native output. Use
`KernelTerm::written_machine_literal(format, bits)` for an exact written
input, including high bits outside its format. Use
`KernelTerm::machine_word(format, bits)` for a computed arithmetic result.

[PR 5017](https://github.com/clicklang/click/pull/5017) merged at
`75848bf271`. Surface proposition arithmetic reads both written 32-bit
spellings without changing the divisor's high bits or the shift count's
format.

[PR 5025](https://github.com/clicklang/click/pull/5025) removed
`OldMachineTerm::Constant` and the old literal patterns on master at
`db935f1fa2`. Native word fields hold a reference to the typed producer. Use
`KernelTerm::written_machine_literal(format, bits)` for an input and
`MachineOperandView::written_literal_bits()` to inspect its exact spelling.
`written_word32_bits()` selects either 32-bit spelling and returns the whole
payload. `written_word32()` reads the low word. A produced call argument
keeps its result carrier. An unsized written argument keeps its literal tag.

**Machine variable deletion (Steps 11, 19 and 20).** After migrating the
other variable producers and readers on a branch based on `50d36aa101`,
deleting `OldMachineTerm::Variable` left nine production errors in
`cargo check --lib --features fast-gate`.

- **Folds (three sites).** `BodyChecker::bitvector` in `fold_read_summary.rs`
  checks whether a body operand names the item. Read its declaration with
  `word.written_variable()` and retain the body-scope check.
  `retained_folds::common_variables` reconstructs a word for a program
  variable before collecting it. Preserve its collection mode and registered
  load dependencies. `integer_fold_index::item_domain` constructs a word
  for the item in its bounds. Use `KernelTerm::variable` at the index's
  declared `Int32` or `UInt64` carrier and lend its machine operand view.
- **Matches (six sites).** `is_simple_int32_match` compares the arm body
  and its binding. `algebraic_match_rebuilds_scrutinee` inspects signed and
  unsigned 128-bit bindings. `rewrite_integer_match_typed_fields` checks a
  replacement's binder. Use `MachineOperandView::variable()` or
  `word.written_variable()` inside the existing carrier and binder checks.
  `export_value` in `kernel_term/matches.rs` writes a variable into an
  `AlgebraicValue::Program` field. This native output can use
  `OldMachineTerm::var(id)` with its exact carrier. Callers accepting a
  typed machine result can use `StoredMachineTerm::from_root(root)` and
  `into_value()` as described above.

[PR 5112](https://github.com/clicklang/click/pull/5112) deleted the last
old machine leaf after the fold and match callers migrated in PRs 5102
and 5104. Step 11 is verified on master at `5b045df912`.
A native word field that names a declaration uses
`OldMachineTerm::var(id)`. The word holds a typed variable root. Its
equality, ordering and hash use the declaration ID. A field that knows its
carrier wraps the word with `machine::wrap_exact(format, word)`, including
for `Int128` and `UInt128`. Read the declaration with
`word.written_variable()`. A match binder keeps that identity even if a load
registered the same ID. Execution callers that select a read keep the
selected read root. Typed callers can pass their original root through
`StoredMachineTerm::from_root`.

Step 12 arithmetic keeps the result carrier, written operand formats and
shift count separate. A checking operation over two literal roots uses
`KernelTerm::checked_word32_literal_binary` or
`KernelTerm::checked_wide_literal_binary` for its width. On a refused
operation these retain the operand spelling required for replay. Exact
memory-index normalization and framed transport use the typed operands of
`MachineBinary` and `MachineUnary`. Narrow complements retain their
operand through both program execution and specification lowering.

[PR 5128](https://github.com/clicklang/click/pull/5128) reached master at
`0ac2938534`. [PR 5132](https://github.com/clicklang/click/pull/5132)
reached master at `5e12a5461c` with typed operands in checked program
execution. Signed division,
remainder and negation preserve their exceptional paths. C shifts check
the promoted count at its own width before constructing the result.

[PR 5138](https://github.com/clicklang/click/pull/5138) reached master at
`7d7cf0b2f8`. The assumption simplifier and signed affine proofs inspect arithmetic
through `MachineOperandView::binary()` and `::unary()`. A written shift
nested in a comparison uses `right.binary_right_format(op, format)` even
when the count expression itself is an operation. Combining two signed
program increments requires their sum to fit in `int32`.

The Step 12 deletion probe on the checked execution branch removed the two
recursive operator variants and compiled all targets with `fast-gate`.
Rust reported missing variants at 503 distinct source lines in 142 files,
including macro definitions. At the time, `KernelTermExport::machine` recursively
exported both children of `MachineBinary` and the child of `MachineUnary` to
satisfy its `Result<OldMachineTerm, _>` output contract. Callers inspecting an
operator can use `MachineOperandView::binary()` or `::unary()`. For a shift,
read the count with `right.binary_right_format(op, format)`. The program
state and specification keep different definedness contracts for a signed
shift. Program paths retain the original invalid-count branches and signed
overflow requirement.

The unary deletion removes `OldMachineTerm::Unary`. At written word
boundaries, `StoredMachineUnary` retains the operator and its typed child.
Use `MachineOperandView::unary()` to inspect that child. Request
`written_child()` when a field needs the child's native spelling.
Complement export keeps a shared prefix intact and rejects a nonword
operand. A numeric import can resolve a registered load name while an
exact-field import reproduces its declaration.

The binary deletion replaces the recursive operands of
`OldMachineTerm::Binary` with two `StoredBinaryOperand` handles. Use
`MachineOperandView::binary()` to borrow the operator and both children.
Each handle supplies its own `written()` output on demand. The result
carrier, operator format and shift-count format can differ. Checking uses
the count's format before applying the signed or unsigned shift rule.
Written comparison import visits a shared child once per observation format.
The XOR normalizer counts parity over shared subexpressions and keeps the
first written occurrence of each surviving operand.

The step 4a deletion probe at `cb12c0a370` removed only the enum arm and ran
`cargo check --all-targets --features fast-gate`. The compiler reported the
missing arm at 70 distinct lines across 38 files, including tests. Two
interfaces require it even for a call already built as a typed Boolean root:

- `StoredConditionTerm::old_form` promises an old condition for every stored
  root. `KernelTermExport::condition` also returns an old tree, including
  calls nested inside `BoolIf`, `BoolEqual`, machine conditionals and casts.
- At the spec call boundary, `SpecCallArgument::into_payload` (the descriptor
  conversion) exports a shared Boolean through `old_boolean_argument`.
  A value argument stores it as `ProgramValue::Bool(OldMachineTerm)`, and a
  Boolean cast in that machine tree requires a boxed old condition.

Bring the Boolean argument-storage part of step 9 forward under **9a**.
Its first acceptance case is a Boolean call used as an argument to another
pure call alongside an opaque array-reference argument. That combination
forced the descriptor path at the deletion probe. Preserve the inner root and the array
reference's state and element type through
spec evaluation, argument storage and substitution, with successful raising
and certificate replay. Then migrate the callers of the total old-condition
accessor and rerun the step 4a deletion check. Step 4a stays open until the
enum arm disappears and all targets compile.

Step 9a, call construction: the spec evaluator now moves each shared operand
into a Boolean result call and imports each native argument separately. The
mixed-call test checks the inner root ID and its empty legacy output cache,
and reads the state, value and element type from the opaque array descriptor.
Bitvector substitution now
visits nested Boolean calls and connectives in one memoized walk. Its
regression changes the opaque array argument and checks that the inner
call keeps its original root. The source fixture instantiates a quantified
nested call with a valid array. Pointer-variable substitution also visits the call arguments directly,
reserving binder variables before it rewrites them. Tests check the captured
point and element type after a pointer changes, numeric comparison folding at
a Boolean argument, and a quantified pointer instance. The round-trip census
also covers raising the instantiated array argument at its captured point.
Pointer substitution merged in [PR 4706](https://github.com/clicklang/click/pull/4706).

Step 4a, Boolean call identity: fact hashing, condition storage keys and
Boolean syntax equality now read the application identity directly. Nested
Boolean calls share that identity across repeated argument slots. A written
Boolean word keeps its original width, and explicit export still reads the
producer's own argument descriptors. This merged in [PR 4708](https://github.com/clicklang/click/pull/4708).

Step 4a, proof search: connected atomic premise selection carries the admitted
condition through deduplication, exact-goal exclusion, disjunction trial
caching and restriction to the selected facts. A regression checks the owning
handle in the restricted context for both a native and a shared Boolean call.
This merged in [PR 4711](https://github.com/clicklang/click/pull/4711).
Explicit output, decision procedures and other readers of the total
old-condition accessor still require the old variant.

Step 9a, Boolean cast ownership: `OldMachineTerm::BoolCast` holds a
`StoredConditionTerm`. A C Boolean argument or return value built from a shared call
can own its original logical root. Import, integer recast and bitvector
substitution can follow that root. An explicit native producer keeps its
written condition and cast width. Legacy readers that require an old
condition still request it through the stored handle. This merged in
[PR 4712](https://github.com/clicklang/click/pull/4712).

Proposition fields, machine guards and Boolean arguments now own a typed
Boolean root. Pointer predicates entering through native code are imported
with their written operands. Float and algebraic predicates enter through
their stored constructors. A returned Boolean value keeps the root alive.
Dropping its last owner releases it, including after a consumer has requested
the written output.

Step 4a, Boolean call output: the logical call's machine-leaf slot stores only
the application identity. Its second, boxed old-condition output and the
`old_boolean_call` accessor are gone. An explicit Boolean argument read
constructs its written output once in the existing argument slot. This merged in
[PR 4713](https://github.com/clicklang/click/pull/4713).

Step 4a, consulted premises: the written fact key no longer implements
`Borrow<OldConditionTerm>`. The variable index checks membership by stored
key. When certificate planning records an exact condition fact, it takes the
admitted handle from the condition map. A regression queries one Boolean call
through an equal call with a different written pointer and checks the recorded
producer and both output caches. This merged in
[PR 4714](https://github.com/clicklang/click/pull/4714).

Step 4a, stored written calls: when a typed call's complete argument list
retains the original application slots, storing it leaves its old output
empty. An explicit read borrows that producer through the slots and reuses
its exact application payload. A zero-argument call has no slot from which
to recover a written producer and keeps its supplied output. The old
`bool_unfold_equation` constructor is deleted. The rule and scaling tests
build the unfolding equation with a typed call and Boolean equality. These
changes merged in [PR 4715](https://github.com/clicklang/click/pull/4715).

Step 4a, fact admission: same-polarity restatements can reuse the admitted
fact without exporting a cold Boolean call. A closed Integer conditional
can still file its selected comparison. An opposite truth still takes the
contradiction path. Owned, shared and negated proposition inputs use the
stored lookup. The execution-variable ceiling queue now shares the admitted
proposition with execution publication, including when a program point makes
the variable check deferred. Its separate old condition payload is gone.
Equality-graph admission and rebuilding also drop the write-only
`congruence_conditions` map while still adding the same facts to closure. This merged in
[PR 4716](https://github.com/clicklang/click/pull/4716).

Step 4a, Boolean equation partners: the equality index compares its selected
operands in written order. An equality with typed children can file and find
its partners without producing a written equality. An already-written
equality keeps its own operands, including when its index is rebuilt. The
legacy decision path can still request the selected nonconstant partner.
The native rewrite boundary also shares its call-argument mapper with
substitution, removing the parallel old application constructor there. This merged in
[PR 4718](https://github.com/clicklang/click/pull/4718).

Step 4a, equality graph: when registering an integer cast of a retained Boolean
call, use the call head and argument classes directly. A cast with a written
operand still uses that producer's condition. Calls on distinct arguments
become congruent when their argument classes merge. Removing the enum arm
now gives missing-variant diagnostics at 64 source lines in 36 files, down
from 67 in the equation-partner change. The graph's remaining direct match
handles calls supplied as written conditions. This merged in
[PR 4719](https://github.com/clicklang/click/pull/4719).

Step 4a, first-time fact admission: filing borrows the stored producer's
written condition and passes the handle from a read-over-write reduction to
the derived fact. Pointer-class and comparison-view indexing can reject an
unrelated Boolean root directly. The float-load index walks retained Boolean
connectives, ignores opaque calls, and looks up candidate truth by stored
handle. Exact clause watches use stored literal truth and request written
comparisons only for numeric predicates. First-time admission still requests
the written form before running
the condition-specific derivation and equality-graph rules. This merged in
[PR 4721](https://github.com/clicklang/click/pull/4721).

Step 4a, first admission of a retained call: use the same primary fact store,
execution projection, stated-premise and propagation indexes as written facts.
Register graph truth for the application head and argument classes. The
contradiction index holds written-order stored keys and rebuilds from stored
premises. Read-over-write can file a second call when a read argument is
resolved. The existing graph and decision interfaces still accept written
Booleans from other producers. Removing the arm on the head of
[PR 4722](https://github.com/clicklang/click/pull/4722) at `8e9b7518b4`
still produced missing-variant diagnostics at 64 lines in 36 files.

Step 4a, nested call arguments: exporting an owned Boolean argument retains
the root of a conditional or equality until a consumer requests its written
form. Exporting a call with one producer's exact argument list reuses that
producer's application. The total condition exporter still constructs an old
call when a caller explicitly requests the old tree. See
[PR 4724](https://github.com/clicklang/click/pull/4724).

Step 4a, memory guards: scalar read selection retains a cast of a Boolean
call or connective. Structural cache admission excludes such retained casts
because equal keys can have distinct producer descriptors. Load inspection
walks a shared guard's connective leaves and keeps the existing conservative
answer for opaque calls. Equality rewriting can reuse a logical guard during
canonicalization. This merged in [PR 4725](https://github.com/clicklang/click/pull/4725).

Step 4a, exact substitution through a machine conditional: a retained call
guard can match the cited whole byte cast before its arguments are examined.
Otherwise rewrite the selected producer's written arguments in the exact
substitution scope, keeping the guard on refusal or when the call is unchanged.
Compound guards and other predicate families still use written substitution.
This merged in [PR 4726](https://github.com/clicklang/click/pull/4726).

Step 4a, resource diagnostics: resource reads for a proposition, a condition
term or a guard within a machine or Integer conditional use the same Boolean
operand visitor. It traverses connective leaves in order, treats calls as
opaque, and keeps any existing written producer for a stored condition.
The separate recursive old-condition resource reader is gone
([PR 4727](https://github.com/clicklang/click/pull/4727)).

Step 4a, memory dependencies: memory-history candidates, float transport keys
and current-state load checking traverse written Boolean connectives with the
same dependency visitor used for shared terms. Candidates and transport keys
ignore opaque calls. Current-state checking refuses them, including inside
Boolean casts. Candidate discovery keeps the first occurrence order of memory
states. Stored conditions prefer their own supplied spelling. The all-target
enum-deletion probe dropped from 62 missing-arm locations to 58 across 34
files in [PR 4729](https://github.com/clicklang/click/pull/4729).

Step 4a also covers the call inside a machine guard or a Boolean argument.
A surface reader of a stored logical call or connective can raise the original
root from a Boolean word, including a wide carrier. Machine canonicalization
must preserve the producing call's argument descriptors. Step 7 has the same
requirement for an address guard's declaration name and type when a previous
query had the same logical key.

### Step 4a cutover

On master after PR 4729, deleting the enum arm produces 58 distinct missing-arm
locations. The production-library build reports 37. The test build adds 21.
The counts below describe direct matches and constructors. A caller of a
total output accessor can force export without mentioning the variant.

| Batch | Known sites | Exit check |
| --- | ---: | --- |
| 4a.1, primitive and storage boundary | 14 in the primitive modules | Trace both ways a typed call becomes an old call, through `KernelTermExport::condition` and `old_boolean_argument`. With both disabled in a disposable checkout, exercise the mixed array-call handoff, the two-polarity surface round trip, and `a_bool_pure_function_states_a_claim.md`. Use the first production caller on each failing path to identify the owner that needs a typed input. |
| 4a.2, kernel consumers | 16 outside the primitive modules | Move the affected identity, indexing, variable collection and proof readers as groups sharing the same input. Run each group's identity, substitution or proof tests. Reuse the original premise and producer when equal keys meet. |
| 4a.3, surface consumers | 7 | Port Boolean lowering, normalization, raising and diagnostic call readers together where they share a descriptor. Check the source fixture, emitted call arguments and refusal diagnostics. |
| 4a.4, deletion | 21 test-only sites plus the remaining bridge implementations | Convert fixtures alongside the owner they exercise. Remove the old constructors, both call-output arms and the enum variant. Compile all targets and run the integration gate. |

After [PR 4730](https://github.com/clicklang/click/pull/4730) merged, the deletion
experiment reported 57 direct locations in 33 files. Across three fixtures
in fresh processes, [PR 4732](https://github.com/clicklang/click/pull/4732)
reduced distinct recorded export stacks from 21 to 9. With both exporters
disabled, only the mixed array-call handoff passed at that point.

[PR 4733](https://github.com/clicklang/click/pull/4733) reduced that count to 5. The mixed
array-call handoff and the two-polarity surface round trip both pass with
both exporters disabled. All five remaining recorded stacks come from the
Markdown proof. Its first strict failure occurs when fact assumption requests
the written Boolean equation after unfolding a function.

Running the eight theorems in that Markdown fixture individually exposed a
shared dependency in fact admission. With both exporters disabled, six
theorems initially stopped at the same variable index. Reading its inputs
from the stored equation lets six of the eight theorems finish. The two
remaining first failures are exact Boolean substitution in `two_is_even`
and Integer promotion lookup in `unchosen`. The complete Markdown fixture
is the acceptance check.

Deleting the variant on [PR 4735](https://github.com/clicklang/click/pull/4735)
produced 55 direct compile errors in 31 files, covering 34 production sites
and 21 additional test sites. The intact proof still failed with both
exporters disabled, even though six isolated theorems passed.

[PR 4736](https://github.com/clicklang/click/pull/4736) moved exact Boolean
substitution and the known-fact readers to stored operands. Seven of the
eight isolated theorems then passed with the exporters disabled. Surface
fact presentation still requested the written condition of `even(2)` while
checking for pointer and store facts.

With the surface checks reading their own operand kinds, all three fixtures
pass with both old exporters disabled. All eight theorems also pass in
separate processes. The intact Markdown proof records zero calls to either
exporter and zero requests for stored Boolean call fields through
`StoredConditionTerm::old_form`, including cache hits. The regression that
deliberately requests written calls still triggers that probe. The
remaining step 4a exit check is deletion of the variant and its consumers.

[PR 4738](https://github.com/clicklang/click/pull/4738) passed the three
cutover fixtures and reduced the deletion build to 33 production sites and
21 additional test sites. A wider diagnostic run selected all 22 tracked
Markdown fixtures declaring a Boolean function. Eight finished with both
exporters disabled. Four C++ fixtures first stopped in the execution facts'
upper-bound lookup, and four heap fixtures first stopped when opening a
contract. One nightly C++ fixture also failed its separation obligation
with exports enabled on the earlier baseline.

Checking the bound and contract readers against their stored operands lets
`shared_heap_one_heap_parent_missing_child_ref.md` finish too. Five of the
remaining fixtures reach the check for a load-variable definition. All three
original cutover fixtures still pass with zero call exports.

The load-definition checks now select written operands only for an asserted
machine equality. Surface arithmetic reads the format, relation and polarity
from the stored comparison. With those changes, ten of the 22 fixtures
pass, including `shared_heap_two_parent_caller.md`. Six of the remaining
fixtures first request a Boolean call while rebuilding memory-load fact
indexes.

The diagnostic printers now traverse stored calls, conditionals and equalities.
The deletion build reports 29 production sites and 21 additional test sites
in 28 files. Rendering a negated call in a Boolean disequality exercises both
printers and leaves the legacy output caches empty. The memory-load index
change moved six fixture failures to the condition-match index rebuild.

[PR 4740](https://github.com/clicklang/click/pull/4740) merged with 29
direct production references and 21 test-only references. The following
batch moves exact Boolean replacements, arithmetic selection and selected
fact matching onto stored operands. Thirteen of the 22 broader fixtures now
pass with both exporters disabled, including the false claim, the C++ stack
pop and the shared-heap branch release. The C++ generic-class separation
fixture still fails at its established baseline obligation.
The deletion build now reports 21 production sites and 21 additional test
sites in 22 files. The remaining direct code dependencies are in the kernel.

Variable collection now reads stored call arguments for capture, binder,
scope and index queries. The memory-load and quantified-scope checks treat
opaque calls conservatively without requesting a written call. Deleting the
variant leaves 15 production sites and 21 additional test sites across 19
files. Fourteen of the 22 Boolean-function fixtures passed on the proof-reader
batch with both exporters disabled, including the pointer-binder fixture.

The proof readers and guard identity code now consume stored Boolean terms.
The last production caller of the old Boolean call constructor moved to a
typed call. The deletion probe reports eight direct production references,
down from fifteen, and 16 test-only references, down from 21. With both
exporters disabled, 18 of the 22 fixtures declaring Boolean functions pass.
Three stop at the pointer alignment reader, and the generic-class separation
fixture also fails with the exporters enabled.

The alignment batch clears the first failure in all three proofs. The next
strict run stops in signed-order premise selection in the same three proofs.
Tracing each proof through completion with exports enabled also identifies
numeric comparison readers later in the same search, including bounds,
disequality and pinned-equality queries. These readers can share a single
change to recognize the comparison before requesting its written operands.
With the alignment and numeric readers migrated together, all three focused
acceptance cases pass without either exporter. The same three corpus proofs
now reach a later optional condition lookup in the surface closure search.
On the deletion branch, where optional lookups can return no native form,
all three proofs reach the conditional-guard rewriter. The standard-library
theorem check reaches the same proposition rewriter during binder renaming. The first full kernel and surface run with
the variant removed passes 7,643 of 7,658 tests.

On the deletion branch, moving guard collection and decision onto the stored
operand clears the variadic-contract and untyped-pointer fixtures. The
contract-refusal fixture also passes once the signed arithmetic classifier
checks for a comparison before requesting one. These changes take the
Boolean-function corpus from 18 to 21 passes out of 22. The generic-class
separation fixture has the same failure on the control build.

Include conditionals returning a machine value, an Integer, or an algebraic
value in the round-trip check. Each used to export its guard to construct the
compatibility value. The cutover tests borrow or export the conditional and
check that its guard is still the original call, then verify the rebuilt
operands. Each route reaches a distinct output constructor.

Step 4a merged at `7ca59a122e`. The old condition enum now has 18
variants and the old machine enum has 20. The generic-list conditional and
modeled binary tree both exercised the same listed-premise check during
integration. The standard-library list also exercised numeric normalization
on a logical goal. Both integration shards passed after the proof rules
started asking for the operands they use.

For step 4b, removing the four forms together produced 375 production
compiler errors in the initial probe. The scalar-to-Boolean and logical
operator paths now keep an input call through an integer cast, a cell read,
a path split and both truth values of a comparison. The specification
conditional shares one compound-guard traversal between result formats.
Boolean equality now uses the shared term throughout. Its fact key compares
the original operands, and substitution preserves written comparisons inside
the equality. [PR 4751](https://github.com/clicklang/click/pull/4751) removed
the old equality variant. After that merge the old condition enum had 17
variants.

Boolean conditionals now use the shared guard and branch operands throughout
construction, substitution, decision and rendering. Nested decisions reuse
the equality graph nodes registered for their inner branches. Local Boolean
word lookup retains the written comparison of its guard. The conditional
deletion landed with 16 condition variants remaining. [PR 4752](https://github.com/clicklang/click/pull/4752)

Boolean binders now use a variable of kernel sort `Bool`. Registering a
binder before or after an equality carries its truth to the other operand.
Width checks, proof rewrites, and memory queries read the binder directly.
Removing the old variable leaves 15 condition variants. The constant is the
last form in step 4b.

Step 4b's constant migration starts at the producers. Propositions, stored
guards and explicit Boolean casts can now receive a kernel Boolean literal
directly. A literal cast that folds still produces the integer zero or one at
the requested width. A written cast retains its cast node. Surface signed
32-bit comparisons fold literal operands while preserving the written words
in symbolic comparisons. The old constant still exists for the remaining
predicate constructors and proof readers.

Storage keys, dependency collection, surface synthesis and diagnostic rendering
now read Boolean literals directly. The storage key uses the existing constant
identity so a literal and its old spelling still compare and hash alike.

The final 4b change deletes `OldConditionTerm::Constant`. A stored literal
retains the written Boolean value. A premise separately records the polarity
the proof assumes, including a premise that asserts a false literal. Checking
whether a cited premise is available uses that recorded polarity. Computing
the value of a closed comparison uses the literal itself. Symbolic Integer
comparisons keep their typed root and written operands for affine proof rules.

For subsequent variants, use the same repeatable batch.

1. Delete the variant on the cutover branch and compile all targets. Record
   the production and test-only errors separately.
2. Disable its compatibility exporters on the comparison branch to locate
   the first failing caller. Rerun those fixtures to completion with both
   exporters enabled and trace every request, including cache hits. Group
   the callers by the operation or owning field they need.
3. Move one shared operation and its callers together. Check the affected
   fixtures, including any case with distinct producers that have equal keys.
4. Repeat the deletion build and fixture run on the batch. Close the numbered
   step once the actual deletion compiles and the integration gate passes.

Keep the deletion experiment on one cutover branch. Batch equivalent edits,
run focused checks during each batch, and run broad checks on the combined
diff before merging. Build the test executable once per batch and reuse it for
the failure list. Group panics by the first caller above the compatibility
export. For a changed proof result or work budget, run the same named test on
the pre-cutover executable. After a repair, rerun the previous failures for
fast feedback and the whole gate to catch failures outside that list.

Report the last passing end-to-end case, the outstanding
export boundary and the remaining direct-use counts. Site counts alone do
not measure work remaining.

Step 5 uses one deletion build for all six mathematical Integer predicates.
The initial library build flagged 568 distinct source lines in 75 files.
Moving comparison construction, computation and rendering to the typed
operator reduced that to 436 lines in 71 files. The arithmetic proof
computation module went from 81 flagged lines to zero. The exact-work
regressions for product, division and quotient bounds run the same proof
with cold and warm caches. This batch merged at `ea195fa5a0`. [PR 4757](https://github.com/clicklang/click/pull/4757)

After migrating the machine/Integer bridge, selected comparison lookups
and the first group of arithmetic proof callers, the same deletion build
flagged 357 lines in 62 files. The bridge merged at `1a88be9d49`. [PR 4758](https://github.com/clicklang/click/pull/4758)

Migrating comparison rewriting and substitution reduced the count to 268
lines in 59 files. With propagation, checked arithmetic rules, interval
endpoints and surface proof search migrated, the same deletion build
flagged 177 lines in 40 files. These counts include macro call sites and
count each line once. Step 5 stays open until the six cases are removed
and the integration gate passes. The proof-replay batch merged at `568dea7192`. [PR 4761](https://github.com/clicklang/click/pull/4761)

After migrating equality-graph admission and lookup, deleting the six
variants under the fast-gate feature flagged 150 library lines in 36
files. Compiling the test target flagged 218 additional lines in 51
files. Both counts use the physical source line at the macro call site.

On the same 484 fact and rewrite tests, moving equality and assumption
indexes to typed operands reduced the number of distinct callers requesting
an old Integer comparison from a shared field from 87 to 51. Contradiction
indexing, known-fact lookup, and retained order bounds made no such requests
in that run. Assumption admission still requested the old form in 34 tests.
The index changes merged at `dcf7134c90`. [PR 4763](https://github.com/clicklang/click/pull/4763)

With proof keys, repeat admission, variable indexing, narrowing diagnostics,
and equality-premise selection migrated, the same deletion check flagged
127 distinct production lines in 34 files. These changes merged in [PR 4767](https://github.com/clicklang/click/pull/4767).

Moving equality and order premise spellings, exact sum lookup, and comparison
import to shared operands brought the count to 91 production lines in 32
files. The deletion check reported no remaining production sites in
`fact_reasoning.rs` or `smart_closures.rs`.

After migrating the assumption and overflow-bound readers, reflexive
comparisons, pointer regrouping guards, and modular equality rewriting,
removing the six variants flagged 66 production lines in 29 files and 183
additional test-only lines in 48 files. The preceding batch had 91 and 207,
respectively. The modular projection checks all eight supported formats,
preserves the 64-node limit, and leaves the input comparison unexported.
[PR 4772](https://github.com/clicklang/click/pull/4772)

With scalar evidence indexing, proof-search keys, transport matching and
conversion bounds migrated, the deletion check flagged 46 production lines
in 21 files and 169 additional test-only lines in 48 files. The operation
bound tests now build shared comparisons for quantified antecedents, signed
definedness and nonwrapping bounds. [PR 4774](https://github.com/clicklang/click/pull/4774)

Memory framing, canonicalization and mixed-offset lookup now read the stored
Integer comparison operands. The deletion check flagged 41 production lines
in 19 files and 168 additional test-only lines in 47 files.
[PR 4777](https://github.com/clicklang/click/pull/4777)

Storage keys now take the typed operator and the two written operands. The
ordering regression compares all twelve operator and operand-order cases
against one another and checks each hash against the written key. Capture,
binder and scope collection visit both retained operands in written order. [PR 4779](https://github.com/clicklang/click/pull/4779)

After migrating observation admission, equality rewrite selection and the
observation fixtures, deleting the six variants flagged 30 production lines
in 14 files and 118 additional test-only lines in 44 files.

On the fixed 484-test workload, the proof-search revision in PR 4774 had
43 distinct callers asking a shared field for an old Integer comparison,
down from 51 at PR 4763. Turning off that export at the proof-search revision
made 65 tests fail. Of those, 31 first failed when admitting a stored
assumption. All 484 passed with the exporter enabled.

On the development branch with all six variants deleted, the library and
fast-gate test binary compiled. The fixed workload passed 437 of 484 tests.
Of the 47 failures, 38 first requested an old comparison during bound-variable
collection. Reading both stored Integer operands there raised the result to
466 of 484, with all 437 earlier passes preserved. Of the 31 tests that
originally failed during assumption admission, 21 now pass. Seven of the
18 remaining failures first request an old term during atomic proof checking.
These results track the deletion branch while step 5 remains open upstream.

With all six variants deleted, the fixed 484-test workload passed.
The first full kernel run passed 6,093 of 6,223 tests. The last three
failures covered repeated traversal of shared modular arithmetic operands,
quantified-fact indexing before lookup, and signed subtraction guards.
After fixing those readers, the kernel suite passed all 6,225 tests,
including two added upstream, with all original passes preserved.

At that checkpoint, 5,152 of 5,154 Markdown cases passed. Both failures
needed the same surface path selector to retain the stored condition.
Focused reruns then passed both the unsigned array case and the negative
wrapping case. The red-black-tree example's interval query similarly
needed to read a stored conditional guard. The owned-vector proof now
cites the capacity bound it established before calling `vector_copy`.

For each subsequent variant family, delete its old arms on a development
branch first. Use compiler errors to enumerate explicit constructors and
matchers. Run the tests with that deletion in place to find callers that
silently miss a stored term. Group these failures by the first shared reader
that loses the operands. Fix the reader, rerun its failing examples, then
compare the full test results by name to catch a newly failing case even
when the total improves. For a scaling failure, measure the traversal before
changing it. Record the commit, recovered cases, new failures and remaining
failures for each batch.

### Step 6 machine comparisons and overflow

Machine comparisons and overflow tests now use stored Boolean predicates in
the kernel and Surface. The last deletion removes the native comparison
variant, its import and export arms, and the traversal macro that matched
its operands. Proof readers take the two operands in written order and retain
the cited condition, its truth value and the program point of each read.

| Checkpoint | Change | Exit condition |
| --- | --- | --- |
| 6a | Overflow checking and lookup | Branch obligations, exact lookup, resource quantities and reassociated addition read stored operands. Exact lookups preserve operand order, and cited checks retain their original premise. |
| 6b | Comparisons in the equality and difference graphs | Admit and query stored comparisons, including narrow promotion, with the existing width, signedness and polarity rules. |
| 6c | Kernel proof rules, rewriting and memory transport | Migrate the selected order and arithmetic rules, then exact rewriting, association guards, substitution and memory transport. Preserve the cited fact, raw predicate shape and selected load origin. |
| 6d | Traversals and Surface readers | Type and variable walks, havoc identity, proof search, normalization, raising and diagnostics consume stored predicates. Check shift counts of different widths and replay the emitted proofs. |
| 6e | Delete the two variants | Remove native import, export, identity and predicate-builder arms when their callers are gone. Migrate the test oracles and compile all targets with both variants deleted. |


Step 6 has removed the old overflow constructors. The premise index and
comparison readers use stored operands, and checking signed overflow now
folds literal operands through the shared operator. Signed definedness proofs,
source-range capability checks and diagnostics also read stored predicates.
At that checkpoint both native variants still had callers in checking and replay.
[PR 4799](https://github.com/clicklang/click/pull/4799) · [PR 4803](https://github.com/clicklang/click/pull/4803) · [PR 4805](https://github.com/clicklang/click/pull/4805)

The equality and difference graphs read the written machine comparison in
operand order. Numeric address equality and separation still cite the original
premise when object-class annotations differ. Memory receipts, proof publication
and stated observations now read stored comparisons.
[PR 4964](https://github.com/clicklang/click/pull/4964)

Step 6 also moved the byte, short, and 128-bit comparison constructors onto
the shared term store. Signed 32-bit order now has one constructor for all
four directions on `StoredConditionTerm`. It evaluates closed word
expressions and keeps symbolic premises in their original representation.
[PR 4806](https://github.com/clicklang/click/pull/4806) · [PR 4810](https://github.com/clicklang/click/pull/4810)

All ten 32-bit machine comparison constructors now enter through
`StoredConditionTerm`. Four signed orders, four unsigned orders and the two
written equality formats share the same word normalization and closed-expression
evaluation. Symbolic comparisons still used the old predicate at this milestone.
[PR 4813](https://github.com/clicklang/click/pull/4813)

Symbolic signed 32-bit orders now use `KernelTermNode::BoolCompare`.
Checking, fact lookup, path evidence and replay retain the original written
premise and its signed relation. Closed arithmetic still evaluates at its
written width. Both native variants still existed at that checkpoint.
[PR 4815](https://github.com/clicklang/click/pull/4815)

All ten machine integer formats now use `StoredConditionTerm::machine_compare`.
The four unsigned 64-bit orders and both 64-bit equality spellings enter there
or through their width-specific stored constructors. Unsigned 64-bit checks
share the mask and endpoint rules. The general constructor on
`OldConditionTerm` and all its callers have been retired.
[PR 4816](https://github.com/clicklang/click/pull/4816)

All four symbolic unsigned 32-bit orders now use `KernelTermNode::BoolCompare`.
The endpoint rules read the stored order after simplifying bitwise operations.
Local verification passed all 8,706 unit and API tests, 5,155 Markdown cases,
and 59 example projects. Both written 32-bit equality formats and the 64-bit
symbolic comparisons still used native predicates at this milestone.
[PR 4820](https://github.com/clicklang/click/pull/4820)

Quantified instantiation and fact transport now match machine predicates by
operator and operands. Both readers preserve the signedness of orders,
reversal of mirrored orders in transport, and the two operand pairings of
word equality. Their explicit matches on the old comparison and overflow
variants have been removed.
[PR 4821](https://github.com/clicklang/click/pull/4821)

Both spellings of symbolic 32-bit equality now use a shared comparison root.
Fold substitution keeps indexed read guards in machine form. A compared read
preserves its producing declaration and its load handle across memory arenas.
Unit, Rust import, Markdown and example checks passed on the merged change.
[PR 4823](https://github.com/clicklang/click/pull/4823)

Symbolic 64-bit equalities and orders now use shared comparison roots. Machine
and logical alignment checks build the same masked-address predicate. Unit,
Markdown, Rust import and example checks passed on the merged change.
[PR 4828](https://github.com/clicklang/click/pull/4828)

Logical machine comparisons and bounded machine conditional guards now store
their retained comparisons directly as shared Boolean roots. The guard tests
cover arithmetic depths through 1,024 and require zero machine exports.
[PR 4830](https://github.com/clicklang/click/pull/4830)

Surface raising and fact-stability checks recognize signed 32-bit fold
equalities from borrowed operands. Both accept a fold on either side of
the equality, including one inside an immediate addition.
[PR 4831](https://github.com/clicklang/click/pull/4831)

The difference graph accepts and decides signed overflow predicates through
borrowed machine operands. Stored no-overflow facts keep their operation and
word width, and only addition and multiplication can reverse the operands.
The graph's unit, Markdown, Rust import and example checks passed.
[PR 4833](https://github.com/clicklang/click/pull/4833)

Overflow proof search reads the stored operands when consulting the difference
graph, checking division endpoints and shift counts, and selecting decrement
order premises. The unsimplified boxed ring-overflow constructor is now used
only by the test oracle.
[PR 4834](https://github.com/clicklang/click/pull/4834)

Machine comparison readers now recover Integer interpretations and signed
literal bounds from stored operands. Bound selection cites the original
equality. Written fact keys and proof matching share the width and cast rules
while preserving their distinct treatment of closed arithmetic.
[PR 4837](https://github.com/clicklang/click/pull/4837)

Arithmetic evaluation now publishes branch obligations from stored overflow
operands. Proof replay can cite the ordinary result bounds without exporting
the overflow goal, and memory-aware bound lookup preserves the selected frame.
[PR 4840](https://github.com/clicklang/click/pull/4840)

The equality graph reads its byte-product evidence from stored overflow
operands. It checks the original outer factors before naming the product as
an element offset. A no-overflow fact about multiplication by one leaves a
possibly wrapping inner product unproved.
[PR 4842](https://github.com/clicklang/click/pull/4842)

The congruence graph now admits comparisons and signed-add overflow through
stored operands. The difference graph and the unsigned-bound reader share
their order direction and polarity rules. Narrow promotions keep the
underlying stored operand and distinguish signed and unsigned literals.
[PR 4843](https://github.com/clicklang/click/pull/4843)

Exact overflow lookup, signed-add guards, proof replay, contradiction
indexing and width validation now read the stored overflow predicate.
Read canonicalization keeps the outer overflow operation and polarity.
[PR 4848](https://github.com/clicklang/click/pull/4848)

Diagnostics, recorded-value memory proofs and havoc identities now read
stored predicate operands. Rendering retains the written integer format,
and havoc retains the original overflow operation and operand order.
[PR 4850](https://github.com/clicklang/click/pull/4850)

Raw overflow rebuilding now retains the written predicate in the shared
term store. Read canonicalization and the difference-graph retry keep its
outer operation and operand order. The native exporter remains a
compatibility boundary.
[PR 4852](https://github.com/clicklang/click/pull/4852)

Fact admission and context-index rebuilds now keep overflow predicates
stored. Width and contradiction checks preserve exact operand order, and
the checked signed-add index retains its commutative candidate key.
[PR 4853](https://github.com/clicklang/click/pull/4853)

Raw machine comparison rebuilds now retain the written format, relation
and scalar read descriptors in the shared term store. Checked rewriting
applies its existing reductions without populating the native output cache.
[PR 4856](https://github.com/clicklang/click/pull/4856)

Overflow lookup and guard readers now consume stored predicates. General
signed-add matching can commute the operands and cite the original premise.
Exact memory resolution preserves the written order and truth value.
[PR 4857](https://github.com/clicklang/click/pull/4857)

Cited rewriting now retains the stored overflow predicate and written
operand order. It derives guard truth from the supplied premises and
substitutes the exact selected read.
[PR 4858](https://github.com/clicklang/click/pull/4858)

Machine conditionals and checked variable walks retain stored overflow
predicates. Boolean store lookup reads typed comparison operands and
resolves a stored Boolean at the exact selected point.
[PR 4859](https://github.com/clicklang/click/pull/4859)

Proof dependency and current-memory read collectors now visit stored machine
predicate operands. Memory resolution compares those operands in written
order, preserving comparison format and truth.
[PR 4860](https://github.com/clicklang/click/pull/4860)

Definedness and conditional interval readers use stored overflow predicates.
Owned Boolean arguments retain their overflow roots, and checked variable
walks share their operand reader for overflow and comparison.
[PR 4861](https://github.com/clicklang/click/pull/4861)

Overflow decisions now read the exact written operands directly. The
decision memo shares one key across input representations and the final
read-over-write retry uses the selected memory state.
[PR 4863](https://github.com/clicklang/click/pull/4863)

Nested Boolean keys read written machine predicates by format, operator,
and operands. Overflow diagnostics use those operands and retain the
established notation.
[PR 4864](https://github.com/clicklang/click/pull/4864)

Exact machine comparison facts and condition matches now read written
operands, preserving the selected premise and narrow comparison rules.
[PR 4865](https://github.com/clicklang/click/pull/4865)

Condition canonicalization returns stored predicates. The memory walkers
read written operands directly and retain their existing load policies.
[PR 4866](https://github.com/clicklang/click/pull/4866)

Cited normalization, guarded rewriting, and framed transport now read
stored overflow operands. Proposition classification skips overflow output.
[PR 4867](https://github.com/clicklang/click/pull/4867)

Path fact admission, loop pruning, selected fact replay, and transport
read stored overflow operands and preserve the written premise scope.
[PR 4868](https://github.com/clicklang/click/pull/4868)

Selected comparison replay, checked rewrite presentation, and receipt matching
read the original machine operands and preserve the authorized memory read.
[PR 4869](https://github.com/clicklang/click/pull/4869)

Execution guard checks, proof search, substitution, guard fingerprints and
Surface Boolean synthesis read the stored overflow predicate. All Markdown
cases and example projects passed a local check with both legacy overflow
output paths disabled.
[PR 4870](https://github.com/clicklang/click/pull/4870)

The native overflow variant, its importer and exporter, and its native guard
lookups are removed. Test fixtures check the stored predicate's written
operands and preserve the same behavior in graph decisions and replay.
[PR 4871](https://github.com/clicklang/click/pull/4871)

Unsigned range receipts, selected load typing, and narrowing obligations
now read or construct stored comparisons. The range lookup builds bound
candidates only as needed.
[PR 4872](https://github.com/clicklang/click/pull/4872)

Special arithmetic checks, signed range planning, and theorem comparison
orientation now read stored operands, preserving the written format, relation,
and premise.
[PR 4873](https://github.com/clicklang/click/pull/4873)

Generated read definitions and declared word byte-view equations keep exact
read descriptors in stored comparisons. Binding checks and transport read
those operands directly, preserving declaration metadata and selected points.
[PR 4874](https://github.com/clicklang/click/pull/4874)

Stored machine decisions read the written operands for graph queries and memo
lookup. Unresolved comparisons still reach the compatibility checker, and
cited decisions preserve their premise spelling.
[PR 4875](https://github.com/clicklang/click/pull/4875)

Quantified resource quantity bounds and same-format allocation size checks
use stored comparisons that keep the written operands and read points.
[PR 4876](https://github.com/clicklang/click/pull/4876)

Signed Surface word comparisons lower directly to stored predicates. Exact
read descriptors and supported arithmetic operands survive composition
into guards.
[PR 4878](https://github.com/clicklang/click/pull/4878)

Loop exits, required path conditions and Surface normalization now read
stored comparison operands. The loop check preserves recorded answers,
trusted graph equality and pinned constants. Surface normalization retains
the written machine width and signedness.
[PR 4879](https://github.com/clicklang/click/pull/4879)

Surface raising reads stored machine comparison operands directly. It keeps
the written format, relation, read descriptor and selected fold spelling
through the round trip.
[PR 4883](https://github.com/clicklang/click/pull/4883)

Indexed memory matching reads stored comparison operands on both sides.
Atomic load evidence replays them at the selected state and access width.
[PR 4886](https://github.com/clicklang/click/pull/4886)

Machine decision and read-over-write retries consume stored comparisons.
Exact pointer rewrites preserve selected reads, and narrow comparisons
file their widened spelling directly in the maintained indexes.
[PR 4893](https://github.com/clicklang/click/pull/4893)

Surface certificates, proof search, and memory transport read stored
comparison operands and preserve the written relation, truth, and read point.
[PR 4896](https://github.com/clicklang/click/pull/4896)

Step 13's Surface cast normalizer preserves the source format, destination,
and generic or legacy spelling. The Integer cast-identity rule reads the
written Integer directly. [PR 4934](https://github.com/clicklang/click/pull/4934)

Integer conversion lowering and its range obligations retain the same Integer
operand. Boolean conversion lowering, index raising, and diagnostic readers
preserve the written cast. [PR 4943](https://github.com/clicklang/click/pull/4943)

C modular and result conversions and Boolean range certification now carry
the producing cast. Exact lookup reads its Boolean or Integer operand.
[PR 4953](https://github.com/clicklang/click/pull/4953)

For Step 14, specification evaluation builds the machine conditional over
its stored guard and both written arms. Normalization selects a decided arm
and memoizes both arms of an undecided choice. Raising, diagnostics, index
certification and source-rewrite replay read those operands directly. [PR 4960](https://github.com/clicklang/click/pull/4960)

Capture analysis and fresh-variable selection read the stored Integer or
Boolean guard inside a conversion. Source-rewrite carrier collection and
Surface diagnostics reuse the written Integer. [PR 4975](https://github.com/clicklang/click/pull/4975)

Capture analysis visits a conditional's stored guard and both arms in comparisons
and scaled pointer indices. Source-rewrite replay compares and rewrites the
written conversion operands. [PR 4983](https://github.com/clicklang/click/pull/4983)

The equality graph reads a stored cast at its declared destination and keeps it
opaque at other observed widths. Fresh-variable selection visits matches inside
conditional arms. [PR 4990](https://github.com/clicklang/click/pull/4990)

Machine consumers can retain an exact result through
`StoredMachineTerm::from_root` and `into_value`.
[PR 4944](https://github.com/clicklang/click/pull/4944)

Steps 13 and 14 still depend on the native machine export boundary.
`ExecutionValue::into_native` requires a `PureFunctionArgument::Value` from
`KernelTermExport::argument`. Its machine arm calls `KernelTermExport::machine`
to return a native `ProgramValue`. That output contract requires the exporter to
rebuild `Cast`, `IntegerToMachine`, `BoolCast`, and `If` as
`OldMachineTerm` variants. The last arm recursively exports both branches.
The native word slots for literals and thread handles retain their producers.
The Boolean side of a typed cast or conditional already has a stored guard.

| Step | Change | Exit condition |
| --- | --- | --- |
| 1 | Move the primary condition map's explicit-premise iterator to stored handles. | Delete the old iterator and migrate all six callers. Context inclusion reuses the original premise, and selected Integer equality reads its operands directly. Merged in [PR 4690](https://github.com/clicklang/click/pull/4690). |
| 2 | Close the map's search and upkeep scans. | Both scans return stored handles. Rebuilding indexes and selecting search premises preserve the original producer. Remove their old-returning methods and update test enumeration. Merged in [PR 4694](https://github.com/clicklang/click/pull/4694). |
| 3 | Separate fact-key ordering from access to the written condition. | Remove the map's dependency on whole-condition export for comparison and lookup. Check old ordering, fingerprints, and original premises on equal keys. |
| 3a | Compare Boolean connective keys in written field order during fact insertion and lookup. | Retained `BoolIf` and `BoolEqual` roots can be inserted and found in either operand representation without materializing their whole condition. A nested atom uses the spelling the enclosing connective would export. Merged in [PR 4696](https://github.com/clicklang/click/pull/4696). |
| 3b | Remove the remaining standalone atomic export from fact-key comparison. | Inspect `written_order_view` and the atomic identity fallbacks, preserve producer-specific standalone spelling, and verify ordering, fingerprints and equal-key premise retention against the written reference. Merged in [PR 4701](https://github.com/clicklang/click/pull/4701). |
| 4a | Retire Boolean calls as the first end-to-end variant. | Delete the `BoolApplication` enum arm. Lower, substitute, check, and raise a Boolean call while retaining its written arguments. Completed on master in [PR 4748](https://github.com/clicklang/click/pull/4748). |
| 4b | Migrate Boolean constants, variables, conditionals and equality. | Producers build typed Boolean roots. Decision, substitution and rendering of these four forms use those roots. Remove their old-only construction paths. Completed on master at `8741cca467` in [PR 4756](https://github.com/clicklang/click/pull/4756). |
| 5 | Migrate the six mathematical Integer comparison forms. | One typed operator path handles all six in construction, proof matching and raising. All six legacy variants were deleted in [PR 4797](https://github.com/clicklang/click/pull/4797). Tests cover complement, reversal and reflexivity. |
| 6 | Migrate machine comparison and overflow conditions. | Completed in [PR 4997](https://github.com/clicklang/click/pull/4997). Checking and replay consume typed operands for both forms. The old variants, constructors and matchers are gone. The stored predicates preserve written width, signedness and word equality rules. |
| 7 | Migrate address, address-offset and pointer equality through construction, lookup and replay. | Delete old equality construction on these paths. Exercise two declarations with equal address keys but different names or types in both insertion orders. Each raised premise and certificate must identify its own producer. Completed on master at `fe49115097`. The [premise index](https://github.com/clicklang/click/pull/4917), [binder traversal](https://github.com/clicklang/click/pull/4930) and [certificate replay](https://github.com/clicklang/click/pull/4951) retain the written producer. [Reasoning and memory consumers](https://github.com/clicklang/click/pull/4970) build the three stored equalities directly. Step 10 removes the legacy output adapter. |
| 8 | Migrate Float32 and Float64 conditions and algebraic equality. | Completed. Construction, substitution, proof search and replay use stored float predicates and algebraic equality operands. All three old variants are deleted. Coverage includes unordered comparisons, both read-site insertion orders, exact cited rewrites and constructor equality. |
| 9 | Cut over Boolean owners at the kernel and frontend boundaries. | Completed. Proposition storage, machine conditionals and Boolean arguments retain typed Boolean roots. The native input storage is gone. Surface lowering, raising and diagnostics round-trip all 19 forms. |
| 10 | Delete `OldConditionTerm`. | The enum, its Boolean output caches and its compatibility accessors are deleted in [PR 5101](https://github.com/clicklang/click/pull/5101). Production and test targets use stored Boolean fields. The pointer-equality regressions check the admitted declaration name and type in raised and replayed premises, in both insertion orders. |
| 11 | Migrate machine constants, variables and thread handles. | Construction, inspection and rendering use typed roots. The three old leaf variants are deleted. Written literals retain every bit and their declared format. Variable and thread handles retain their respective identities. Verified on master at `5b045df912` after [PR 5112](https://github.com/clicklang/click/pull/5112). |
| 12 | Migrate binary and unary arithmetic. | Evaluation, simplification and proof arithmetic read typed operands. Signed division, remainder and right shift keep the operator format. Shift counts retain their own width. The original work bounds hold through 256 operations. Master at `9535d427c3` includes the recursive unary and binary deletions from [PR 5139](https://github.com/clicklang/click/pull/5139) and [PR 5155](https://github.com/clicklang/click/pull/5155). |
| 13 | Migrate machine cast, Integer-to-machine conversion and Boolean cast. | Lowering, normalization and replay share typed conversion rules. Delete old cast construction and matching. Check signed extension, truncation, and the written source and result formats. |
| 14 | Migrate machine conditionals. | Both branches and the condition remain typed from lowering through evaluation and raising. Delete the old conditional constructor and branch walkers. |
| 15 | Migrate Float32 and Float64 negate and binary operations. | Completed. Float32 and Float64 negate and binary operations retain typed operands in written order. The four recursive machine variants are deleted. Evaluation preserves the result carrier. At each width, Surface raises, prints and reparses negation, addition, subtraction, multiplication and division with the original operand order. |
| 16 | Migrate memory loads and integer addresses. | Completed on master at `58160a4aff` in [PR 4982](https://github.com/clicklang/click/pull/4982). Memory reasoning, substitution and diagnostics use the typed read or integer address and no longer construct the old variants on those paths. Indexed execution and scalar read selection retain the selected cell. Substitution and diagnostics inspect its exact point, kind and written address. Integer-address observations retain the object class and the spelling of the pointer. Checked load witnesses and native program values request a written scalar at their output boundary. The machine exporter still supplies `MemoryLoad` and `IntegerAddress` for native values through `KernelTermExport::machine`. The float read adapter still supplies the scalar required by `float_native_value`. Those output dependencies remain for Steps 23 and 24. |
| 17 | Migrate both machine call forms. | Pure and mixed-sort Click calls retain argument sorts and written producers through unfolding and replay. Remove their old builders. |
| 18 | Migrate pure application counts. | Resource checking, substitution and surface rendering use a typed representation for the count. Verify the representation and argument identity before deleting the old count constructor. |
| 19 | Migrate range folds. | Construction, rewriting and checking preserve the binders, bounds, initial value and body under typed storage. Remove the old fold builder and traversal. |
| 20 | Migrate machine-valued algebraic matches. | Typed match arms preserve binding scope, refusal and checked reduction. Remove the old match builder and traversal. |
| 21 | Close machine storage and identity. | Remove old machine operands from stored values, argument slots, observation inputs and map keys. Replace written payloads with the producer data needed for replay and raising. Test equal-key producers and branch isolation. |
| 22 | Close cross-family machine consumers. | Completed. Equality [history](https://github.com/clicklang/click/pull/4940), [queries](https://github.com/clicklang/click/pull/4949) and [admission](https://github.com/clicklang/click/pull/4992) use typed operands. [Replay](https://github.com/clicklang/click/pull/5010) preserves the cited read and its width, and [pointer registration](https://github.com/clicklang/click/pull/5024) recognizes named reads inside arithmetic. [Difference constraints](https://github.com/clicklang/click/pull/4967) preserve operand order. [Variable collection](https://github.com/clicklang/click/pull/4976), [substitution](https://github.com/clicklang/click/pull/4981) through [execution state](https://github.com/clicklang/click/pull/5004), [ordinary and checked rewriting](https://github.com/clicklang/click/pull/4986), and [exact rewriting](https://github.com/clicklang/click/pull/4998) use typed views. The old whole-tree entry points are gone. |
| 23 | Close remaining machine frontend and certificate boundaries. | Language and surface lowering produce typed handles. Diagnostics, raising, certification and replay consume them. Migrate remaining fixtures and delete the boundary exporters. |
| 24 | Delete `OldMachineTerm`. | Remove the enum, legacy operand alternatives, structural old-tree caches and remaining compatibility constructors. All targets compile with both old types gone. |
| 25 | Validate retirement on the full repository. | Run the integration gate, regular-corpus fact-stability audit, round-trip census and scaling checks below. Record results and resolve representation regressions before closing the migration. |

### Step 21 machine storage and identity

Scalar literals, variables, thread handles, read names and numeric addresses
have typed storage keys. Stored memory cells and descriptors retain their
selected read points and address declarations for written output.
[PR 4932](https://github.com/clicklang/click/pull/4932),
[PR 4946](https://github.com/clicklang/click/pull/4946),
[PR 4954](https://github.com/clicklang/click/pull/4954),
[PR 4959](https://github.com/clicklang/click/pull/4959)

Machine argument slots retain each producer’s written value. Array arguments
carry the selected read point, and population transfers look up a typed scalar
key after checking custody in the requesting branch.

The 64-bit equality citation index files each written neighbor with its admitted
premise. Native and typed queries use the same numeric bucket. A sibling can
render a comparison without changing the operand returned by a later admission.
Step 22 consumes the selected operand and premise together.
[PR 4966](https://github.com/clicklang/click/pull/4966),
[graph query handoff](https://github.com/clicklang/click/pull/4949#issuecomment-7329361113)

A pending thread creation keeps its selected status word through memory deltas
and substitution. Zero and nonzero statuses select the existing success and
failure states. The substitution visitor maps the stored word directly.
[Status mapper and caller](https://github.com/clicklang/click/pull/4981#issuecomment-7334340362)

A word-only call with an unsized argument stores the written literal bits,
thread leaf or counted application in its selected slot. Looking up the call
leaves the slots’ compatibility outputs cold. A count stored in a memory cell
or a machine observation retains the slice application that produced it.
[PR 4999](https://github.com/clicklang/click/pull/4999),
[PR 5013](https://github.com/clicklang/click/pull/5013)

Guided int32 instantiation keeps the chosen candidate’s written read point.
Signed 32-bit and unsigned 64-bit proof bounds use typed scalar keys. Their
pointer-translation reader looks up just the selected operand.
[PR 5007](https://github.com/clicklang/click/pull/5007),
[PR 5013](https://github.com/clicklang/click/pull/5013)

Stored mixed machine calls keep the selected application slots. Two calls
with the same numeric argument can each raise the read point supplied by
their own program-value argument.
[PR 5019](https://github.com/clicklang/click/pull/5019)

Unsized word slots now retain integer addresses, Integer conversions, and
floating operations directly. Stored conversions keep the written destination
and the separate program carrier. The null-address reading and the conversion
replay both use the selected producer.
[PR 5023](https://github.com/clicklang/click/pull/5023)

Stored reads and slice counts compare and hash by their selected data.
Floating argument keys retain the program carrier and written payload.
Quantified replay keeps the selected witness.
[PR 5034](https://github.com/clicklang/click/pull/5034)

Raw nested arguments use retained call slots. Selecting a child borrows its
producer without opening another child’s output. Imported machine observations
prepare their lookup keys from these slots.
[PR 5037](https://github.com/clicklang/click/pull/5037)

Consistency and ranking maps use scalar keys or retained coefficient
operands. An Integer observation of a read shares its numeric identity and
raises its own declaration and point.
[PR 5040](https://github.com/clicklang/click/pull/5040),
[PR 5046](https://github.com/clicklang/click/pull/5046)

Native observation leaf keys retain their exact scalar atoms. Mixed machine
observations keep each call's selected application beside its numeric identity.
[PR 5052](https://github.com/clicklang/click/pull/5052)

Floating call slots retain their program carrier and written read point.
Stored machine choices, folds and matches retain the selected operands and
binding declarations. A sibling memory branch can advance without changing the
binding names that another branch raises from an equal memory key.
[PR 5059](https://github.com/clicklang/click/pull/5059)

Stored floating calls, matches and recognized conversions use retained
producers in locals and memory cells. Equal keys keep each branch's argument
or operand read points. Captured machine calls also build their keys from
their selected argument slots and keep the complete written call cold until
explicit output is requested.

Other written floating inputs, such as conditionals, retain their word slots
in memory and local storage. Their keys read the slots directly. Written
output keeps the selected branch's operand read point and literal bits.

A native arithmetic lookup uses the retained typed import to check a
fingerprint match. Signed and unsigned probes reuse the same written syntax
within one verification session.
[PR 5063](https://github.com/clicklang/click/pull/5063)

Framing results key the selected written read points. Order bounds keep each
selected operand with its admitted premise so replay can recover the point
that supplied the bound.

Integer observations of addresses share a key by numeric address and keep the
selected object declaration. A sibling memory store can advance without changing
the address or written read point recovered from another branch.

Preservation and resource field lookup tables keep their selected retained
values. Native and typed probes share the same keys. Each selected value keeps
its own written point, and nested scopes restore the caller's observations.

Stored binary operations with written leaves keep their operator, format and
two typed operands. Unsized argument slots use the same producer and can
compare or hash it before any caller requests a written machine word.

Canonical word and atomic load memos retain typed keys with the selected
producer's written read point and address declaration. Both memo layers
share the same prepared key. Read-free arithmetic keeps its written form
without running canonicalization.

Unsized compound word slots retain the written arithmetic, choice, fold, and
match producers. The selected metadata includes bound names, declarations,
and read points. Leaf arithmetic comparisons read the typed operands, and a
store citation selects its left read directly.

Pure applications key algebraic and other descriptor arguments by typed
identity. An equal constructor argument can share an application key while
each call keeps the read point written in its own argument.

Stored memory cells keep compound word producers in their selected slots.
Equal cell keys can share a memory identity while each branch raises the
read point stored by its own producer, including after a sibling write.

Difference graph nodes and residue lookups use typed keys after a borrowed
fingerprint probe. Selected arithmetic keeps the retained root as the exact
match witness, and a sibling admission leaves the earlier index unchanged.

Supplied machine observations keep a typed written slot alongside their
numeric identity. A selected call recovers its own argument read point. Mixed
arithmetic can use the observation without exporting the shared operand DAG.

Machine local bindings and outcomes retain their written word producers.
Local-name indexing and execution-variable reservation read the selected type,
fingerprint and literal directly. Native and typed observations share the local
key while explicit output keeps the original word.

A pending reallocation keeps each selected copied cell in retained memory
storage. Concrete zeroed prefixes use byte counts. Resolving a successful
resize writes the selected cells, and a failed resize preserves the old block.

Complete pointer-sized integers retain their numeric producer, pointer and
tag in memory, locals, outcomes and application slots. Native and typed cells
share a key and keep the historical memory hash. A selected argument or
sibling memory branch raises its own numeric read point.

Compound machine observation and scalar fact lookups use retained written
keys. Observation probes match the selected syntax in its format and arena.
Numeric fact keys reuse prepared compound operands, while a cited operand
retains its own spelling, read point and source proposition.

A recursion anchor retains each selected machine ranking word at its declared
carrier. Variable reservation reads the stored measure, and descent checks
recover the numeric operand chosen at that anchor's entry point.

Memory-resolution equality memos and recursion guards share the prepared typed
word keys for their selected operands. Guard reentry and incomplete-query
handling stay within the same branch and proof scope.

The comparison read collector keeps the exact point and address of its first
selected structural read for each key. Presence checks use the retained
descriptor directly, and diagnostic output renders the selected descriptor.
Atomic load canonicalization and comparison-form word caches keep their written
results. Cold and warm reads preserve each selected address's declaration.
The pointer-read cache also retains the selected cell. An unplaced counted
slice lookup keeps its own application producer when the answer is cached.

Scoped comparison rewriting retains the selected storage value in its
structural read replacement table. A counted slice supplies its original
application as the replacement, including when a sibling uses an equal call.

Machine condition-side indexes and overflow decisions use typed operand keys.
When canonicalization preserves read-free arithmetic, the index reuses the
retained arithmetic identity. A lookup still returns the admitted condition
with its own spelling and producer.

A symbolic population batch keeps its selected quantity in stored machine
form. Count observation and custody transfer use the quantity from the
selected branch, including its original read point.

Opaque population imports retain entry counts, symbolic member quantities,
and deltas. Replaying an equal-key import keeps the count read first admitted
in that branch. Variable lookup reads the retained declaration directly.

A mixed application nested in an unsized word slot retains its name and
individual argument slots. A scalar storage key reads the retained slots,
and explicit output recovers the selected application's written read points.
A bounded proof scan visits the selected slots under its existing work limit.

Compound descriptor arguments and complete pointer-word operands use the
selected written producer. The scalar leaves in a compound operand keep
their exact tags and bits. Hashing a written arithmetic descriptor preserves
the native hash with its compatibility output cold.

Machine predicate keys retain their operands' roots. Written leaf hashes and
the comparison memo use typed operand identities. The recursion guard keeps
the written carrier so a narrow comparison can still consult its promoted
form.

The checked completion index files literal outcomes by their typed carrier,
written format and bits. A complete pointer-sized word keeps its pointer and
tag in the key. Compound results bypass the literal index.

Specialized returned authority evidence keeps the selected population count
in machine storage. A count without a delta keeps the original producer
from the live ledger, including its exact read point. Two replay orders
preserve the first admitted count in each sibling branch.
The specification count observation also keeps the selected entry and member
quantities in storage while checking the count bound.

Step 21 remains open for the remaining compound word slots, observation inputs
and machine-keyed maps.

### Remaining call and match output dependencies

Step 20 shares the constructor-field substitution used by retained and native
matches. Proof rewriting keeps a stored bitvector match in its result slot.
An explicit old program-value output still reaches the match builder through
`ExecutionValue::into_native` and `KernelTermExport::argument`, which call
`KernelTermExport::machine` in `primitives/kernel_term/machine.rs`. Its
`Node::Match` arm calls `KernelMatch::export_machine` in
`primitives/kernel_term/matches.rs` to return an `OldMachineTerm`.
The retained result interface in [#4944](https://github.com/clicklang/click/pull/4944)
serves storage and execution handoffs. Symbolic Bool, Float32 and Float64
matches keep their scrutinee and arm bodies through spec evaluation. A Bool result preserves each arm's raw word
or logical Bool, and a floating result preserves the written bits and carrier.
Boolean truth and equality read the arms at UInt8. Surface raises the scoped
arms directly. An explicit native scalar output
assembles the written arms through `KernelMatch::export_scalar_arms`.

Step 17 uses the shared Boolean argument interface for mixed-sort Click calls.
Pure machine calls retain the written formats of arithmetic operands, thread
handle producers and slice counts. For a word-only call with an unsized
argument, `StoredMachineTerm::operand_view().word_call()` returns the name
and ordered slots. `slots.get(index)` borrows one independent written
producer. A bare variable has no argument format, and a read retains the
point and cell chosen by its producer. Call construction can mix a
`StoredMachineTerm` with raw words through
`KernelTerm::written_word_call`. Each `slots.argument(index)` borrows the
selected operand and reports its own optional result format. For a raw
nested call or conditional, `word_call()` and `conditional_view()` expose
its written children even when its result format is unknown. A call builder
can supply an untyped nested call with `WrittenWordSlot::untyped_call`.
`slots.nested_call(index)` lends its optional result format, name and
ordered slots directly. Selecting a child leaves both calls’ whole-word
outputs and the child’s siblings cold. Surface raising reads retained call
slots directly for standalone and nested word calls. For a captured mixed-sort
machine call, `KernelTerm::captured_machine_application()` lends the written
producer. Its `name()`, `arity()` and `argument(index)` borrow the name and
selected descriptor on first access, including for descriptor-only calls.

Step 18 substitutes the application slots directly. Its
[scope and alpha-key change](https://github.com/clicklang/click/pull/4968)
moves the count's remaining bound-variable and alpha-key readers to those
slots. The mixed call's own `MachineLeaf::Application` uses
`SharedPureApplication::native_call()` for explicit whole-word output. It
builds that output on first request and reuses it on subsequent requests.
Word-only layout queries also have explicit written outputs, including `TypeParameterName::size_term` and the
`ProgramExpression::Value` produced by Surface raising.

### Step 18 remaining written count reader

The slice data and count retain the same written application through checking
and substitution. Length projection, resource sizes and Surface raising read
the typed count. The old count builder and reconstructed-call helper are gone.
[PR 4956](https://github.com/clicklang/click/pull/4956)

Bound-variable collection and alpha identity read the application's ordered
argument slots. The alpha key keeps the enclosing binder environment and the
application name. The free-variable, capture, scope and connection readers
also consume those slots directly.

Pointer alpha keys, storage keys, equality-graph counts, and Surface slice
construction read the retained count. Naming a slice checks the written
producers of both its data and count. Logical pointer equality still compares
application identity.

A pointer's length projection returns the stored UInt64 root. Address-only
rewrites and frame transport keep a counted application in place. Scalar
substitution maps its written arguments even when the slice data has a
different producer. Pointer ordering and hashing read a counted application's
logical identity while retaining its arguments for written diagnostics.
A fold obligation whose accumulator occurs through a
slice count retains the Integer binder.

Explicit native outputs still need the old count constructor.
`LoadKind::SliceCount.read_cell` returns a native `ProgramValue::UInt64` and
uses `Pointer::written_element_count`. A native `read_over_write_value` also
requests `KernelTermExport::machine` for a stored application's count.
The arithmetic identity reader inspects the selected operand directly.
Rewrite carrier collection reads the count's application arguments and a
machine fold's four children and two binders. Comparing stored predicates
in `rewriting_a_count_rewrites_its_application` can still reach
`written_predicate_operand`, which requests the written machine operand
through `KernelTermExport::condition_machine_operand`.

### Step 19 remaining machine export

Symbolic int32 range folds lower to `KernelFold`. Checking and scoped
rewriting keep the start, end and seed outside both callback binders. Surface
raising enters those binders only for the body.

The shared machine export still requires the boxed variant.
`ExecutionValue::into_native` requests a program-valued argument from
`KernelTermExport::argument`. Its machine case calls
`KernelTermExport::machine`, whose `Node::Fold` arm calls
`KernelFold::export_machine` to build `OldMachineTerm::RangeFold`.
Native callers that return the rewritten word also need this output:
`TermRewrite::bits`, `substitute_bitvector_variable` and Surface
`normalize_bitvector`. The old range-fold builder has been removed.
Fold reduction and variable substitution both operate on `KernelFold`.
The program evaluator's native path, `evaluate_program_expression_paths`,
maps each retained result through `ExecutionValue::into_native`. Returning
a stored word works for resource substitution through `StoredMachineTerm::from_root`.
The native evaluator and rewrite signatures still require the boxed output.
[PR 4933](https://github.com/clicklang/click/pull/4933)

Surface normalization of a stored machine fold visits its bounds, initial
value and body as typed operands, preserving both callback identities.
Conditional and nested fold operands share the normalizer's DAG cache.
The native `normalize_bitvector` result still requires a written word.

The Step 19 comparison probe disables only the machine exporter's fold arm.
On `215aaa92ab`, the short fold fixture reaches it through
`retained_integer_comparison`, `stored_machine_spelling`, and
`NativeComparisonView::boxed_condition`. The spelling selector now builds the
fold comparison from retained operands, preserving its format, polarity and
constructor reductions.

With that route migrated, the same probe reaches
`StoredConditionTerm::cmp` during fact lookup. Its written predicate identity
reads `written_predicate_operand`, which calls
`KernelTermExport::condition_machine_operand` on the arithmetic containing
the fold. This ordering fallback also handles stored count predicates.

### Step 23 frontend and certificate boundaries

Exceptional post-state and ensure certification bind the selected throw and read
its type without constructing native output. Specification capture preserves
the producer of an evaluated word and the declaration of a written variable.
The diagnostic name of a read comes from its point, cell and load kind. Reusing
a wide slice's parameter name also requires its written data and count.
[Exceptional exits](https://github.com/clicklang/click/pull/4939),
[specification capture](https://github.com/clicklang/click/pull/4955),
[read and slice naming](https://github.com/clicklang/click/pull/4984)

A Boolean refusal uses the parameter holding the selected producer. A byte
can name a logical guard when it holds that guard's UInt8 cast. Two guards
with equal read keys keep their respective declarations, and naming them
leaves the native output cold.
[Boolean diagnostics](https://github.com/clicklang/click/pull/5213)

A Float32 or Float64 parameter read keeps the name for its selected point,
cell and load kind, including when two versions share an entry memory.
A returned floating variable can take the name `result`. Naming a compound
result leaves the names of its operands intact. Both widths keep native
argument and machine-leaf output cold during naming.
[Floating parameter and result names](https://github.com/clicklang/click/pull/5230)

Comparison certification reads the relation, format and two operands from
the retained guard. Literals, declared variables and read descriptors keep
their written identities. Changing the cell, load kind or selected read
version of the same memory refuses the comparison. The guard and read stay
cold in both the successful and refused checks. Compound operands still
reach `StoredConditionTerm::written_comparison_operands`.
[Comparison certification](https://github.com/clicklang/click/pull/5223)

Source and resource certificates pass retained machine arguments into checked
replay. Theorem bindings, call maps, witnesses and loop ranges retain their
selected producers. A refused resource clause can name the operand certification
captured.
[Resource replay](https://github.com/clicklang/click/pull/5003),
[checked resource inputs](https://github.com/clicklang/click/pull/5011),
[source and refusal bindings](https://github.com/clicklang/click/pull/5015),
[proof arguments](https://github.com/clicklang/click/pull/5022)

Slice entry and wide-range coverage carry their selected endpoints into replay.
Read certification compares the point, cell and load kind on the descriptor.
[Slice entry, coverage and certificate reads](https://github.com/clicklang/click/pull/5030)

Surface segment seeding and checked loadability take their bounds from
the evaluated range. Rescaling a wide range keeps its endpoint in the product,
the no-wrap claim and the refusal that names the undecided product.
[Surface segments](https://github.com/clicklang/click/pull/5035),
[wide-range certificates](https://github.com/clicklang/click/pull/5038)

Exact and indexed specification reads preserve the selected thin address and
cell descriptor. Floating certificate comparisons retain the read's point,
address and load kind and distinguish literal carriers with equal bits.
[Specification cells](https://github.com/clicklang/click/pull/5041)

An expanded fold premise can carry a symbolic member offset such as
`offsetof(Node<T>, next)`. The parser resolves the written record and field
through their declared layout and reconstructs the retained UInt64 query.
Both generic C++ expansion fixtures replay with proof search disabled on
upstream `b0e60b82eb`. Their selected claims have 2,191 stable lowerings and
the same 194 raise/lower rows as the exact release parent.
[Symbolic member offsets in expanded proofs](https://github.com/clicklang/click/pull/5682)

Read-over-write replay keeps the captured outcome and diagnostic cell.
Surface raising carries the stored integer and floating literal, and a
sequence literal raises and renders each captured slot in order. Array
arguments retain their recorded point when the specification selects the
array block. The floating read regressions cover both widths, selected
points sharing a memory, load kind and cold native output.
[Proof outcomes](https://github.com/clicklang/click/pull/5047),
[combined floating-read checks](https://github.com/clicklang/click/pull/5039#issuecomment-7338310444)

A recorded population count takes its value from the evaluation at the named
state after checking the path's obligations. A function-pointer load trace takes
the produced local from the accepted step and retains the address evaluated in
its entry state. Specification subobjects retain a selected pointer read while
replacing the bounds. Wide pointer arithmetic reports its thin-pointer
requirement before reading the slice count.
[Recorded specification inputs](https://github.com/clicklang/click/pull/5082)

Surface raising of a stored resource argument reads a captured logical
Boolean directly. The typed Boolean load round trip preserves the exact
read spelling and leaves the native argument cache cold.

Surface composite resource substitution passes stored program arguments into
the body without exporting their values. A Float64 regression checks the
selected read from two points sharing one memory and keeps both native
output caches cold. [Surface resource substitution](https://github.com/clicklang/click/pull/5143)

Surface raising uses the declaration chosen for an equal read in its
branch. Scaled pointer diagnostics retain the written casts in the index and
the signedness of a wide displacement.
[Selected indices and declarations](https://github.com/clicklang/click/pull/5077)

A refusal selects relevant facts from the written variable or the named load
and its decoding. Equal load keys from different declarations retain the
name selected in each branch during raising and replay. The relevance check
leaves both native machine leaves cold and excludes reads of a different
cell, version or kind. [Diagnostic relevance](https://github.com/clicklang/click/pull/5200)

Both proof diagnostic renderers read stored Integer observations through their
written operands. Count arguments and fold scopes render directly. The
count-argument regression checks that the native output stays cold.
[Integer diagnostics](https://github.com/clicklang/click/pull/5182)

Registered Int32 and UInt32 read equations raise from the retained variable
and read descriptor. The saved-state regression checks the selected point
and keeps the predicate's native operand cache cold. A read equation with the
wrong state still refuses. [PR 5178](https://github.com/clicklang/click/pull/5178)

On upstream `f1bac042de`, `evaluate_spec_pointer_offset_paths_in` passes
the selected index to `pointer_index_displacement`. The narrow index keeps
its signed promotion and read version. The unsigned wide index retains its
scale. Surface normalizes signed 32-bit products, division, remainder,
shifts, complement and bitwise binary operations from the written operands.
Invalid operations retain their spelling. All 1,997 focused checks,
including 1,942 deterministic scaling cases, and both low-word expansion
tests passed on the published revision.
[Specification indices and Surface normalization](https://github.com/clicklang/click/pull/5269)

The slice-entry span and coverage expose two downstream dependencies.
Filing the slice local reaches the native pointer through `held_address_base`.
Indexing its comparison reaches the written operands through
`PureFactContext::assume_condition_once_shared` and
`StoredConditionTerm::written_comparison_operands`. Those storage and
graph consumers still need their own retained inputs.

`loadable_covered_by_fact` passes the cited region width to
`PureFactContext::proves_loadable_cell_from_region_elements` as an operand
view after upstream `099598f9f3`.
`execution_state_justifies_loadability_obligation` still passes the requested
byte width as `&OldMachineTerm` to
`PureFactContext::proves_memory_loadable_for_memory_resolution`. That proof
entry point reconstructs the exact lookup key and reads the cited span's
written width when it checks symbolic coverage.
[Retained range endpoints and widths](https://github.com/clicklang/click/pull/5305)

The C scalar declaration boundary passes the initializer from
`CGlobal::to_kernel_global_with_value` and
`CStaticLocal::to_kernel_static_with_value` to the corresponding
`with_stored_initializer` constructor. Scoped preservation
records retained indexed and exact specification reads through
`typed_reads::record_execution_at`. The older logical read path passes
its existing native result to `typed_reads::record_at`.
[Scoped retained observations](https://github.com/clicklang/click/pull/5147)

Surface normalization retains word calls and their ordered arguments.
It returns the selected signed Int32 variable or typed read for addition
and subtraction of zero and multiplication by one. Other arithmetic inside
`checking::normalization::machine::normalize` still passes
`field.old_form()` to `normalize_bitvector` for the native operator rules.
[Signed Int32 identities](https://github.com/clicklang/click/pull/5195)

Floating outcomes with different widths are refused before native output.
Different outcomes at the same floating width in
`retained_values_equal_for_memory_resolution` reach
`bitvector_terms_proven_equal_for_memory_resolution`, whose memo key takes
two native words. Outcome certification compares the checked proof's
memory and the path's memory through `memories_definitionally_equal`.
That boundary now uses the same-heap and memory-resolution checks. Removing
the unplaced cell-by-cell fallback also removes its
`materialized_load_is_unchanged` caller of `checked_atomic_load_equality`.
[PR 5175](https://github.com/clicklang/click/pull/5175)

The checked sequence predicates in `sequence_member_comparisons` and
`finite_sequence_equalities` pass retained UInt64 operands to the checked
word comparison. The selected read point, cell, and load kind survive
equal comparison keys, and the existing null, alignment and literal
reductions still apply. Other element carriers still use
`program_value_comparison_proposition`. [PR 5161](https://github.com/clicklang/click/pull/5161)

Specification lowering keeps the signed Int32 comparison when a retained
variable plus or minus a literal is compared to a written literal bound.
The targeted audits found zero fact-stability differences in 4,970
lowerings across `c_static_function.md`,
`separation_elements_index_word_from_an_integer_fact.md` and
`solve_reads_bounds_before_function_exit.md`. [PR 5157](https://github.com/clicklang/click/pull/5157)

The Rust Boolean raise/lower audit formerly panicked while rewriting a
stored comparison. The retained narrow raiser preserves typed Boolean
cells and the written formats and order of narrow literals. On upstream
`2d6faa140d`, all 85 entries round-trip and all 96 fact-stability checks
match in `examples/rust-bools/bools.click`.
[Proof traversal](https://github.com/clicklang/click/pull/5101),
[retained Boolean bounds](https://github.com/clicklang/click/pull/5130),
[narrow literal raising](https://github.com/clicklang/click/pull/5152)

The regular fact-stability audit at master `88b15397d5` checked 1,425,032
lowerings and reported 110 differences. The recorded differences occur at
`checked proof proposition` in the same 11 proof files as at `1cbaaf02c8`,
where the audit reported 112. The two fewer recorded differences are in
`resource_fold_rejects_wrong_copied_packed_parent.md`. Both runs listed 53
proof containers with unexpected verification outcomes. The separate raise/lower
census at `88b15397d5` reported 13,636 failures in 172,866 checks and 54
unexpected proof-container outcomes. Its `unraised` count fell from 5,048 to
5,029 compared with the reference run. The counts for differences, polarity
and failed lowering stayed the same.

On upstream revisions `1ad3ea992a` and `7c6b09027c`, the regular audit of
[`proof_match_payload_identity_rejects_overwrite.md`](../mdtests/proof_match_payload_identity_rejects_overwrite.md)
reported seven differences in 746 lowerings. They first appeared during the
post-store proof of `(other->tag & 1) == 1`. Its separate raise/lower census
reported two unraised facts and ten differing goals in 32 checks. The ten
goals arose during smart rewrites. A stored 64-bit word equality over two
bitwise expressions raised to a comparison whose lowering compared their
Integer observations. The original post-store claim still received its
expected refusal.

The displaced-loadability raiser and typed segment lowerer recovered both
unraised facts. On upstream `b2dc2b3a75`, the stale-match proof still refused
the post-overwrite claim. Seven of 819 lowerings differed and ten of 36
round trips changed the word comparison. The wrong-copied-parent fixture
had eight differences in 476 lowerings and two tracked refusals.
[Displaced loadability](https://github.com/clicklang/click/pull/5174),
[typed segments](https://github.com/clicklang/click/pull/5171)

In both fixtures, the first difference is a masked UInt64 read through a
pointer-valued call. The two lowerings agree on the read point, version, load
kind and logical cell. The exact address keeps the payload of the call that
produced it. `SharedMachineIntegerTerm::observe_shared` asks
`integer::observation_identity::normalize` for the numeric key. Its written
`MemoryLoad` arm copies that address, including the distinct call payload.
The masked `identity(p)` reproducer differs in its single lowering. Dropping
the mask or using `p` directly gives zero differences in one lowering.
[Compound observation reproduction][step25-word]

On upstream `9be9a804c0`, after the primitive read-point migration, the
explicit packed-pointer cast and the saved read after an overwrite each
verify with zero differences in eight lowerings,
eight matching round trips and three passing expansion sites. Checked-only
replay of the expanded handoff passes. Removing the alias or alignment
premise refuses the pointer equality.
[Cast handoff][step25-pointer] · [Checked replay](https://github.com/clicklang/click/pull/5189) ·
[Primitive read points](https://github.com/clicklang/click/pull/5209)

Checked replay and Surface raising now read the UInt64 operand from the
explicit pointer cast's retained application argument. A masked read keeps
its point, cell, load kind and operand order. A declared scalar registered
as a read keeps its variable identity. The cast regression covers two exact
read versions of one memory with the stored word output cold.
[Explicit pointer-cast operands](https://github.com/clicklang/click/pull/5239)

On upstream `c59a1a5197`, the default public condition-transport test
constructs both reads of byte 4 at their own execution states. A store to
byte 0 preserves the checked condition across those distinct reads. All four
external tests and the all-targets build passed.
[Public read construction](https://github.com/clicklang/click/pull/5249)

On upstream `e3c9653c5b`, resource diagnostics read only the displayed
argument slots. The memory-transform trace uses the declared scalar name.
Range-collision labels and missing-resource messages retain both written
endpoints, including conditional bounds. The hidden-record refusal kept its
field spelling. The explicit pointer-cast control verified with zero differences
in eight lowerings, eight matching round trips and three passing expansions.
[Resource arguments and range diagnostics](https://github.com/clicklang/click/pull/5258)

On upstream `7f96b52db2`, raising a complete-word cast at entry, an
intermediate statement, or the current state retains the read that supplied
the word. All three cast facts reproduced their written form. The fixture
verified with zero differences in seven lowerings and eight matching round
trips. Raising an observed conditional also retained the comparison's operand
order. The marked linked-list control had 261 stable lowerings and fifteen
matching round trips. A focused cell guard still had one differing round trip
in eight.
[Historical cast and conditional raising](https://github.com/clicklang/click/pull/5261)

The same head still reproduces the independent call-result observation
difference in the masked `identity(Cell::At(p))` bound. One of two lowerings
and one of eight round trips differ. Reading the cell directly gives two
stable lowerings and eight matching round trips. Both proofs pass. The
unbounded call and direct controls each give five stable lowerings and eight
matching round trips. The bound still reaches the observation-identity
normalizer described above.
[Call-result observation reproduction][step25-word]

On upstream `d533bdffa9`, C scalar global and static-local declarations
carry their typed initializer into kernel storage. This includes implicit
integer zero, signed and unsigned widths, both floating widths and the
one-time initialization of a static local. The public constructors and
explicit program-value accessors continue to support existing callers.
[Scalar C initializers](https://github.com/clicklang/click/pull/5265)

On upstream `9aad3cc2b0`, finite sequence membership and equality read the
selected machine slots in order. Membership at Float32 and Float64 retains
the read point and applies IEEE equality, including for signed zeros and
NaNs. Wide integer membership retains its bounded mathematical equality.
Refinement retains the left scalar admission and the numeric projection of
the right pointer-sized integer. Compound comparison certificates check the
written pair in order and refuse unadmitted children. All 2,044 focused
tests, including 1,937 scaling cases, and both low-word expansions passed on
the published revision.
[Sequence and compound certificate replay](https://github.com/clicklang/click/pull/5279)

On upstream `cc10ee3d32`, an undecided do-while successor prints the
checked pointer read at its recorded loop-test entry. The original loop,
the explicit-arm control and the split copied from the diagnostic each
verified with zero differences in 26 fact-stability checks and six
successful checked expansions. A lone step still refused with both branch
conditions. The three proofs had the same existing range and algebraic
round-trip failures.
[Recorded loop-test diagnostic](https://github.com/clicklang/click/pull/5290)

On upstream `6ad9cfa904`, mixed-call certification reads captured
applications by name and ordered argument slot. The selected first-slot
refusal keeps the later slots and the native call cold at arities 2, 32 and
256. Typed calls still use the width-specific slot rules.
[Captured mixed-call certification](https://github.com/clicklang/click/pull/5291)

The alias-cast handoff changed again on upstream `dfca30668d`. Its written
and saved proofs still pass in both mask orders. The written form has zero
fact differences in 39 checks with three tracked refusals. The saved form
has zero differences in 44 with two tracked refusals. Each has eight
matching round trips in nine and three passing expansion sites. The
written fact keeps `seen`. The differing generated rewrite goal uses `dst`
and relowers to `address(target) == address(target)`. The previously
accepted checked-only proof refused at its cast’s `close()`.
Removing the alias or alignment premise also refuses. The checked caller
is `spec::pointer_word_cast::checked_value`. The directly named cell
reaches the `memory.known_value` branch in
`canonicalized_retained_symbolic_load_value_with_identity` before the
logical-cast scope check.
[Checks on the merged touch-index change](https://github.com/clicklang/click/pull/5260#issuecomment-7372859868)

On upstream `4df8c23afc`, the checked pointer cast recovers the complete
stored word through the admitted address equality. The selected
declaration and read point survive, and the immediately recorded
complete store supplies the pointer's provenance and bounds. The written
and saved proofs in both mask orders each had eight stable fact checks,
eight matching round trips, and three passing checked expansions. The
original handoff verifies after explicit expansion, and the checked-only
fixture passes. Missing alias and alignment premises still refuse.
[Complete stored-word replay](https://github.com/clicklang/click/pull/5294)

The original empty-arm proof in `do_while_rebinds_exit_resources.md` still
reported `old(*<pointer A>)` on upstream `4aa374b37b`. Its trace identifies
the address as the declaration `p` at `statement(0).statement(0).entry`.
The fixture with a step in each arm verified. Its fact-stability audit found
zero differences in 26 checks. Its raise/lower audit recorded a different
loadable-range spelling and an unraised pointer in an algebraic model.
[Do-while entry-read diagnostic](https://github.com/clicklang/click/pull/5244)


On upstream `9a655ea192`, the selected-mask fixture reproduced 14 of 15
round trips, up from nine on `b2dc2b3a75`, with zero fact-stability
differences in 62 lowerings. The raiser reads the bitwise operands at their
written width and keeps the unsigned address expression. The remaining
goal comes from `equality_rewrite::rebuild_goal_machine_comparison`.
Its raw `address(target) | 0u64` lowers to `address(target)` in
`spec::shared_machine::bitwise::binary`. Negated and mirrored AND, OR and
XOR comparisons each matched 27 of 27 round trips, had zero differences
in 20 lowerings and passed all 15 checked expansion sites.
[Selected-mask rewrite](https://github.com/clicklang/click/pull/5191) ·
[Packed address comparisons](https://github.com/clicklang/click/pull/5208)

At the same revision the stale-match proof still had seven differences in
819 lowerings. The wrong-copied-parent proof had eight in 462, with two
tracked refusals. The indexed `keep_masked_condition.contract` had zero
differences in 3,511 lowerings and one unexpected tactic budget exhaustion.
The authority proof at `authority_pool_control_two_members.md:352:6`
reached the 30-second containment limit in ordinary and shadow verification.

On upstream `59f60a7d55`, after conditional Integer equality began using
the checked alpha-equivalence comparison, the stale-match fixture had zero
fact-stability differences in 819 lowerings. The wrong-copied-parent fixture
had zero in 464 and the same two tracked refusals. Ten of the stale-match
fixture's 36 round trips still differed. The selected-mask fixture matched
14 of 15 round trips. The original and saved pointer casts each proved,
with eight matching lowerings, eight matching round trips and three passing
expansion sites each.
[Conditional equality](https://github.com/clicklang/click/pull/5210)

An optimized audit on `59f60a7d55` held out
`authority_pool_control_two_members.md` after its pipeline proof reached
the 30-second containment limit with and without shadow lowering. The
remaining 6,542 containers recorded zero differences in 1,345,207
lowerings, 15,416 tracked refusals and 84 unexpected proof-container
outcomes. The same containers had 10,002 failing round trips in 166,758
checks. The omitted authority fixture was restored at the same Git blob.
These counts cover the lowerings and facts those proofs reached.

On optimized upstream `98715235c1`, the authority fixture verified all
four proofs. The selected `pipeline` claim at line 353 verified in ordinary
and shadow modes within the 30-second bound. The whole fixture had zero
fact-stability differences in 6,311 lowerings, and all 115 checked expansion
sites passed. The separate raise/lower run found 14 differences and two
unraised facts in 856 checks. The two unraised containment facts have
population authority as their child. `ResourceSubject` needs an authority
descriptor before `synthesize_surface_resource_subject` can raise them.
[Retained call footprints](https://github.com/clicklang/click/pull/5302)

On upstream `9966978eda`, the handoff and saved-point pointer casts proved
in both mask orders. Each had zero differences in eight lowerings, eight
matching round trips and three passing expansion sites. Omitting the alias
or alignment premise still refused the handoff. The updated indexed proof
`keep_masked_condition.contract` completed with zero differences in 4,313
lowerings. Four of its 126 distinct round trips differed. A smaller
comparison over an Int32 conditional with a cell read in the guard raised
without its Integer observations and lowered to `IntegerLessEqual`. Both
the explicit and bare comparisons proved with zero differences in five
lowerings. Only the bare form matched all eight round trips.
[Indexed proof](https://github.com/clicklang/click/pull/5220) ·
[Combined revision](https://github.com/clicklang/click/pull/5223)

At that revision, all eight marked-linked-list proofs verified. In
`list_count_live.contract`, 261 lowerings had zero fact-stability differences
and five tracked refusals. Two of 15 round trips differed on the packed
`node->word` pointer cast and its enclosing conjunction. A smaller proof
with a single store to a different parameter reproduced the distinction.
A current cast after the store proved with zero differences in five lowerings,
but its raiser moved the entire cast to function entry. Seven of eight
round trips matched. Explicitly selecting entry gave eight of eight. With a
mark between two stores, the cast at the mark also proved with five matching
lowerings. Raising it at entry changed one of its eight round trips.

A smaller successful proof still distinguishes reading through
`identity(Cell::At(p))` from reading through `p`. Its unsigned goal
`(load<uint64>(identity(Cell::At(p))) & 1u64) <= 1u64` has no alias
premise. One of its two lowerings and one of its eight round trips differ.
The direct read proves the same bound with two matching lowerings and
eight matching round trips.

The Step 25 preparation run pinned upstream
`2d6faa140deed069adced32eed570ee7184e0023`. From the repository root,
`scripts/audit.sh fact-stability` and `scripts/audit.sh raise-lower` each
selected 6,536 regular proof containers. Both reached the final `step()` in
`pipeline` in `mdtests/authority_pool_control_two_members.md`.
The regular fact-stability command exited 0 and recorded 83 failing of
1,431,075 checked, with 81 unexpected outcomes. The regular raise/lower
command exited 0 and recorded 11,964 failing of 171,349 checked, with 81
unexpected outcomes. The regular streams emitted 83 fact-stability differences
in 8 files and 19,493 fact-free refusals. The raise/lower stream contained
11,964 distinct failing facts in 171,349 checked, including 4,643 unraised.
[Pipeline reproduction and sampled calls][step25-pool]

A separate worktree at the same pin held out just that fixture.
The 6,535-container fact-stability run exited 0 with 83 differences in
1,425,319 checked lowerings, 19,481 fact-free refusals and 80 unexpected
verification outcomes. All differences occur at `checked proof proposition`.
Fifteen records in two files retain different observation identities for
equal underlying words. The other 68 in six files depend on the historical
packed word recovered through a pointer alias. The numeric mask, explicit
pointer cast and call-result observation each have separate reproductions.
[Numeric read and checked alias rewrite][step25-mask] ·
[Explicit cast][step25-pointer] · [Observation identity][step25-word]

On upstream `64afa99389`, the numeric mask reproduction recorded zero
differences in 19 lowerings. The explicit pointer cast recorded zero in
eight lowerings and matched all eight round trips. The call-result
observation still differed in its single lowering. All four audit commands
exited 0 and reported zero unexpected outcomes. The augmented flip-chain
proof now transports the parent-word read through its checked alias in all
four branches. The complete sidecar verified and recorded zero differences
in 6,756 lowerings. Across all eight original files, only the two observation
fixtures still emitted differences, seven and eight respectively. Four other
fixtures refused verification before finishing their proofs. The recorded-word
rewrite also verified on this revision.
[Explicit pointer cast](https://github.com/clicklang/click/pull/5189) ·
[Flip-chain proof](https://github.com/clicklang/click/pull/5194) ·
[Exact rewrite](https://github.com/clicklang/click/pull/5191)

The 6,535-container raise/lower run also exited 0. It recorded 11,963 distinct
failing facts of 170,475 checked, with 6,537 differing round trips,
4,639 unraised, 571 unlowered and 228 polarity-equivalent. Another 159,496
facts had a matching round trip. A fact can appear in more than one outcome
across steps. No fact appeared only without a fixed state. Both audits listed
the same 80 unexpected containers.

Of the 80 unexpected outcomes, 74 were proof refusals. The other six were
expected refusals with a checked-only Markdown fence. Direct checked-only
verification reproduced each refusal. The lowering audit ran those proofs
with search enabled. [Audit-mode regression](https://github.com/clicklang/click/pull/5180)

[step25-pool]: https://github.com/clicklang/click/pull/5162#issuecomment-7359980105
[step25-mask]: https://github.com/clicklang/click/pull/5176
[step25-pointer]: https://github.com/clicklang/click/pull/5161#issuecomment-7359863062
[step25-word]: https://github.com/clicklang/click/pull/5158#issuecomment-7359152332

On upstream `b9d0897597`, comparison of return values for memory
resolution borrows the retained integer, floating and pointer carriers.
Float32 and Float64 compare the selected aliased bits. A different float
format or a non-floating carrier refuses before producing a native value.
Pointer equality still checks provenance and bounds. The focused preflight
passed 1,966 cases, including 1,940 scaling checks. Both low-word
expansion controls also passed. The private regression
`compound_float_outcomes_still_require_written_graph_operands` at
`434a590e41` verifies equality for the same retained root without export
and refusal for distinct compound negations with no assumptions. The
latter comparison emits four floating exports at each precision and fills
both argument caches. The trace also reaches the written graph key. The
aliased-read and cross-domain refusal controls passed on the same head.
[Retained return-value resolution](https://github.com/clicklang/click/pull/5299)

On upstream `099598f9f3`, resource ranges construct the start and end
pointers from their retained bounds. The loadability certificate reads the
cited width through its retained operand and checks both product orders.
The endpoint, coverage and refusal preflight passed 1,982 cases, including
1,940 deterministic scaling checks, and both low-word expansion controls
passed. Exact compound fact lookup and symbolic footprint registration still
reach the storage and graph interfaces described below.
[Retained range endpoints and widths](https://github.com/clicklang/click/pull/5305)

On upstream `5bb3dcedd9`, Surface raising of a mixed machine-call
match reads the retained argument slot. The call keeps its argument order,
the Integer sibling's sort, and the signed or unsigned 128-bit match
carrier. The matching regression compares the complete written call and
checks that both the selected machine result and native call cache stay
cold. This leaves the compound certificate comparator as a separate caller.
[Retained mixed-call match raising](https://github.com/clicklang/click/pull/5307)

On upstream `25f6ad2add`, the same Surface reader also raises mixed
calls whose result width is unknown. It borrows the selected argument
slot, keeps the Integer and 128-bit match arguments in order, and delays
native output until explicitly requested. The array-slot regression
checks the original read point and cell in both insertion orders.
[Unsized mixed-call raising](https://github.com/clicklang/click/pull/5309)

On upstream `7e15f2371d`, Surface evaluates closed words directly from
the retained operands and visits shared subexpressions once per query.
Signed sum and difference cancellation keep the selected read version,
the written operand order, and the existing refusal rules. The exact
published head passed 1,981 focused tests, including 1,942 scaling
checks, both low-word checked expansions, and the full merge queue.
[Retained closed-word and signed-sum normalization](https://github.com/clicklang/click/pull/5310)

On upstream `f5a0981c0c`, memory history, fact reasoning, resource
diagnostics and predicate arrays name reads at their producing points.
The memory-reader sites select the recorded cell version or use the exact
point on an index miss. The proof trace still accepts the written pointer
read adapter and has the remaining production use of `for_legacy_read`.
[Reads named at their producing points](https://github.com/clicklang/click/pull/5316)

On upstream `1668062402`, mixed-call certification borrows selected
retained match slots. The bidirectional comparison checks both width
modes and both signed and unsigned 128-bit match carriers. A changed
binder is refused while the machine result, match arm and complete call
outputs stay cold.
[Retained match certification](https://github.com/clicklang/click/pull/5318)

On upstream `11e716ac60`, Surface normalization reads the retained
carrier and ordered operands for UInt32, Int64 and UInt64 operations and
raw comparisons. The selected machine or Integer guard survives
conditional raising. The signed-interval planner checks the relation
before requesting its written operands. The exact published head passed
2,153 focused tests, including 1,942 scaling checks and both low-word
replays. Four production controls had zero differences across 22
fact-stability checks, 32 matching round trips and 14 successful checked
expansions. The indexed claim had zero differences across 4,322
fact-stability checks and retained its three existing differing round trips.
[Retained Surface comparison normalization and raising](https://github.com/clicklang/click/pull/5320)

On upstream `a3ca6154a2`, the certificate comparison reads Float32 and
Float64 arguments at their selected point, cell and load kind. A slot
paired with mathematical Integer refuses before requesting its native
output in either order. The published head passed 2,046 focused tests,
including all 1,942 scaling checks and both low-word replays.
[Retained floating certificate arguments](https://github.com/clicklang/click/pull/5335)

On upstream `d633f37b31`, two atomic reads compare by their selected
touch-index versions. The complete-word pointer-cast fixture preserves its
pointer-typed cell across the intervening store and states the required
separation. All Markdown shards passed for that merge. The production
audit on descendant `7a05c0f3f3` matched all 17 fact-stability checks,
all 11 round trips and seven checked expansions for that fixture. The
selected-read fixture matched all eight fact-stability checks and round
trips and all three checked expansions. The alias fixture passed checked-only
verification. The prior fixture without separation refuses at the cast
equality after the store to `out[0]`. Its audit reports that refusal as
one unexpected proof, with zero differences in 82 fact checks.
[Touch-index versions and the complete-word cast](https://github.com/clicklang/click/pull/5323)

On upstream `974b4108bf`, machine match syntax compares the retained
scrutinees before inspecting the arm declarations. The certificate slot
comparison uses that same matcher.
[Retained match scrutinee comparison](https://github.com/clicklang/click/pull/5339)

On upstream `f94b7f5f5e`, Rust Boolean value conversion uses the retained
expression result for its zero test. A match keeps its selected scrutinee
and written arms, and a narrow comparison still uses its written width.
[Retained Rust Boolean evaluation](https://github.com/clicklang/click/pull/5342)

On upstream `6bd06ffbae`, substitution reserves bound variables by walking
retained machine call slots. Nested matches contribute their declarations
and folds contribute both binders. Some mixed and fallback slots still
use their written payloads.
[Retained call binder lookup](https://github.com/clicklang/click/pull/5344)

On upstream `8c19406607`, `evaluate_specification_slice_data` reads the
thin address from the retained slice. A conditional count stays attached
to its selected producer without generating a native count. The focused
gate passed 1,956 cases, including 1,942 scaling checks and both low-word
checked expansions. Three production fixtures matched all 128 fact-stability
checks and all 24 round trips. Their seven checked expansions passed.
[Retained specification slice data](https://github.com/clicklang/click/pull/5347)

On upstream `426064bea9`, typed Surface `exact(place)` and its syntax
form share the exact-read lowering helper. It preserves the selected
point, pointer and cell type, including the loop-entry selector. A
recorded region allocation carries its declared type. The merged
revision passed the required queue checks.
[Typed exact reads and region allocations](https://github.com/clicklang/click/pull/5349)

On upstream `a6a856603b`, standalone aggregate proof inputs keep the
pointer fields at a point recorded before synthetic input storage exists.
Contract refinement starts from a shared recorded point on `10ef834cc1`,
so both sides name the same entry read. Both revisions passed the required
merge queue.
[Aggregate proof inputs](https://github.com/clicklang/click/pull/5333),
[contract refinement entry reads](https://github.com/clicklang/click/pull/5350)

On upstream `943cedbbc1`, signed and unsigned address indices retain an
unsized pure call's selected arguments through scaling. The selected read
point and cell remain attached to the index. Cast proof selection accepts
the same retained call by comparing its written argument slots. The
required queue passed on that revision.
[Retained scaled pure-call indices](https://github.com/clicklang/click/pull/5345)

On upstream `85a000768d`, wide read-value checks compare their touch-index
versions and read any stored value from the version's store. The bounded
cell walk is removed. The required merge queue passed. The production
audit on descendant `c592a11a77` used the same three fixture digests as
the earlier comparison. The complete-word and selected-read proofs
verified with zero differences in 17 and eight fact checks respectively,
11 and eight matching round trips, and seven and three successful
checked expansions. The checked-only alias fixture also verified.
The original without separation still refuses after the store to
`out[0]`, with zero differences in 82 fact checks and one unexpected
proof outcome recorded by the audit.
[Touch-index versions for wide read values](https://github.com/clicklang/click/pull/5351)

On upstream `7a71b59a29`, directed machine rewriting reads the retained
match scrutinee and arm declarations in written order. Checked numeric
carrier collection reads a constructor's retained fields before reducing
the selected arm. The merged revision passed the required queue checks.
[Retained match fields in checked rewriting](https://github.com/clicklang/click/pull/5354)

On upstream `9b4ecc49ac`, a typed field selection over `old`, `at`,
`exact`, or `result` lowers through the same state-field reader as its
syntax form. The field keeps the selected base and state. Fields of a
region's result and parameter use the recorded execution access path.
On upstream `375b9802dc`, typed elaboration and syntax lowering share
that resolver for record results and by-value parameters. Aggregate
results are read at the producing region's exit. Both revisions passed
the required queue checks.
[Typed Surface state-field reads](https://github.com/clicklang/click/pull/5355)
[Typed region-record reads](https://github.com/clicklang/click/pull/5359)

On upstream `6a293622cd`, Surface reads retained struct displacements
and compares retained symbolic range starts. A symbolic cell offset
keeps its selected point, address and load kind when field spelling
is unavailable. The tested head passed 1,953 focused cases, the
additional scaling check, both low-word replays and the merge queue.
[Retained displacements in loadable-range raising](https://github.com/clicklang/click/pull/5361)

On upstream `526ad2e9bd`, pure-call proof source matching and directed
rewriting compare retained named slots in order. A recorded machine
observation keeps its selected call and read source. On `bafa002cfe`,
read-over-write proof selection takes the stored slice's count at the
load's point and cell. Compound counts keep their conditional guard,
arm order and written cast, including when an earlier pointer view has
filled the native cache. Both changes passed their merge groups.
[Pure-call proof matching](https://github.com/clicklang/click/pull/5363)
[Stored slice count proof selection](https://github.com/clicklang/click/pull/5362)

On upstream `d5212a5270`, directed matching also accepts a captured mixed
machine application and its typed call form. It preserves the call name,
arity and ordered slot identity, including an Integer slot and a machine
match. Reordering the slots or changing the Integer value still refuses.
[Mixed machine call matching](https://github.com/clicklang/click/pull/5364)

On upstream `cd7565b07a`, fold accumulator scope can inspect a shared
cast or conditional directly in a machine comparison. It keeps the
existing scope rule for composite carriers without requesting the
written operand. The remaining machine operand shapes still use the
written scan in `proposition_mentions_integer_variable`.
[Retained fold guard scope](https://github.com/clicklang/click/pull/5365)

On upstream `3d7e7fd278`, a fresh state has a starting path for exact
read names. An unplaced pointer observation can retain its declaration
when raised. This merge passed the required queue. The symbolic offset
constructor and retained-read name fingerprint are separate interfaces.
[Point-named reads in fresh states](https://github.com/clicklang/click/pull/5368)

On upstream `c268530c4d`, the shared evaluator uses retained lvalue
reads for ordinary typed Bool, 32-bit and 64-bit integer, and Float32
and Float64 loads. Recorded access checks and qualifiers stay attached
to the read. The stored match producer stays available in numeric
mode, and complete-word mode keeps the pointer-integer representation.
The verified queue passed on this revision.
[Retained typed scalar load results](https://github.com/clicklang/click/pull/5369)

On upstream `ae56eac1e7`, closed named-range raising selects its start
using the numeric displacement and raises the original arithmetic at both
endpoints. Relowering keeps the scaled address and exclusive end. The
shifted-view proof matched 171 fact-stability checks and five checked
expansions. Its baseline three Integer-observation round-trip differences
and extra-byte refusal are unchanged. The required merge group passed.
[Retained closed-range displacement raising](https://github.com/clicklang/click/pull/5370)

On upstream `c45c20fcd1`, exact Boolean call arguments preserve their
retained carrier and selected read. Directed matching uses stored mixed
slots, and typed calls compare retained Boolean and floating identities.
On `ca4472e67f`, program equality keeps the selected match in its
same-carrier 32-bit branch fact. The existing signed and unsigned
comparisons and the deep conditional stack regression passed the queue.
[Retained mixed argument matching](https://github.com/clicklang/click/pull/5371)
[Retained match program equality](https://github.com/clicklang/click/pull/5372)

On upstream `ddf05f8529`, proof index canonicalization keeps typed
machine calls with canonicalized retained arguments and keeps mixed calls
with their exact argument slots. Its regression checks both producers and
the cold mixed-call cache. The evaluator's separate offset adapter still
selects scalar reads from a written 32-bit index.
[Retained pointer index call canonicalization](https://github.com/clicklang/click/pull/5373)

On upstream `80d9800ea7`, C member offsets and subobject unary
operations elaborate to typed Surface forms. Lowering uses the same
member offset and subobject rules as Syntax, including the resolved byte
offset and the native pointer operand. The required merge group passed.
[Typed C member and subobject elaboration](https://github.com/clicklang/click/pull/5375)

On upstream `c7b1d449b1`, written machine-match comparison reads the
retained scrutinee and processes each arm's variant, declarations and
body in order. The early-arm regression compares the deterministic cost
with two and 256 declarations in a later arm. The queue passed.
[Retained machine match written order](https://github.com/clicklang/click/pull/5376)

On upstream `dd8c04da92`, finite membership borrows ordered algebraic
operands and compatible non-null wide pointers with their full counts.
The wide-pointer theorem verified with two matching fact-stability
checks, one matching round trip and one checked expansion. The typed
element mismatch still refused, and the required merge group passed.
[Retained algebraic and wide-pointer membership](https://github.com/clicklang/click/pull/5377)

On upstream `a04f704a9e`, load access-width lookup uses one address-keyed
table. `load_term_access_width` still reads existing per-state observations
when the recorded address width is absent.
[Address-keyed load access widths](https://github.com/clicklang/click/pull/5379)

On upstream `f3f43b4b02`, typed call proof keys borrow the selected
scalar slot, including floating matches and complete pointer-integer
descriptors. The Float32 slot regression keeps both the selected word
and the complete call cold. The required merge groups passed.
[Selected scalar slots in typed call proof keys](https://github.com/clicklang/click/pull/5381)

On upstream `94f3980e71`, machine-match diagnostics visit retained arm
bodies in display order. Source spelling requests the declarations of
the current arm, preserving binder names and tuple projections. The
bounded renderer keeps the output cache cold with equal work for two
and 256 declarations per arm. The required merge group passed.
[Retained machine match diagnostic arms](https://github.com/clicklang/click/pull/5383)

On upstream `b12ff7182c`, an unannotated native Surface let declares
its binder at the type of its value while elaborating the body. The
lowered let retains its written annotation field. The required merge
group passed.
[Value-typed native let binders](https://github.com/clicklang/click/pull/5385)

On upstream `ad5a89e2fc`, inline array fields decay through their retained
pointer operand. A selected read keeps its point and cell when the
pointer is retyped, and the pointer retains its qualifiers. The
Boolean-cast range helper reads the pointer type directly. The required
merge group passed.
[Retained inline array decay](https://github.com/clicklang/click/pull/5386)

On upstream `d13bf63096`, Step 20 keeps wide machine match operands
retained during checked comparison rewriting. On `dc4d1f0c53`, Surface
elaborates a resource witness body under the declared binder type. Both
published heads passed their required merge groups.
[Wide match rewriting](https://github.com/clicklang/click/pull/5388),
[Typed witness elaboration](https://github.com/clicklang/click/pull/5389)

On upstream `26bb3d51f9`, the external condition-transport fixtures
build comparisons from retained variables and literals. The disjoint
store still transports between two distinct read observations. The C++
reference fixture builds its owned range from retained Int32 endpoints
at the original four-byte element width. The four default integration
tests, the locked C++ reference test, the all-targets check and the
required merge group passed.
[Retained public fixtures](https://github.com/clicklang/click/pull/5393)

On upstream `8afc76111f`, candidate collection reads retained floating
match arms in written order and keeps each load's point and kind through
nested conversions. On `8ce641995f`, Surface elaborates an `at(...)` local
using its declaration type at the recorded point. The required merge
groups passed for both changes.
[Float match read points](https://github.com/clicklang/click/pull/5394),
[Recorded local types](https://github.com/clicklang/click/pull/5395)

On upstream `ea256095bd`, the proof source matcher reads retained mixed
call arguments in order. Its identity key preserves constructor payloads,
pointer descriptors and an array's selected state. The required merge
group passed. [Mixed-call proof identities](https://github.com/clicklang/click/pull/5398)

On upstream `be7ee45128`, specification resource-count arithmetic borrows
the selected entry operand. It keeps signed identities and overflow
guards, and preserves distinct read versions. Both positive count
fixtures verified with zero differences across 1,138 fact-stability
checks and all six checked expansion sites passing. The missing authority,
missing bound and wrong total controls refused. The required merge group
passed. [Retained resource-count operands](https://github.com/clicklang/click/pull/5399)

On upstream `05fa36f684`, named reads use their exact version key. The
read and equality paths removed unversioned width fallbacks, and Surface
naming can use the point carried by the selected read. The required merge
group passed. The separate address-keyed load access widths still have
production callers. [Version-keyed reads](https://github.com/clicklang/click/pull/5374)

On upstream `cbddecccca`, compound assignment reads the lvalue, computes
its update and passes the retained result to the local store. Its
symbolic match regression checks the stored producer. The required merge
group passed. [Retained compound assignment](https://github.com/clicklang/click/pull/5401)

On upstream `16528c2474`, the nightly post-call refusal fixture checks
the exact recorded effect point in the diagnostic. Both the earlier
and revised fixture refused on the pinned `61cd0f8316` executable and
printed `at(statement(0).effect, p[0]) == 0`. Each recorded zero
differences in 1,025 fact-stability checks. The required merge group
passed. [Recorded post-call refusal](https://github.com/clicklang/click/pull/5400)

On upstream `5e9400047a`, two Rust box proofs omit the explicit
read and rewrite steps for the boxed value just stored. The required
merge group passed. With the pinned `dd8c04da92` executable and locked
captures, the original and revised sidecars each verified all sixteen
selected proofs. Fact-stability found zero differences across 191
original and 181 revised lowerings. The same fourteen round-trip
failure keys occurred in both runs.
[Rust box proof fixtures](https://github.com/clicklang/click/pull/5402)

On upstream `79ba7e0258`, four entry and indexed-write read paths
construct points at the selected node's recorded state directly.
Materialized states still retain their distinct view. The required
merge group passed.
[Recorded-state read points](https://github.com/clicklang/click/pull/5403)

On upstream `8777b8881e`, Surface types an indexed array field in a
by-value aggregate and uses the existing entry-projection and current-read
rules. On `1373c324a5`, Step 20 rewrites Int32 and UInt32 match
comparisons from retained operands. Known constructors select a typed
arm, and symbolic constructors keep the written arms. Both required
merge groups passed.
[Typed aggregate array fields](https://github.com/clicklang/click/pull/5404),
[Retained 32-bit match operands](https://github.com/clicklang/click/pull/5405)

On upstream `2f558dce39`, the changed-link refusal fixture cites the
separation of the saved pointer fields and the intervening store and
call. On the pinned `26fd353805` executable, the original proof stops
at `p->right == 0`. The revised proof reaches the intended refusal of
`q->left == p`. Fact-stability found zero differences in 99 original
and 144 revised lowerings. The required merge group passed.
[Changed-link refusal](https://github.com/clicklang/click/pull/5407)

On upstream `33ecf19053`, declarations-only elaboration reads the
declared type of a returned Rust slice at the selected point. The
verified change includes the positive read and the false read and
postcondition controls. The required merge group passed. On the
pre-change `26fd353805` executable, the revised positive fixture
verifies all eight proofs with zero fact-stability differences across
22 checks. One of its 53 facts fails to round-trip. The false
postcondition reproduces the pre-change debug refinement assertion.
[Returned-slice point typing](https://github.com/clicklang/click/pull/5410)

On upstream `bd036314a6`, the read migration design records how a
verification session will own the path graph and how replay will restore
it. On `79e2a6da8c`, Step 20 keeps the remaining machine match comparison
operands retained. Int64 equality uses the selected unsigned-order
premises, and an integer-address arm keeps the written null comparison's
offset rule. Both required merge groups passed.
[Read path-graph design](https://github.com/clicklang/click/pull/5409),
[Retained match comparison operands](https://github.com/clicklang/click/pull/5412)

On upstream `d0a0528487`, the trace regression checks the typed array
reference after a rewrite. On the pinned `26fd353805` executable, the
ordinary refusal prints `tag(q) == 1` and the checked trace names
`array-ref<int32>(ptr<int32*>(q))`. Neither report includes a memory
state label. The required merge group passed.
[Array read trace expectation](https://github.com/clicklang/click/pull/5406)

On upstream `04a3a7690c`, the remaining selected-version constructors
build points at the recorded node. The anchor index still carries
materialized entry views for the existing refusal check. Before the
change, the pinned `26fd353805` executable verifies both signed-object
read proofs, with zero differences in eight fact-stability checks,
twelve matching round trips and two checked expansions. The required
merge group passed.
[Selected-version read points](https://github.com/clicklang/click/pull/5414)

On upstream `b2e0b39d6e`, Step 20 can replace a selected comparison
read through a retained machine match arm. The replacement keeps an
untouched sibling's point and cell, preserves the written symbolic
arms and applies the existing scope check. The required merge group
passed. [Selected reads through retained matches](https://github.com/clicklang/click/pull/5415)

On upstream `0227e396fa`, the byte-view refusal fixture checks that
the diagnostic names the recorded copy effect. Both fixture versions
refuse the same `char` read on the pinned `26fd353805` executable.
Each recorded zero differences across 245 fact-stability checks.
The required merge group passed.
[Recorded byte-view refusal](https://github.com/clicklang/click/pull/5416)

On upstream `8ba3cf7b19`, recorded Boolean and algebraic declarations
and call results are named from retained operands. The diagnostic
printers keep compact non-Boolean reads cold, while retaining the raw
Boolean spelling and the selected read point. The exact published
head passed all 1,968 focused cases, including 1,932 active scaling
tests. Its earlier production control found zero fact differences in
90 checks, passed all eleven checked expansion sites and reproduced
both intended refusals. The same twelve round-trip misses remained.
The required merge group passed.
[Recorded Boolean and algebraic names](https://github.com/clicklang/click/pull/5411)

On upstream `2f9842cc5c`, read producers record the access width by
selected read, pointer and load kind. The lookup uses the address-keyed
table when the point does not select a recorded read. Memory-named touch
queries still use that fallback. Thread B owns selecting the read at
those callers and deleting the address-keyed table. The required merge
group passed.
[Access widths for selected reads](https://github.com/clicklang/click/pull/5420)

On upstream `62287f09bf`, Step 20 retains a simple written Int32
comparison through a machine match. Its rewrite memo distinguishes
written preservation from ordinary reduction. Exact source replacement
takes precedence over arm rewriting. The required merge group passed.
[Written match comparisons](https://github.com/clicklang/click/pull/5421)

On upstream `0aaea74ded`, the proof fixtures repair framing after the
retired history walk. Four revised files verified six proofs on the
pinned optimized `dd8c04da92` executable. All four original files
refused. The audit observed zero fact differences in 2,290 original
and 1,410 revised checks. The different proof coverage produced 9/166
original and 23/419 revised round-trip misses. The required merge
group passed.
[Nightly framing fixtures](https://github.com/clicklang/click/pull/5418)

On upstream `5d59fbc1b8`, the verification session owns program-point
nodes. The migration adds the owning table and changes node creation,
with the read accessors and version selection preserved. The required
merge group passed.
[Session ownership of program-point nodes](https://github.com/clicklang/click/pull/5424)

On upstream `13d945aadc`, Step 20 retains the exact application when
widening a descriptor-only machine call. The selected UInt16 argument
keeps its point and cell, and integer checking uses the application's
semantic identity. The required merge group passed.
[Descriptor-only call widening](https://github.com/clicklang/click/pull/5428)

On upstream `e710438d08`, both diagnostic printers traverse retained
pointer offsets. They preserve the selected declaration, read point,
and written index width without requesting the whole offset. The
published head passed all 1,941 focused cases, including 1,933 active
scaling tests, and both low-word replay checks. The ordinary workflow
and the required merge group passed.
[Retained offset diagnostics](https://github.com/clicklang/click/pull/5429)

On upstream `63b5468a06`, abstract-sized reads use their object's
recorded extent to select a version. Freeing an object preserves the
versions of other objects, and a consuming call leaves the freed
object out of its caller-visible writes. The required merge group
passed. Before the change, the fresh-cell regression refused
`replace.ensures_0` on pinned `26fd353805` with zero fact differences
in 275 checks and one unexpected proof outcome.
[Read versions across abstract loads and frees](https://github.com/clicklang/click/pull/5430)

On upstream `d560645173`, read raising follows the read's version
point through its recorded state. A refusal identifies the missing
point name, missing state or different selected version. The old
memory-name fallback and its load projection helper are deleted.
The required merge group passed.
[Point-read raising and refusal explanations](https://github.com/clicklang/click/pull/5427)

On upstream `756543bf66`, a resource argument read through a model
pointer uses the point shared by both live branches at their join.
The restored interface resource regression and the required merge group passed.
[Model-pointer resource argument](https://github.com/clicklang/click/pull/5439)

On upstream `af9f90a60a`, Surface inspects the retained comparison format,
relation and operands before selecting an arithmetic claim. The signed
and unsigned production controls agreed on all 1,471 fact checks, passed
11 checked expansions and preserved both missing-premise refusals. The
round-trip comparison reproduced the same cast-spelling difference in
`signed_pair_compound.ensures_0`. Ordinary CI and the required merge group
passed. [Retained arithmetic claim admission](https://github.com/clicklang/click/pull/5451)

On upstream `e3097371ce`, generic theorem and predicate type inference
reads the retained binding and pointer class. Pure-function unfolding uses
the same retained type collection. Conflicting argument inference still
refuses. The production fixtures agreed on all 58 fact-stability checks
and passed all 23 checked expansions. The prior round-trip outcomes were
reproduced. Ordinary CI and the required merge group passed.
[Retained Surface proof type inference](https://github.com/clicklang/click/pull/5470)

On upstream `d266f83b53`, read access-width selection uses the named
read, address and load kind. Memory resolution uses the two selected
read widths for pairwise transport. The separate address-keyed table
and its write helper were removed. The required merge group passed.
[Selected read access widths](https://github.com/clicklang/click/pull/5463)

On upstream `46bf7ffac1`, retained resource segment bounds zero-extend
UInt32 operands when constructing the wide range. Signed Int32 and Int64
bounds keep their sign extension. The direct UInt32 segment-end fixture
and the required merge group passed.
[Retained UInt32 segment bound](https://github.com/clicklang/click/pull/5474)

On upstream `e7e9db8bd3`, Step 20 checks signed and unsigned 64-bit
literal-match truth against retained operands. The exact graph and bound
checks use the original match producer. The required merge group passed.
[Retained wide match truth](https://github.com/clicklang/click/pull/5476)

On upstream `866c147395`, raising a pure proof's facts and goals uses
its proof-local binder names alongside the theorem parameters. Retained
algebraic match payloads also contribute their local names. The required
merge group passed.
[Pure proof binder names](https://github.com/clicklang/click/pull/5480)

On upstream `029c48f736`, execution theorem facts raise the selected
callback return using the `result` binder. The round-trip regression
checks that `result == x` lowers back to the same fact after the
callback step. The required merge group passed.
[Execution theorem result names](https://github.com/clicklang/click/pull/5484)

On upstream `65c58b6573`, Step 20 retains opaque algebraic scrutinees
in switch guards and condition decisions. The opaque switch regression
and required merge group passed.
[Retained opaque switch scrutinees](https://github.com/clicklang/click/pull/5486)

On upstream `63ac5fbd7d`, Surface raises Boolean field reads through
the selected observation point and preserves the written field
expression. The production fixture agreed on all four fact-stability
checks, round-tripped all ten raised expressions, and passed checked
expansion. A wrong-type byte write still refused. Ordinary CI and the
required merge group passed.
[Selected Boolean field reads](https://github.com/clicklang/click/pull/5490)

On upstream `d5f48473ee`, Step 20 checks typed heap extents with
the retained UInt32 or UInt64 byte operand. Exact lower-bound facts
keep the literal and match through admission and lookup. The required
merge group passed.
[Retained typed heap extents](https://github.com/clicklang/click/pull/5492)

On upstream `055271a04a`, variable collection, substitution and
alpha keys treat a point-named read as an address and a point.
Freshness still uses the recorded ceiling of its state. The required
merge group passed. Non-machine stored inputs in the bound-identity
collector still request the written program value.
[Point-named reads in term walkers](https://github.com/clicklang/click/pull/5489)

On upstream `818229dacd`, Surface raises signed arithmetic
comparisons as Integer observations when that spelling preserves their
lowered operand order. The pre-change audit on the entry read-range
head reproduced the old cast spelling in the signed-addition fixture.
The required merge group passed.
[Signed arithmetic observation spelling](https://github.com/clicklang/click/pull/5493)

On upstream `0021630565`, Step 17 imports a boxed word argument
in a mixed machine call through its retained producer. Nested argument
order, the result format and unsized slots stay intact, and explicit
output preserves the boxed argument. The required merge group passed.
[Retained boxed word call arguments](https://github.com/clicklang/click/pull/5500)

On upstream `e1565b35c8`, diagnostic rendering builds a recorded
state's naming tables when a rendered term first reads that state.
The merged scaling regression checks that reading one state leaves
unrelated tables unbuilt. The required merge group passed.
[Lazy recorded-state naming](https://github.com/clicklang/click/pull/5497)

On upstream `63fdc2ac37`, address terms are interned with their
memory arena so that concurrent verification sessions use their own
cached Integer observations. The required merge group passed. The
before-change executable reproduced one cold expansion claim failure
in the address-mask fixture with all 62 fact checks stable. On exact
upstream `c2f52e146e`, `pack.contract` verified and passed all four
checked expansion sites, with 62 stable facts. Fourteen of the 15
raise/lower checks matched, with the same recorded difference as before.
[Address terms in separate memory arenas](https://github.com/clicklang/click/pull/5498),
[Checked replay on master](https://github.com/clicklang/click/pull/5335#issuecomment-7402935852)

On upstream `59dd1997bb`, provisional entry read ranges use the
retained byte width. Both orders of the signed width product keep the
selected count. The production fixtures matched all 14 fact-stability
checks and 14 round trips and passed three checked expansions. The
uncovered copy still refused. Tracing confirmed zero written-width
requests from the changed caller across all three fixtures. Ordinary
CI and the required merge group passed.
[Provisional entry read ranges](https://github.com/clicklang/click/pull/5501)

On upstream `a15dfa00be`, pointer-load origins keep their selected
program point. Surface uses that point to spell reads and can name
observe-only predecessors through the recorded read-point map.
The required merge group passed.
[Point-named pointer-load origins](https://github.com/clicklang/click/pull/5502)

On upstream `a565ec33f2`, resource raising records audit reasons for
a missing argument, binder or memory-range spelling. The required
merge group passed.
[Resource raising audit reasons](https://github.com/clicklang/click/pull/5504)

On upstream `d01d931fc1`, Step 20 keeps machine switch guards
over algebraic reads on the retained comparison path. The exact read
can reduce to its selected constructor and payload. An unresolved read
keeps its selector and leaves written output cold. The required merge
group passed.
[Retained algebraic switch read guards](https://github.com/clicklang/click/pull/5505)

On upstream `80e9403071`, Step 18 borrows a slice count from the
complete word selected by the read point and address. Address-only
rewrites carry the already-rewritten count through to the result. The
required merge group passed.
[Retained slice counts in pointer rewrites](https://github.com/clicklang/click/pull/5503)

On upstream `55c2696c40`, an unrestricted Integer observation
contributes no domain obligation. A restricted observation still carries
its path restrictions through the existing check. The required merge
group passed.
[Unrestricted Integer observation domains](https://github.com/clicklang/click/pull/5507)

On upstream `875927c4b0`, the checked proof driver reports the
existing region-depth refusal when a nested expanded proof `if`
reaches the bound. The flat proof verified and passed 28 expansion
sites on the before-change executable. The required merge group passed.
[Checked proof branch depth](https://github.com/clicklang/click/pull/5508)

On upstream `103f060a18`, Surface raising reads the selected boxed word
producer for captured and nested mixed calls. The merged control preserves
the original argument order and variable identity and keeps machine and
call output cold. The required merge group passed.
[Selected boxed word producers](https://github.com/clicklang/click/pull/5511)

On upstream `80ad4f603a`, checked cached pointer loads carry the exact
read identity into their certified equality. The merged regression
distinguishes the original and replacement memory-only read points and
checks alias, frame, and stale-value behavior. The required merge group
passed.
[Checked identity for cached pointer reads](https://github.com/clicklang/click/pull/5512)

On upstream `db3b98ab1a`, point consumers obtain the memory seen by
that point through `ProgramPoint::seen_memory`. The accessor preserves
the existing memory selection and leaves the read point available to
raising and diagnostics. The required merge group passed.
[Point memory accessor](https://github.com/clicklang/click/pull/5437)

On upstream `c2f52e146e`, a switch guard keeps the symbolic algebraic
choice selected by a machine match. The merged controls preserve both
outcomes of an unknown guard and the default chosen by an exact signed
bound. The required merge group passed.
[Symbolic algebraic switch choices](https://github.com/clicklang/click/pull/5513)

On upstream `b1cc37c9b0`, recording an observation leaves execution at
its current program point. The merged controls distinguish observations
from actual execution steps and preserve the read versions those steps
select. The required merge group passed.
[Observation steps and program points](https://github.com/clicklang/click/pull/5515)

On upstream `0579161b74`, a parameter element can raise an index named
only at a recorded point. The merged controls preserve the selected
index in the pointer expression and in the parsed memory subject. The
required merge group passed.
[Recorded parameter element indices](https://github.com/clicklang/click/pull/5517)

On upstream `c1919d53b1`, the float transport index borrows ordered
word-call slots to find the selected Float32 or Float64 read. The merged
control checks the address key and keeps the read and call outputs cold.
The required merge group passed.
[Retained float transport slots](https://github.com/clicklang/click/pull/5518)

On upstream `216a5e259e`, declared resource subjects raise selected
machine operands directly. The named containment proof preserves the
declaration, argument order, and narrow literal spelling. Its 12
fact-stability checks, three round trips and two checked expansions
passed. Integer and algebraic declaration controls still refuse.
Ordinary CI and the required merge group passed.
[Selected resource arguments](https://github.com/clicklang/click/pull/5521)

On upstream `a1ee767993`, exact typed loads retain machine match
producers from 8-bit through 64-bit cells. The little-endian path checks
the cell's type before requesting a word. The merged controls retain
the 128-bit refusal, the selected cell, and cold machine and arm output.
The required merge group passed.
[Retained exact machine match cells](https://github.com/clicklang/click/pull/5528)

On upstream `09a9dd1b98`, an execution-proof match ends its path when
every constructor has a checked refutation. Expansion preserves each
constructor proof for checked-only replay. Reachable sibling paths
continue with their own claims. The required merge group passed.
[Checked refutation of all match constructors](https://github.com/clicklang/click/pull/5529)

On upstream `8923077255`, address substitution keeps the selected read
descriptor through a retained pointer index. The merged control checks
the access width and exact read point, including a target cell with an
earlier version. The required merge group passed.
[Retained read substitution](https://github.com/clicklang/click/pull/5524)

On upstream `3fbeaa35a3`, a 64-bit equality selects the declared type
of a read before spelling its operands. Checked replay can use the
declared unsigned place in an unsigned equality. The signed equality
control preserves its existing spelling. The required merge group passed.
[Declared unsigned read spelling](https://github.com/clicklang/click/pull/5483)

On upstream `f37891be27`, guarded conjunctions carry their capped
conjunct count on the lowering path. The merged controls retain the
64-conjunct refusal and avoid walking the preceding guard when adding
the next conjunct. The required merge group passed.
[Guarded conjunction work](https://github.com/clicklang/click/pull/5532)

On upstream `9b5f2d3078`, checked theorem application records what
bare replay would require as it consumes the written premises. The
generated certificate keeps the existing choice of bare application
or `using`. The required merge group passed.
[Checked theorem application spelling](https://github.com/clicklang/click/pull/5531)

On upstream `fd2ab65978`, `ProgramPoint::seen_memory` returns an owned
memory handle. The accessor selects the same memory, while callers no
longer borrow it from the point. The required merge group passed.
[Owned point memory accessor](https://github.com/clicklang/click/pull/5534)

On upstream `e525c16c30`, declared-scope elaboration types explicit
`program::` bindings through their program declarations and the
selected recorded point. The merged controls cover a local shadowed
by a proof binder and a local named after its live scope. The required
merge group passed.
[Recorded program binding types](https://github.com/clicklang/click/pull/5535)

On upstream `57228a54dc`, Surface normalization reads retained operands
for written reads, narrow operations and floating conversions. The
selected read version, written cast and signedness survive the existing
reductions. The production controls passed 806 fact-stability checks,
33 checked expansions, and the wrong-signedness and missing-prerequisite
refusals. Ordinary CI and the required merge group passed.
[Written and narrow normalization](https://github.com/clicklang/click/pull/5539)

Retained Boolean guard, selected conditional read and whole-predicate
replay are verified on upstream `590b4116b9`. The separate directed
rewrite matcher still takes a written source operand. Upstream
`0be137f259` also equates read versions across a call when kept ownership
covers the cell. Its negative control requires that ownership.
[Retained Boolean replay](https://github.com/clicklang/click/pull/5537),
[Kept-cell read registration](https://github.com/clicklang/click/pull/5499)

The terminal spelling control `may_hit_either.contract` passed all six
checked expansion sites and all 130 fact-stability checks on exact
upstream `c2f52e146e`. The generated guard compares `&loc[0]` and
`&loc[u]` at the selected `region(4).entry` point. The 41 round-trip
checks retain the two recorded differences.
[Terminal address spelling](https://github.com/clicklang/click/pull/5467),
[Checked replay on master](https://github.com/clicklang/click/pull/5335#issuecomment-7402935852)

Upstream `bebd66a383` records terminal branch decisions when their
splits open. Its early-return scaling control checks shared publication
at 4, 8, 16 and 32 returns.
[Terminal branch publication](https://github.com/clicklang/click/pull/5540)

Upstream `05d90407c8` raises a read of a static struct field through
its declared cell. The raiser uses a per-function address index and
keeps the existing fallback when the address has no matching declaration.
[Static field read spelling](https://github.com/clicklang/click/pull/5541)

Upstream `4b13128e48` reads a boxed mixed-call slot when collecting
binders for substitution. The checked mixed and nested controls keep the
selected argument's written output cold.
[Retained boxed slot binder lookup](https://github.com/clicklang/click/pull/5543)

Upstream `3d2ba01a22` raises the original term of a machine-integer
constructor field and the captured application of a narrow library-call
result. Upstream `77b04f8c6b` checks retained casts in signed arithmetic
claims and replays selected reads inside machine conditional arms. The
separate directed rewrite matcher still takes a written source operand.
[Constructor fields and narrow library results](https://github.com/clicklang/click/pull/5545),
[Signed arithmetic and conditional read replay](https://github.com/clicklang/click/pull/5544)

Upstream `019cf99fe8` logs derived read definitions so resource-index
checkpoint replay can reproduce them. Upstream `25b4999cbc` derives
the pointee element width of an indexed saved memory base. The separate
raising gap in `aggregate_parameter_cannot_return_a_view.md` still
needs the segment base to use the typed-load pointer route without
changing other segment spellings.
[Read-definition checkpoint replay](https://github.com/clicklang/click/pull/5546),
[Indexed saved memory bases](https://github.com/clicklang/click/pull/5547)

Upstream `dccc66b176` preserves the written pointer and constant
displacement of an offset in Integer composition.
[Written offsets in Integer composition](https://github.com/clicklang/click/pull/5548)

Upstream `4732ab205e` supplies the stored result to frontier raising
and lowering when a completed execution holds a single return path.
Throws and multiple paths still require a focused outcome.
[Retained result at the frontier](https://github.com/clicklang/click/pull/5550)

Upstream `b1df9253df` collects proof carriers through ordered word-call
slots. The read slot keeps its point, cell and load kind. The exact read
and enclosing call outputs stay cold in the regression.
[Retained word-call proof carriers](https://github.com/clicklang/click/pull/5551)

Upstream `0c8adb603a` lists only newly opened proof cases at each
checked statement. Its early-return scaling control measures the
statement-priority entries at 4, 8, 16 and 32 returns.
[Checked statement case listing](https://github.com/clicklang/click/pull/5552)

Upstream `ed77f13b86` selects the Integer observation spelling of a
signed arithmetic comparison from its kernel operand. Upstream
`8e616d47aa` raises named pointer elements through the declared
element width, including a member displacement and nested index sums.
[Signed arithmetic comparison spelling](https://github.com/clicklang/click/pull/5553),
[Named pointer element routes](https://github.com/clicklang/click/pull/5555)

Upstream `aff8caad6b` resolves read point names by the recorded point
identity. Its loop-head and arena controls preserve the selected field
read round trips after removal of the same-bytes predecessor aliases.
[Direct read point names](https://github.com/clicklang/click/pull/5559)

Upstream `57912b379f` preserves a Surface operand under
`byte_offset` when substituting proof locals. Its call-result fixture
round trips beside an introduced match binder.
[Proof-local substitution beside byte offsets](https://github.com/clicklang/click/pull/5558)

Upstream `eccb2bb0d1` admits a false closed comparison directly as
constant false for reasoning. The recorded comparison keeps its
written spelling for presentation and raising.
[Closed comparison reasoning](https://github.com/clicklang/click/pull/5562)

Upstream `59ea2040af` reads an exact retained match cell using the requested
signedness. Upstream `77fc6571fb` raises Integer and algebraic quantifiers
using their respective binder namespaces. The proof bindings introduced
after a quantifier remain a separate producer-naming boundary.
[Retained match cells](https://github.com/clicklang/click/pull/5565),
[Integer and algebraic binders](https://github.com/clicklang/click/pull/5566)

Upstream `3d35bdbb7a` passes the selected defining pointer cell and its exact
program point into Surface traces. It distinguishes that point from another
observation with equal memory. The alias and missing-separation controls
preserve 24 facts, 19 round trips and ten checked expansions.
[Defining pointer read traces](https://github.com/clicklang/click/pull/5567)

Upstream `cd71830628` selects a stored word's read version uniformly
through aliased spellings. It records tag checks during word construction
and discharges them when the word is cast to a pointer.
[Fact-stable tagged words](https://github.com/clicklang/click/pull/5506)

Upstream `20c5735847` relates scalar reads through a call when the call
keeps ownership of the exact cell. The graph proof admits equality while
the Surface and certificate callers still carry each selected read point.
Upstream `c4e8049d87` applies a 64-bit unsigned equality in a masked
pointer goal and keeps the pointer's provenance and the goal's polarity.
[Kept scalar reads](https://github.com/clicklang/click/pull/5573),
[Unsigned equality in pointer goals](https://github.com/clicklang/click/pull/5574)

Upstream `9cb3935f65` borrows the producer held in a written machine call
slot during execution and operand inspection. Upstream `17f3502d60`
compares floating certificate literals using retained precision, written
carrier and bits. The signed-zero and different-carrier controls still
refuse. The Float32 and Float64 read controls preserve the selected point
and load kind with cold native caches.
[Selected machine call producers](https://github.com/clicklang/click/pull/5581),
[Retained floating certificate literals](https://github.com/clicklang/click/pull/5583)

Upstream `ec04bf97f7` derives a C name's pointer stride from its
declaration when its current value has a different carrier. Upstream
`581452d562` keeps C++ template layout offsets in member-address
spellings and retains a constant displacement after a symbolic index.
[Declared C pointer stride](https://github.com/clicklang/click/pull/5584),
[Template-member and indexed pointer spelling](https://github.com/clicklang/click/pull/5587)

Upstream `6537f17591` moves C dereference operand checks to retained
execution paths. Its scalar-match refusal keeps the written machine
output cold. Successful checks still borrow `&Pointer` through
`ExecutionValue::pointer`, the evaluator's compatibility adapter.
Upstream `10c0af459e` collects the carriers of nested machine-call
operands directly before directed rewriting.
[Retained C dereference operands](https://github.com/clicklang/click/pull/5594),
[Nested retained call operands](https://github.com/clicklang/click/pull/5596)

Upstream `d5880c0fc8` keeps the selected state when raising an At or
Old operand in a UInt32 comparison. Upstream `58bdcb3b9b` spells a held
resource by its binder when the current state still holds that exact
instance. Historical resource binders still need their own spelling.
[State-relative UInt32 operands](https://github.com/clicklang/click/pull/5598),
[Held resource instance binders](https://github.com/clicklang/click/pull/5586)

Upstream `ba51236d83` checks scalar array copy source and destination
operands through retained execution paths. It keeps rejected match arms
cold and still uses `ExecutionValue::pointer` to borrow a successful
pointer for array-copy checking.
[Retained scalar array copy pointer checks](https://github.com/clicklang/click/pull/5600)

Upstream `68c6d1baa8` reserves written match declarations from their
retained variables during proof scope walks. The unsized call argument
regression keeps the selected scrutinee, both declared 128-bit carriers and
the two written binding names without requesting native output.
[Retained match declaration scope](https://github.com/clicklang/click/pull/5603)

Upstream `db90bbc901` raises comparisons over supported C arithmetic
formats from their kernel terms. The address-word closer reads
point-observed UInt64 words and continues its search when a term stays
opaque.
[C arithmetic comparison raising](https://github.com/clicklang/click/pull/5604)

Upstream `afc94f3f0f` spells an allocation-carried range through the
byte view that preserves its allocation. Upstream `aacaa98892` raises a
selected scalar read from its descriptor and uses the retained
displacement of a point-named pointer. It preserves the recorded point,
the declared stride and the explicit cast at another stride. The exact
parent and task head agree on 73 fact checks, eight checked expansions,
two authority refusals and 31 of 32 round trips. The same historical
UInt64 index spelling differs on both revisions.
[Allocation-carried range raising](https://github.com/clicklang/click/pull/5608),
[Selected scalar and pointer read raising](https://github.com/clicklang/click/pull/5609)

Upstream `659f96b966` names path nodes by session-owned IDs.
Upstream `770b21f333` compares point keys by node ID and view without
looking up the session node. Unselected points on different paths stay
distinct when they see equal memory. A recorded point holds the arena ID
of its view and reads the memory through the session node table when a
caller asks for it. Upstream `11412dfa3a` compares corresponding mixed calls
by their captured application key, keeping each argument's selected
point. Upstream `688f9af543` uses the declared struct width when raising
a named struct-pointer range, including tactic and external-contract
parameters.
[Point IDs](https://github.com/clicklang/click/pull/5597),
[Point keys](https://github.com/clicklang/click/pull/5646),
[Captured mixed-call correspondence](https://github.com/clicklang/click/pull/5607),
[Declared struct range width](https://github.com/clicklang/click/pull/5610)

Upstream `13acb45458` shares one read-version choice between pointer-place
lowering and raising. It checks the cell's stored self-read before the
ordinary, entry and pointer-read versions. An explicit exact read keeps
its spelling when the plain choice would select a different version.
[Pointer-place read version selection](https://github.com/clicklang/click/pull/5612)

Upstream `2177dc7315` checks C scalar initializer fixtures through retained
values. The fixtures keep the declared type, value bits and pointer
provenance. The const-conversion and dynamic-address controls still refuse.
The 18 former calls to the public scalar initializer getters were all in
C fixtures. No callers remain in `src/` or `tests/`.
[Retained C scalar initializer fixtures](https://github.com/clicklang/click/pull/5616)

The original `mutex_use_mixed` preservation control establishes separation
for the 40-byte mutex range before `preserve(memory(out[0]), statement(3))`.
The modeled destroy call previously supplied no resource bound, so
`RegionFootprint::from_transition` had no containment fact connecting
separation to the recorded footprint. Upstream `75eb70c1d7` records the
destroy write bound and uses the consumed lifetime authority for containment.
The fixture proves containment and separation before explicitly preserving
`out[0]`. An independent audit on that upstream commit verified all
three proofs, four checked expansions, and 79 fact-stability checks.
The representation-write separation control verified and kept all 18 facts.
The old fixture and the missing-preserve control still refuse. The
raise/lower audit reports six failures among 33 facts. Two containment
facts need a Surface spelling that resolves the same initialized
`MutexLive` identity at the selected point. Four separation or containment
facts reconstruct a different representation of the mutex object range.
[Preservation control](https://github.com/clicklang/click/pull/5335#issuecomment-7399896859),
[Bounded modeled mutex destruction](https://github.com/clicklang/click/pull/5613),
[Independent mutex audit](https://github.com/clicklang/click/pull/5335#issuecomment-7411680216),
[Runtime contract decision](https://github.com/clicklang/click/pull/5514#issuecomment-7402586957)

Upstream `7f9c0d2eaf` captures each resource argument written with
`old(...)` from its retained slot when unfolding. Non-entry arguments
keep their positions and spelling. The overwritten-key proof verifies
in checked-only mode, passes 12 fact-stability checks and 11 round
trips, and expands its checked claim. Selecting the current key after
the store still refuses.
[Retained resource entry arguments](https://github.com/clicklang/click/pull/5624)

Upstream `21dd1f110e` borrows the selected read atom in narrow
symbolic comparisons. Other comparison inputs still use the
compatibility form. Upstream `a21bcfc1e4` captures parameter reads at
the fixed state of a composition argument. Upstream `3770163395`
uses the retained lvalue reader for explicit evaluator dereferences and
indices, preserving the load's selected point, cell and kind.
Specification dereference still requests the pointer's native address
to select and validate a load.
[Selected narrow comparison reads](https://github.com/clicklang/click/pull/5636),
[Fixed-state composition arguments](https://github.com/clicklang/click/pull/5638),
[Selected indexed and dereferenced reads](https://github.com/clicklang/click/pull/5639)

Upstream `46c391da48` raises the saved index through a retained
operand in history separation and loaded-array framing. The actual
release parent and published head agree on all 1,574 fact-stability
checks, 247 round trips and ten checked expansions across the
pruned-store and framed-field controls. The missing-distinctness
control gives the same refusal on both revisions.
[Retained history indices](https://github.com/clicklang/click/pull/5643)

Upstream `66aff45368` selects a narrow comparison's written read atom
without exporting the whole observation. The read's point, cell,
load format and comparison polarity are preserved. A caller that needs
the read leaf itself to stay cold still needs a retained view.
[Selected observation atoms](https://github.com/clicklang/click/pull/5644)

Upstream `d212f7131b` raises ordinary thin declared resource arguments from
the retained address and provenance. A live proof binder names its own
pointer without exporting the whole value. The same-address and unnamed
controls preserve the exact local selection and the refusal when no name
matches. The proof-binder fixture verifies with 70 stable facts. The
resource controls check 24 facts, six round trips, four checked expansions
and both unsupported argument refusals.
[Retained resource pointer arguments](https://github.com/clicklang/click/pull/5704)

Upstream `16f1c1b8e8` raises store-index disequalities from the two selected
operands. The store and cell indices retain their order, historical read
and written machine cast. The exact parent and candidate agree on 1,628
stable facts, 142 raise/lower checks, three checked expansions and the
unsupported UInt8 and UInt32 refusals.
[Retained store and cell indices](https://github.com/clicklang/click/pull/5717)

Upstream `caf95ecd81` reads across a cached Int32 prefix as one complete
pointer load. Equality raising now uses the whole load's own selected cell
and point. The explicit integer-cast path still takes the complete word's
read origin when the numeric read has a distinct point.
[Pointer reads over cached prefixes](https://github.com/clicklang/click/pull/5721)

The two additional C++ census cases pass on verified upstream
`16f1c1b8e8`. The selected `Stack<T>::pop` proofs in
`cpp_class_object_state_named_in_a_proof.md:122:13` and
`cpp_generic_resource_checked_once.md:181:13` pass five and eleven checked
expansion sites respectively. Both generated proofs pass locked checked-only
verification with the template member offsets. Fact stability checks 449
and 1,095 items with zero differences. The separate raise/lower reports
record seven findings in each fixture.
[Additional C++ census cases](https://github.com/clicklang/click/pull/5660#issuecomment-7417715586)

Upstream `b499371fde` raises saved loadable ranges from the selected
historical pointer read. The exact parent and candidate agree on 45
fact-stability checks, six selected round trips and ten checked expansions.
The expired-storage case still refuses.
[Saved loadable range raising](https://github.com/clicklang/click/pull/5729)

### Step 24 compatibility entry points

This inventory includes the frontend and certificate changes verified on
upstream `b499371fde`. Step 23 owns the remaining production callers
at those boundaries. Step 24 owns deletion of the compatibility forms.

Run each focused audit or expansion with the binary built from the
revision under test. Resolve `--claim PATH:LINE:COLUMN` in that same
checkout. For Markdown fixtures, the position is in the Markdown file.
[Source-position claim names](https://github.com/clicklang/click/pull/5641)

| Compatibility entry point | Production caller or observable contract |
| --- | --- |
| `ExecutionValue::{native, into_native}`, `ExpressionPath<ExecutionValue>::into_native`, `StoredExecutionValue::into_native` | An explicit program-value result can reconstruct the whole selected word. Specification pointer-index lowering now borrows the selected operand. The shared evaluator result boundary belongs to Step 20. |
| `evaluate_program_enum_field_paths → KernelTerm::program_value_native_compat` | The constructor projection groups `NativeDescriptor`, `ObservedArgument` and `ImportedScalar` under `requires_native_argument_input`. A program-valued native descriptor borrows its existing input envelope. An observed argument and a call-backed imported scalar request the selected call slot through `KernelCallArgument::value`. Exact and observed owned scalars read their written input at the original carrier. The replacement needs retained ordered slots and the same carrier and observation policy in the shared evaluator, including the existing explicit native mode. The unknown-variant witness check is a separate branch. [Step 24 projection handoff](https://github.com/clicklang/click/pull/5719) |
| `StoredMachineTerm::{old_form, map_native}`, `StoredProgramValue::old_form`, `RetainedProgramValue::{old_form, into_native_compat}` | Surface normalization reads a whole word for unhandled machine operations. Finite membership uses `element.old_form()` for cases left after the retained machine, floating, wide-integer, algebraic and compatible non-null wide-pointer cases. Recorded Boolean matches and algebraic call results use retained keys. `RecordedStates::read_scalar_key` still requests `RetainedProgramValue::value()` for a compact numeric read before deriving the key, which can fill its written output. A retained lookup must keep the same load kind, selected version and spelling. `same_recorded_machine_value` separately probes both floating views before classifying the operands, filling compact integer read outputs even when it can compare the two retained producers. Its carrier dispatch must preserve distinct selected points, Float32 and Float64 read identity, and the existing result for mixed carriers. `RecordedStates::call_scalar_key` also asks for a compact complete pointer-sized integer before keying its numeric word. The numeric key must agree with the old output while complete-value transport keeps the pointer record. |
| `ProgramValueBindings::get` | Scalar induction still asks for the full program binding to read the measure type and variable in `pure_induction_hypothesis`. The checked step also reads the signed measure when inspecting its nonnegative premise. `pure_theorem_array_refs` now borrows the selected pointer address from its retained binding. [Theorem and hosted entry addresses](https://github.com/clicklang/click/pull/5660) |
| `integer_range_fold_body_obligation → proposition_mentions_integer_variable` | The accumulator-scope traversal still requests written output for stored program-value terms, sequence members and memory-load results. `fold_obligation_binds_an_integer_carried_only_by_a_slice_count` passes the count and literal controls and reaches `StoredProgramValue::old_form` three times from the scope query on tested revision `b2e89d8fa3`. The retained traversal must follow exact selected read dependencies and slice counts, distinguish a mathematical Integer accumulator from a machine item with the same identity, and keep the conservative quantifier for opaque payloads. |
| `StoredConditionTerm::{written_comparison_operands, written_machine_predicate_operands}` | Compound guard certification and Surface normalization read the retained ordered pair. `signed_arithmetic_planner::written_interval_operands` still requests both written operands after admitting the comparison. `signed_arithmetic::affine_claim` uses retained casts for its supported affine shapes and requests written operands for the remaining admitted shapes. The proof equality rewrite also requests written predicate operands. |
| `SignedArithmeticNode::{IntervalFromAffine, IntervalFromAffineDirect, IntervalAtom, DefinedPremise}` | Surface interval planning rejects mismatched signedness before requesting written operands. Machine operation selection and ordering read retained casts. Admitted certificates still carry explicit word terms. Their planner and checker need a shared operand field for bounds, source selection, and definedness, with the same directed order and proof work limit. [Retained casts in proof selection and ordering](https://github.com/clicklang/click/pull/5352) |
| `KernelTermExport::argument` | `retained_syntax::Comparison::width_call_argument` compares retained program words, floating reads and floating literals directly. A mathematical Integer slot refuses before either output request. Compound floating values and other unsupported retained argument shapes still reach the written comparison. The adapter needs borrowed comparison views that apply the existing carrier and written-argument rules. [Retained floating certificate arguments](https://github.com/clicklang/click/pull/5335), [Retained floating literals](https://github.com/clicklang/click/pull/5583) |
| `normalize_bitvector(field.old_form())` in Surface machine normalization | The compound-float control at `c7fd1152fc` passes a Float32 or Float64 read through negation, numeric conversion to UInt64 and a separate low-word cast. The fallback produces both machine and floating output. The direct read in the same conversion stays retained. Normalization needs to preserve the selected read, negation, numeric conversion and narrowing spelling, with legacy handling for other floating expressions. |
| `StoredAlgebraicTerm::old_form` in `retained_syntax::stored_algebraic_equal` | Certification checks each operand's root first. Every `old_form` call in that comparison borrows an existing algebraic input. Pairs of shared roots and mixed input/root pairs compare through the retained algebraic rules. |
| `TermRewrite::matches_machine_source` | The directed proof matcher still takes a written source word and a retained candidate operand. The mixed-call replay regression checks native/retained agreement, exact order, Integer value differences and cold outputs. Its retained source interface must preserve these decisions. |
| `PureFactContext::{proves_memory_loadable_for_memory_resolution, proves_native_memory_loadable}` | `rewrite_through_a_loaded_pointer_field` reaches the narrow check through `execution_state_justifies_loadability_obligation`. `native_wide_viewable_does_not_extend_authority` and `solve_refuses_wide_viewable_past_a_constant_32_bit_range` reach the wide check through `unproved_loadable_range_goal_reason`. The retained checker inputs need exact lookups, narrow span reduction, unsigned wide window bounds, and the same memory retirement and refusal behavior. |
| `logical_pointer_read_term` | Surface proof traces and pointer diagnostics use the defining read descriptor on `3d35bdbb7a`. Remaining production callers are the kernel's pointer assumptions and memory load resolution. The descriptor carries the exact point and cell when another point shares the memory. [Defining pointer read traces](https://github.com/clicklang/click/pull/5567) |
| `StoredMachineTerm::hash → old_form` | Exact loadability matching inserts a `MemoryLoadable` proposition into `eval::ComparisonMemo`. Hashing an Int32 read multiplied by four still exports the descriptor. Written and retained widths need identical hashes and bidirectional map lookup while the selected read stays cold. [Storage handoff](https://github.com/clicklang/click/pull/5135#issuecomment-7374986828) |
| `canonicalized_offset_index_term` | `lower_spec_memory_loadable_at_state_in` supplies a written narrow start to this evaluator adapter for a nonzero displacement. A breakpoint on tested revision `7a05c0f3f3` records this caller once in `rewrite_pointer_into_a_shifted_byte_view.md`, which verifies. Surface `offset_pointer_by_elements` also calls the adapter from `EvaluatedContractSegment::written_start_pointer` in `pointer_range.md` and `evaluated_segment_covers_resource_fact_read` in `named_contract_resource_pointer_cast.md`. Both proofs verify. The shifted view still refuses the extra-byte request. The shared evaluator interface needs a retained index input and result with the same signed 32-bit scaling, registered-read selection and normalized address identity. `index_producers_retain_structural_reads_despite_a_cached_written_name` checks the cached-name case. |
| `ResourceFieldValues::native_values` | Declared resource raising stopped requesting the whole argument list in `216a5e259e`. `with_entry_arguments_resolved` and `bind_hosted_startup` read their selected retained slots. `ResourceReference::map_captured_values` still requests the list through `CreationEvents::exact_count_key`, with 18 calls in `population_initialized_cleanup` and 23 in `shared_heap_detach_old_resource_handoff`. A retained count key needs to preserve address-only pointer identity, constant offset reduction and Int32 read-over-write selection. The separate substitution callback still accepts `AlgebraicValue`. [Theorem and hosted entry addresses](https://github.com/clicklang/click/pull/5660) |
| `MemoryRange::{bound_terms, wide_bounds}` during resource subject raising | `synthesize_surface_resource_subject` requests native endpoints for zero/one and abstract-size checks and for rendering. The member-array route added in `a783b70981` also requests them after selecting a struct owner and field. The retained route must preserve the endpoint order and type, the selected cell and point of each load, and the existing spelling of an abstract whole object. |
| `MemoryRange::{int32_bounds, wide_bounds}` during read-span indexing | In `named_contract_resource_pointer_cast`, inserting the provisional read view reaches `MemoryAddresses::update`, `read_span`, and `int32_bounds`. The index needs retained endpoints with the same constant reductions, signed ordering, overflow cutoff, and unsupported-entry accounting. The read view still supplies only provisional reads while evaluating dependent entry arguments. |
| `NumericWordKey::written` | `pointer_in_range_for_memory_resolution` takes written endpoints to key its recursion guard in `memory_resolution_refuses_a_wrapped_range`. The bounded branch enters the key builder for both endpoints, and the unbounded branch still refuses. The subsequent index comparison reads operand views. Moving the endpoints through the boundary also requires a numeric key that agrees for written and retained range bounds, including equal numeric reads with distinct spelling records. |
| `KernelTerm::machine_read_leaf` | Registering the end of a symbolic loadability footprint reaches `TermClasses::intern_shared_machine` through `EqualityGraph::footprint_class`. An Int32 read at the entry point multiplied by four reproduces the leaf materialization. Thread I's retained class must agree with the written observation at the requested width and preserve the selected point, cell and kind. [Graph handoff](https://github.com/clicklang/click/pull/4949#issuecomment-7374637325) |
| `MachineOperandView::read_source` into `PureFactContext::memory_loads_proven_equal` | `shared_contract_index_equality_keeps_read_states_and_sources` exercises `pointer_offsets_equal_with_resolved_atoms` with two retained read indices. The certificate requests written reads for recorded and origin equality, then the stored-value proof uses the Int32 graph only for four-byte integer loads. An operand interface needs the same checked evidence, selected point, cell and load kind in both comparison orders. The explicit touch-index comparison has a separate call in `pointer_offsets_match_from_memory_derivations`. |
| `SharedAddress::export` in specification dereference | `evaluate_spec_expression_paths_with_algebraic_bindings_one_in` exports the address from the retained pointer before checking read definedness or selecting its version. `an_exact_read_takes_a_field_or_a_dereference` reaches this call ten times on `4eadde8938`, including a read through an exact pointer read. The proof verifies, all five fact-stability checks agree, and all five checked expansions pass. Eight of ten raise/lower checks match. The retained precondition, memory-version, and logical-load interfaces must carry the same cell including its offset, explicit or indexed point, load kind, and the canonical block identity of inline call addresses. |
| `LocalEnvironment::names_holding_kernel_integer` | Raising a stored index subtraction asks `held_kernel_term_atom` to fingerprint the selected read. The written and retained read atoms now contribute the same shallow read shape. Retained observations inspect their selected producer before falling back to the observed written value. The store-index caller on `16f1c1b8e8` takes the retained indices and checks the selected read, its word cast and the cold cache. [Retained read fingerprints](https://github.com/clicklang/click/pull/5651), [retained store and cell indices](https://github.com/clicklang/click/pull/5717) |
| `required_constructions::record_required_construction(&Pointer)` | `evaluate_spec_requires_paths_in` exports a constructed slice to key the subslice spelling registry. The Rust renderer queries the same map via `is_required_construction`. A retained key must match the complete written pointer, including the count, and keep the existing constant-work bounds with 0, 64 and 1,024 unrelated subslices. [Registry handoff](https://github.com/clicklang/click/pull/5135#issuecomment-7375731536) |
| `Address::from_integer_address(OldMachineTerm)` | Step 20 owns the shared evaluator calls in `eval::memory_loads::complete_loaded_word` and `eval::expression::cast_program_value_to_type_with_integer_origin`. The checked-only alias fixture reaches each call once on tested revision `53906e6325` and matches all eight fact-stability checks and eight round trips. The current constructor interns `$integer-address` with a `PureFunctionArgument::Value` slot. A `SharedMachine` descriptor supplies no `written_machine_argument(0)` to the checked cast. The retained constructor must accept the original LP64 scalar slot, fold UInt64 zero, and keep the complete word’s pointer provenance, bounds and recorded load point. The widened-cast control still refuses arithmetic beyond the original object. [Checked alias replay](../mdtests/a_packed_pointer_cast_replays_its_alias_in_checked_only_mode.md) |
| `KernelTermExport::{machine, condition_machine_operand, float_machine}` | Explicit machine, predicate and floating output feeds the above adapters. For compound floating outcomes, `contract_claims::float_bits_for_resolution` supplies a written operand to `bitvector_terms_proven_equal_for_memory_resolution`. That graph query builds its memo key through `NumericWordKey::written`. A retained graph input and memo key need to compare the original bits at their precision, including for distinct Float32 and Float64 negations in `program_function_outcomes_program_state_definitionally_equal`. An IEEE value comparison has different rules for zeros and NaNs. |
| `SharedMachineIntegerTerm::structural_value` | `memory_access_element_bound` requests a written scaled index while describing the failed prerequisite for `values[x - 1u32]`. The retained operand must preserve the selected read and strip only the legacy UInt32-to-UInt64 offset widening for display. Surface segment checking and field-range diagnostics have separate offset consumers. [Unsigned-wrap refusal](../mdtests/an_unsigned_index_that_wraps_below_zero_is_refused.md) |
| `AddressOffset::native_scaled_values_for_output` | The canonicalization, memory-reasoning and term-rewrite tests still inspect all scaled operands as written words. Their observations include operand spelling and numeric offset equality. |
| `Global::initial_value`, `StaticLocal::initial_value`, `SequenceValues::{get, iter}` | The scalar getters provide public `ProgramValue` output with zero in-tree call sites on `2177dc7315`. Production scalar initialization has used `retained_initializer` since `d533bdffa9`. The C fixtures check the initializer's declared type, representation bits, pointer address and initialization behavior through the retained initializer. Array and aggregate initializer elements and selected finite sequence fallback slots still expose program values. |
| `Address::element_index_from_base_with_width` | Closed named-range raising and point-named pointer raising read the retained displacement. Surface still requests a written index in `with_diagnostic_pointer_index` when cancelling a base’s summands. `try_distinct_indexed_store_separation` and `try_loaded_array_frame` now raise the retained index. The saved base, signed byte scale, selected read point and missing-distinctness refusal are covered by the pruned-store and framed-field controls. Two parameter-type probes in `synthesize_surface_bitvector` run only through the written snapshot fallback after the selected-read branch. They ask whether an index can be recovered and discard it. Five pinned proof controls reach neither probe. Other pointer-expression callers still use the written result to check for a constant byte displacement. |
| `ExecutionValue::pointer` through `KernelTerm::old_pointer_value` | Surface records a pointer call result and checks a saved result before raising its memory range. Both calls only need the retained pointer address, carrier and object class. The related thin call-result expression reaches 14 compatibility reads across the saved-pointer, marked-separation and returned-member fixtures. The saved-call address fixture on `5ecd588254` reaches three compatibility reads during result recording and six during raise/lower. Preserve the existing address key, selected exit, scalar stride and rejection of struct-layout strides. The Rust slice-return audit reaches eight compatibility reads through `call_result_naming_slice` and 18 through the corresponding live step lookup. Both select the slice from its data address and element type. [Saved pointer address fixture](../mdtests/pointer_addresses_accept_saved_and_call_result_values.md) |
| `KernelTerm::old_pointer_value` in `raise_constructor_field` | Thin constructor field raising asks for the whole pointer before using its address, declared carrier and bounds. On `b2e89d8fa3` the explicit and implicit view fixtures each reach four `SharedPointer::export` calls from the constructor raiser, and the checked alias fixture reaches six. Their proof outcomes pass and the observed round trips match 14 of 15, 14 of 15 and 13 of 13 respectively. The thin path must preserve the selected cell, the typed field fallback, and the two casts of a known root `void *` view. Wide fields also need the selected element count and slice name. [Explicit view fixture](../mdtests/model_pointer_address_constructor_preserves_cast.md), [Implicit view fixture](../mdtests/model_pointer_address_constructor_preserves_implicit_view.md), [Checked alias fixture](../mdtests/rewrite_of_a_full_pointer_alias_keeps_constructor_type_evidence.md) |
| `ResourceFieldValues::get` in declared pointer argument raising | The retained thin path on `d212f7131b` keeps the binder’s own pointer cold. A foreign pointer at the same address and an unnamed binder still enter `synthesize_pointer_equality_operand`. That route needs the exact local payload, the written integer cast and the selected cell and read point, including the provenance read and bounds owner when the address alone names another point. Wide arguments still use their complete slice spelling. [Retained resource pointer arguments](https://github.com/clicklang/click/pull/5704) |
| `ProgramExpression::pointer_literal` and `Pointer::same_written_slice_components` | `slices::slice_parameter_with` obtains the written pointer before reusing a parameter name. The retained interface needs the same selected data producer and written count. For counted applications it must compare payload identity, including the argument slots. Other counts must keep the existing written comparison. Regular and string slices keep their retyping, count traversal and saved read selection. [Written slice components](https://github.com/clicklang/click/pull/4978) |
| `StoredProgramValue::old_form` in thin pointer sequence membership | `sequence_member_comparisons` reaches the written value comparison when both pointers are thin. On the authored head of upstream `63ac5fbd7d`, the repository sequence fixture, a displaced pointer control and a C null-return proof each reach four whole-value requests. They perform four, one and four native pointer conversions respectively. All 21 fact-stability checks and 16 checked expansions pass. The displaced nonmember and non-null argument still refuse. The null-return proof retains one existing round-trip difference. A shared comparison must retain the written domain classification for thin pointers, address equality for null, and the signed Int64 integer-address case of the written constructor. [Sequence literal fixture](../mdtests/sequence_literals.md) |
| `SharedPointer::export` in return-value certification | `program_function_outcomes_program_state_definitionally_equal` passes both results to `retained_values_equal_for_memory_resolution`. After scalar comparison it exports each pointer before checking provenance and address. A focused test at `fc28101106` refuses two slices with one data address and the same retained conditional count because their provenances differ. The test records two complete exports that fill the shared count's written output. The production caller matches current upstream. The retained premise interface must keep the same pointer-value classes, exact equations, bounds and complete-read recovery, including accepted aliases. |
| `StoredProgramValue::old_form` in bound-identity traversal | Fixed-state Surface lowering reserves fresh binder identities through `max_spec_integer_expression_variable` and `collect_spec_integer_bound_variables`. Their collector `collect_stored_expression_bound_identities` requests the entire written program value for operands outside its machine-word branch. The C-valued contract let, saved pointer link and historical fold fixtures verify, and reach this export 40, 22 and 141 times respectively on `5ecd588254`. The caller and collector match the source on `756543bf66`. Thread I owns the retained traversal and must preserve the free and bound identities and visited-term budget when following the stored operands. [Historical fold fixture](../mdtests/fold_read_transport_historical_endpoint.md) |
| `StoredConditionTerm::from_written_machine_comparison` | This public input constructor accepts two explicitly written words. Audit external integration callers separately from callers that already hold a selected producer. |
| `MemoryRange::new` | This public compatibility constructor accepts explicitly written Int32 bounds for a four-byte stride. The C++ reference fixture now passes two `StoredMachineTerm` bounds through `MemoryRange::from_int32_bounds`. |

## Validation for closure

The corpus baseline on optimized upstream `dd8c04da92` visited 6,547 proof
containers. The fact-stability audit recorded zero differences across
1,381,160 checked lowerings and tracked 14,087 refusals without facts.
Separately, 40 nightly example files, 35 nightly Markdown fixtures and
one quarantined Markdown fixture differed from their expected proof
outcomes. The pinned authority control verified all four selected proofs
with and without fact-stability recording.

The four nightly loop-alias fixtures revised in upstream `fc1cfaa309`
also verified when replayed with the pinned baseline executable. All eight
selected proofs passed, with zero differences in 284 fact-stability
checks. The separate round-trip run matched 156 of 164 facts. Its eight
misses were unraised. [Loop alias fixture repairs](https://github.com/clicklang/click/pull/5396)

The full raise/lower census on `dd8c04da92` checked 170,717
distinct facts and reported 10,319 distinct misses. Its outcome counts
include 4,021 unraised facts, 1,137 unlowered facts, 4,943 differing facts
and 225 polarity differences. A fact can have multiple outcomes across
its occurrences. The earlier complete run on `88b15397d5` reported 13,636
misses across 172,866 distinct checked facts. The two runs share 6,987
failure keys by container, claim and displayed proposition. This compares
the recorded outcomes across two different corpora. The closure run must
use the final upstream revision.

The `selected_both_sides` claim in [the bound-guards fixture][bound-guards]
checks that a rewritten algebraic equality retains a known-constructor match
with a total guard when raised and lowered. On upstream `ce429aad8f`,
`selected_both_sides.ensures_0` matched all 54 fact-stability checks and
all six round trips. Its single checked expansion site passed.

- Check exact term round trips, successful and refused proofs, checked expansion
  and replay, binder scope, historical read identities and branch isolation.
- Measure related DAG growth and unrelated context growth in deterministic work
  units. A common-operand route must avoid repeated whole-tree export.
- Pass the integration gate and the regular-corpus fact-stability audit with
  zero differences. Record the separate raise/lower census. The broader
  [raise/lower principle][principle] tracks fact and goal spelling independently.
  A census miss blocks this migration when it reproduces a break in term
  representation, round-trip identity, rule parity or scaling.

[history]: https://github.com/clicklang/click/blob/01280f00541085d1129282201892f93c306dfe70/roadmap/raise-lower-principle.md
[kernel-term]: ../src/kernel/primitives/kernel_term.rs
[offsets]: ../src/kernel/primitives/kernel_term/offsets.rs
[descriptor-values]: ../src/kernel/primitives/descriptor_values.rs
[resource-fields]: ../src/kernel/primitives/resource_fields.rs
[contract-claims]: ../src/kernel/api/contract_certification/contract_claims.rs
[raising]: ../src/surface/proof/surface_synthesis.rs
[principle]: ../docs/internals/raise-lower-principle.md
[bound-guards]: ../mdtests/algebraic_match_bound_guards.md
