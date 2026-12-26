# Concurrency contracts and failure explanations

This design proposes the contracts a reviewer reads for concurrent C code and
how Click explains each unproved concurrency requirement.

Status: evolving design; implemented surface forms and remaining proposals are marked below.

The human review boundary is the C source, its contract, and an explanation of
each unproved requirement. A reviewer should not need to understand the mutex
ledger, certificate representation, or tactic dispatcher to judge those things.
This document puts that boundary before the implementation plan.

It refines the [resource-invariant design](resource-invariants.md)
and the [shared-counter protocol](https://github.com/clicklang/click/blob/master/design/concurrency-probes/mutex-shared-protocol.md). Existing failure
classification is described in [proof-failure triage](../concepts/proof-failure-triage.md).

The uniform target interfaces for initialization, lock, unlock, and destruction
are specified together in [Mutex operations as resource contracts](mutex-resource-contracts.md).
Initialization uses a declared state input and lifetime output instead of a
special binder; the complete interface is still being implemented.

## What exists and what would change

Today, `owns mutex_guard(mu)` can occur directly in preserving function
contracts and in declared resource bodies. `owns h: holding(counter)` can
preserve a folded guard wrapper through a helper. The
helper can unfold and refold the wrapper, establish `held(mu)` from the exposed
guard, and use separately supplied protected memory. A helper given only the
guard wrapper cannot change mutex protocols; a preserving `owns mutex_use(mu)`
helper may lock and unlock that mutex, as described below. This is a
conservative implementation
boundary, not the proposed final meaning of concurrency contracts.

Modeled initialization also has a generative internal identity. Loop joins
preserve it, distinguishing balanced lock/unlock from destroy/init at the same
address, even when the protected assertion is identical. Replacing a loop-head
initialization is currently refused with an explicit unsupported-contract
message. A mutex may still be initialized and destroyed entirely within an
iteration. The lifecycle resource described below now carries that identity;
preserving `mutex_use` contracts are implemented, while the complete
storage-lifetime protocol, worker transfer of `mutex_use`, and abstract
acquire/release transitions remain future work.

Heap allocation retirement now checks initialized mutex storage. The modeled
ABI records a 40-byte mutex footprint, indexed by memory block. Direct `free`,
`realloc`, and helper contracts that retire or may replace an allocation refuse
an overlapping initialized mutex. Retirement also checks indexed provenance
classes for possible aliases, including symbolic addresses that may designate
an allocation with a different block identity. Unresolved overlap reports the
required `separate(...)` fact. Destruction removes this dependency; unlocking
does not. Abstract preserving contracts now derive reservation dependencies
from their owned inputs and require separation before allocation retirement.
This retirement check adds no surface syntax. Initialization storage checks
and write reservations are described below; synchronous use borrows are implemented.
Automatic-storage expiry is now checked as described below.

The first lifecycle ownership layer now implements `owns mutex_live(mu)` in
preserving contracts and declared resource bodies. Initialization creates one
exclusive resource for its generation. Locking requires that resource to be
available; destruction consumes it. Folding hides authority from both operations
until unfolding restores it. An address, an initialized ledger entry, or an old
generation's resource cannot substitute for the owner. Missing ownership reports
`Requires owns mutex_live(mu)`. This resource supplies neither `held(mu)` nor
memory access. It cannot be viewed, counted, or transferred to workers yet.

Synchronous preserving `owns mutex_use(mu)` contracts now borrow lifecycle
ownership or reborrow use authority. Such helpers may now perform balanced
opaque lock/unlock, granting no protected payload. Guard outputs and worker
transport remain pending.
Preserving lifecycle contracts
retain the same conservative transition freeze as preserving guard contracts;
`consumes`/`produces` and named primitive lifecycle binders remain unsupported.

Automatic storage now cannot end while it contains an initialized mutex.
The check covers normal block exit, `break`, `continue`, `goto`, return, and
exceptional outcomes, including the retained certificate for scope retirement.
Re-executing a declaration checks the old object's mutex dependencies before
replacing its storage, for scalar declarations and aggregate construction alike.
It consults the initialization index, so folding `mutex_live` or a guard cannot
hide the dependency. Destroying all mutexes in the object permits its lifetime
to end; unrelated concrete objects can end independently. A symbolic mutex
pointer that might designate local storage is refused conservatively with an
explicit limitation diagnostic. No new surface syntax is needed.

C fixtures cover return, loop exits, folded ownership, and loop reentry. The
small C frontend still rejects standalone compound statements; unchanged
nested-block fixtures record that limitation rather than presenting a rewritten
C program as coverage. Kernel tests exercise all scope-leaving outcomes.
Uninitialized stack structs now need only their storage layout, so containing
an opaque pthread union does not require typed-copy support; unsupported
aggregate copies remain rejected.

Initialization now requires the full mutex storage and its ABI alignment.
For an external struct parameter, the contract can say:

<!-- verified-example: mdtests/mutex_live_contract.md -->
```click
owns holder->mu;
requires aligned(&holder->mu, 8);
```

`owns holder->mu` now supports an opaque union field as byte storage; this is
an extension of an existing resource form, not a new resource kind. Its
size comes from the C layout, including the field's storage padding, so the
contract does not hard-code the 40-byte size. It does not provide typed union
copying. `views` never supplies initialization ownership. A local automatic
object has implicit storage ownership; a sufficiently large allocation supplies
ordinary memory ownership and allocator alignment. An address alone is not
permission to initialize. Failures name the missing owned range or
`Requires aligned(..., 8)`.

Initialization checks known read-only and ended storage and active stable borrows
before moving an invariant or creating `mutex_live`. It forgets old byte values
in the initialized footprint; adjacent cells remain available. Constant owned
spans are indexed in byte units, so unrelated fields of the same object do not
make each initialization scan the whole resource context. Nonconstant bounds
can be proved for a single owned span at the selected base; this checker does
not search an ambiguous symbolic partition or implicitly join separate ranges.

Successful initialization now reserves that footprint until destruction.
Ordinary stores, aggregate writes, call-result assignments, and overlapping
initializations require separation from every possibly affected reservation.
A preserving helper's mutable contract footprint is checked at application too,
so a modular call cannot bypass the restriction. Adjacent payload remains writable;
unlocking, hiding the owner inside a resource, or removing its visible atom does
not release the reservation. Failure reports `Requires separate(...)` using the
attempted write and reserved byte ranges. No new surface predicate is added.

The reservation index selects overlapping concrete byte intervals, including
multiple mutexes inside one object. Ambiguous symbolic footprints require
separation evidence. Checked runtime mutex calls bypass the ordinary-write gate
but still respect stable storage borrows and forget old representation values.

Independent preserving contracts now derive the same storage dependencies from
owned `mutex_live` and `mutex_guard` inputs, including folded resources, named
children, and matched bodies. The derivation uses the existing resource-definition
footprint traversal once at entry. The resulting indexed reservation stays with
the checked C state across assignments, folding, calls, and loop joins; it does
not grant a live owner, a guard, or permission to change the protocol.

An undecided match reserves the union of its possible mutex footprints. Recursive
or unresolved descriptions conservatively reserve an unnamed footprint, so
external writes remain blocked when Click cannot name the storage dependency.
Fresh automatic objects are independent of these pre-existing inputs. Known
footprints permit adjacent payload writes and separated allocation retirement;
missing evidence reports `Requires separate(...)`. No surface syntax is added.

Preserving contracts still freeze mutex protocol transitions. Lifecycle outputs
remain future work; preserving `mutex_use` lending is implemented.

The surface status is:

| Surface | Status in this proposal | What a reader should understand |
| --- | --- | --- |
| `pthread_mutex_init(mu, 0)` with `{ state: s }` | Implemented | Initialization makes `s`'s resource assertion the one this mutex protects. |
| `owns mutex_guard(mu)` in a resource body | Keep the existing syntax | This resource contains ownership of a current acquisition, not merely knowledge that the mutex is locked. |
| Direct `owns mutex_guard(mu);` clauses | Implemented for preserving helpers | Receives and returns the entry acquisition; all mutex transitions remain prohibited. |
| Direct named guard clauses, such as `owns g: mutex_guard(mu);` | Implemented for preserving helpers | The function receives and returns the same guard occurrence. |
| `consumes` and `produces` for guards | Extend existing clause semantics; not supported today | The function can surrender an acquisition or return a newly established one. |
| `mutex_live(mu)` | Implemented for direct preserving `owns` clauses and resource bodies | Lifecycle ownership of this initialized mutex, including responsibility for destruction. |
| `mutex_use(mu)` | Implemented for direct synchronous preserving `owns` clauses | Permission to use this initialization while its lifetime is guaranteed. It gives no payload access. |
| Acquisition numbers, protocol generations, ledger annotations | Keep internal | Source contracts should not need to name checker bookkeeping. |
| A new `uses` clause or general effect language | Do not add initially | Use ordinary `owns`, `views`, `consumes`, and `produces` clauses; preserve their distinctions. |

The examples below are proposed contract sketches. They are not passing Click
fixtures or promises that the current parser accepts every form. In
particular, consuming/producing primitive clauses and protected-state outputs
still need the transfer rules described below. Preserving named primitive
binders are implemented as summarized in [Named runtime binders](#named-runtime-binders).

No C implementation changes are required by this proposal.

## Contracts a reviewer would read

### A helper that uses already-protected memory

```text
int32 read_locked(struct counter *counter) {
    owns g: mutex_guard(&counter->mutex);
    owns s: counter_state(counter);
    ensures result == s.value;
}
```

Reading this contract: the caller supplies the acquisition and the protected
state. The function returns the guard and state and returns the stated value.
The guard alone does not give access to `counter->value`. The memory authority
comes from `counter_state`, whose definition is visible to the reviewer.

The direct guard binder preserves its acquisition identity. It cannot be
discharged by an unlock followed by another lock, even if the address is equal.

An ordinary declared wrapper can contain the guard and protected state so a
larger API does not repeat these ingredients at every call. Folding that wrapper
packages authority already owned; it does not create a lock acquisition.

### A helper that acquires

```text
void acquire_counter(struct counter *counter) {
    owns u: mutex_use(&counter->mutex);
    produces g: mutex_guard(&counter->mutex);
    produces s: counter_state(counter);
}
```

Reading this contract: the mutex must stay alive. On successful completion the
caller obtains an acquisition and current protected state. The use permission
is returned and must remain live while the guard is held. This contract does
not promise that `s.value` equals a value observed before the call, nor that the
call terminates. These examples use the current modeled runtime's successful
valid-lock assumption; a failure-returning profile needs separate outcomes.

The checker must connect `g`, `s`, and `u` to the same initialized protocol.
Matching their printed addresses is not sufficient evidence of that connection.

### A helper that releases

```text
void release_counter(struct counter *counter) {
    owns u: mutex_use(&counter->mutex);
    consumes g: mutex_guard(&counter->mutex);
    consumes s: counter_state(counter);
}
```

Reading this contract: release gives up this acquisition and returns the restored
protected assertion to the mutex. The caller may still use the live mutex, but
cannot continue accessing its payload through `s`. Outstanding borrows of that
payload must end before release.

A helper that releases and reacquires must describe an input guard being consumed
and an output guard being produced. Equal mutex addresses do not make the two
acquisitions interchangeable.

### Lifecycle ownership and borrowed use

Initialization requires exclusive live storage for the C mutex and the protected
assertion. It establishes `mutex_live(mu)` and places the assertion behind the
lock. The initialized mutex owns/reserves its storage for runtime use; this does
not authorize ordinary C writes to its representation.

A call requiring `mutex_use(mu)` may receive a checked borrow from an available
`mutex_live(mu)` owner, or a checked reborrow from an existing use permission.
Each borrow has its own authority identity. Several workers can have distinct
borrows; no worker receives a duplicate owner or a copy of the protected assertion.
An ordinary synchronous call returns the borrow at its boundary when no returned
resource still depends on it. A returned guard retains the lifetime dependency
until release: merely returning from `acquire_counter` cannot make the mutex
destroyable again. The caller must retain the supplying owner or use permission;
a guard cannot escape that lifetime. A worker's borrow lasts until its matching
join, including while it waits to acquire the mutex. Create failure recovers
only the borrow that was not transferred to a child.

Destruction requires lifecycle ownership with every use borrow recovered and no
outstanding acquisition. It returns the protected assertion and ends this mutex
initialization. Freeing the storage is a separate operation.

This is a proposed extension of checked borrowing, not a reinterpretation of
`views` over changing memory. A use permission preserves identity and lifetime;
it does not freeze mutex state or protected payload. The owner cannot bypass a
borrow by destroying, reinitializing, or freeing through another pointer alias.

Both new capabilities should be usable inside declared resources. Initially,
use permissions should be returned or reborrowed, not independently retained
beyond their lender's lifetime. More general reference-counted lifetimes can be
added through a separate resource protocol; they are not necessary for joined
workers.

## Recommendation: no separate continuity witness

Use existing resource preservation and replacement clauses to express acquisition
continuity. Do not add a `continuous` clause, epoch-valued field, or a second
resource whose only purpose is to certify that the guard stayed held.

```text
owns g: mutex_guard(mu);       // Return this guard.
```

For a helper that may release and reacquire:

```text
consumes g: mutex_guard(mu);   // The input guard need not be returned.
produces next: mutex_guard(mu);
```

These are different contracts. In the first, `g` denotes the input resource
occurrence, not an existential slot that any guard at the same address can fill.
The binder gives that occurrence a readable name; it does not strengthen the
meaning of an otherwise anonymous preserved primitive guard clause. Release
consumes the input occurrence, and reacquisition supplies a different one. The
second contract permits replacement; it does not by itself prove that release
and reacquisition occurred. The body must justify the output resource.

The kernel keeps acquisition identities internal. A diagnostic can distinguish
`g` from `next` using source binders and their introduction/consumption sites,
without requiring the user to compare acquisition numbers.

A declared wrapper is different. `owns h: holding(counter)` returns that declared
resource according to its definition and contract. Its existential ingredients
may have been reconstructed. Do not infer uninterrupted holding merely because
the wrapper's identity or visible model is unchanged, and do not silently freeze
its model fields to obtain that stronger meaning.

When a client specifically needs the same acquisition preserved across a helper,
expose the guard as an ordinary contract resource. A caller can unfold its
wrapper, pass the guard and any required body resources, and refold afterwards.
It cannot pass both the folded wrapper and the guard contained in it as two
independent owners. If the wrapper intentionally hides its guard, its public
contract must be useful without promising the hidden guard's identity.

This leaves wrapper abstraction intact and puts the stronger requirement in a
contract the human can read. No separate continuity witness is needed for the
initial design. Revisit that decision only for a concrete API whose necessary
contract cannot be expressed this way; do not preemptively add a new surface
concept.

The implemented preserving guard contract is safe because it forbids every
mutex transition. Removing that prohibition must implement the rules above, including
state/authority checks: a replacement guard cannot revive observations about
current memory from an earlier acquisition. A value can still be proved equal
across acquisitions when the invariant or another checked argument establishes
that equality; continuity is not the only possible proof.

## Loop contracts use existence, not fixed acquisition numbers

For the unchanged [parity program](https://github.com/clicklang/click/blob/master/design/concurrency-probes/mutex_held_parity.c), the intended loop meaning
is: an even index owns no acquisition; an odd index owns some current acquisition
of this initialized mutex. The model can express `Idle` and `Holding` with the
guard as a resource ingredient in the `Holding` arm.

The loop opens that assertion at its head and must rebuild it at each backedge.
It may supply a fresh acquisition as the next iteration's witness. Reusing the
assertion does not require reusing the previous witness and cannot create a
missing guard. Branches must prove their relation to the model/index.

"This thread has no guard" is not "the mutex is globally unlocked." Another
thread may hold it. A lock operation requires live-use permission, not a proof
that no other thread currently holds the lock.

### Implemented parity loop

The [unchanged parity sidecar](https://github.com/clicklang/click/blob/master/design/concurrency-probes/mutex_held_parity.click)
uses an ordinary scalar field and conditional `owns mutex_guard(...)` body.
At a loop head, the kernel records symbolic heldness and a fresh acquisition
description only after checking the declared wrapper against real entry
custody. The description supplies no owned guard. Unfolding the checked
wrapper is still necessary to obtain ownership for unlock. At each backedge,
the returned wrapper must account for actual heldness before its model fields
are abstracted; other mutex protocols retain their exact comparison.

This support requires an empty mutex, owned lifetime, and a direct
conditional guard body. It does not abstract protected payloads, use holds,
or joins between different exit receipts. The proof covers all signed input
values, using a separate proof case for the skipped negative-input loop.
Checked remainder arithmetic establishes parity after increment without
changing the C source or treating a bounded unrolling as an induction proof.

The direct loop clause `if i % 2 == 1 { owns mutex_guard(&object->mutex); }`
also verifies the frozen source. A typed conditional guard occurrence retains
the head condition, mutex initialization, and abstract acquisition identity.
The mutex index locates this owned occurrence; it supplies no ownership.
Opening consumes the occurrence and, only when its frozen condition is true,
transfers its exact guard. There is no generated resource definition or scalar
field. At each backedge, a checked custody exchange consumes the current guard
when the new condition is true and restores the head occurrence directly.
Changing the index without the required mutex transition therefore fails,
even when the mutex ledger itself has not changed. Duplicate occurrences and
stale initializations or acquisitions are refused.

The public proposition `held(mutex)` lowers to a typed `SpecProposition::MutexHeld`
observation and then the selected protocol's Boolean condition. It is not a
reserved predicate atom. Its pointer expression keeps the ordinary definedness
obligations; facts do not redirect its lookup to an aliased mutex. Observing
heldness supplies no guard ownership and cannot authorize an unlock. Predicate
wrappers around `held` retain their resource-state dependency.

This form currently accepts scalar comparisons over C values for mutex guards.
Conditions such as `held(mutex)` cannot define their own ownership. Other
conditional loop resource clauses use the ordinary decided-condition rules.
The explicit named-resource form remains available and uses the same guard
ownership checks.

## Failure explanations are part of the design

Every implemented operation must have a corresponding human-facing failure
contract. Designing an acceptance rule without its refusal explanation is
incomplete work.

For an unmet proof requirement, use this information order:

1. The C source location and operation, plus the related contract/loop clause.
2. **Requires:** the exact Click proposition or resource clause, including access
   mode, arguments, binder identity, and relevant state when needed.
3. **Available:** a small relevant selection of facts/resources on this path.
4. **Why it does not suffice:** the specific mismatch, with its source origin.
5. A next investigation or proof step supported by the evidence, if one exists.

The requirement is written in Click terms, not replaced by an English paraphrase.
For a fact, print `Requires counter->value == completed`. For a resource, print
`Requires owns mutex_live(&counter->mutex)` (or the applicable `views` clause).
Ownership and a view must not print as the same obligation. Explanatory prose
follows only when it helps distinguish the required term from the available one.
Automatic lending, reborrowing, and framing may remain sophisticated internally;
their failures must expose the particular resource requirement they could not
satisfy. A checker limitation must be identified separately.

A printed binder such as `g` refers to the existing contract/proof binding, not
an invitation to declare a fresh resource with that name. When two resources
have the same printed arguments, retain the binder and source origin that
explain why only one can satisfy the obligation. A diagnostic that erases this
distinction is imprecise even if its resource type is correct.

Locations below are placeholders, not claims about current fixture line numbers.
Names must be taken from the user's program and contracts. Internal identities
may be displayed as local explanatory labels such as "the acquisition at line
18" when ambiguity requires them; raw ledger IDs are not the primary message.

### Access without protected ownership

```text
Cannot verify this write at counter.c:<line>:
    counter->value = counter->value + 1;

Requires owns counter->value
Available: owns u: mutex_use(&counter->mutex)
That permission keeps the mutex alive; it does not give access to its payload.
The counter_state resource that owns this field is protected by counter->mutex.
```

Do not say "you forgot to lock" unless the evidence supports that diagnosis.
The code could already have acquired the lock while the proof still holds a
folded resource. In that case, identify that resource and suggest unfolding it
only when its selected body actually supplies the required ownership.

### Unlock with a guard still inside a wrapper

```text
Cannot verify pthread_mutex_unlock(&counter->mutex) at counter.c:<line>.

Requires owns mutex_guard(&counter->mutex)
Available: owns held_state: holding(counter)
The selected Holding arm of held_state contains the required guard.
Unfold held_state before this call.
```

The implemented unlock diagnostic now leads with
`Requires owns mutex_guard(&counter->mutex)` when the acquisition is absent,
already consumed, or still packaged in a resource. It does not yet inspect
wrappers to suggest an unfolding step. If both guard and protected instance
are unavailable, it reports the guard first.

When the guard is available but the protected instance is not folded, the
message instead names the exact resource application, for example
`Requires owns counter_state(counter)`, and identifies it as the instance
selected at `pthread_mutex_init`. It does not print internal instance numbers
or require the instance's historical model-field values. The kernel still
checks the selected instance identity; another instance of the same resource
cannot satisfy the obligation. Source binder names and declaration locations
remain future diagnostic work.

Only make this suggestion when the `Holding` arm is established. Otherwise the
missing requirement is the model/branch fact selecting that arm, not an
unconditional instruction to unfold.

### Missing restored invariant

```text
Cannot return counter_state to counter->mutex at counter.c:<line>.

Requires counter->value == completed
Available: counter->value == previous + 1; completed == previous
This path updates the C counter but has not established the matching
contribution update required by counter_state.
```

These available facts must be actual checked facts, not a guessed explanation.
The report names the invariant clause defining the equality. It does not
automatically recommend weakening that invariant or changing the C program.

### Destruction before a worker's use ends

```text
Cannot verify pthread_mutex_destroy(&counter->mutex) at counter.c:<line>.

Requires owns mutex_live(&counter->mutex)
Unavailable while borrowed: mutex_live(&counter->mutex)
Outstanding use: mutex_use(&counter->mutex), lent to second at pthread_create(...)
This path has joined first, but has not recovered second's use permission.
```

This can indicate a C lifetime bug or missing join/resource-transfer evidence.
Report the distinction as unresolved until the proof establishes which it is.

### An observation from an earlier acquisition

```text
Cannot establish counter->value == saved at counter.c:<line>.

Requires counter->value == saved
Earlier fact: counter->value == saved, at the read before unlock at counter.c:<earlier line>
That fact describes the earlier state, not the current counter->value.
The mutex was released and acquired again; another worker may have changed it.
```

A historical fact remains true about its original read. Do not report that the
fact itself became false or was arbitrarily erased.

### A contract that promises the same guard

```text
Cannot establish the return requirement for g in helper's contract.

Requires owns g: mutex_guard(mu)
Available: owns next: mutex_guard(mu)
g was consumed by pthread_mutex_unlock(mu) at helper.c:<line>.
next was produced by pthread_mutex_lock(mu) at helper.c:<later line>.
```

Whether the contract should describe replacement or the C should avoid releasing
the lock is a human decision. The diagnostic must explain the discrepancy first.

## Do not disguise every failure as a missing fact

The desired `Requires X` explanation applies to semantic proof obligations.
It is misleading for other failures:

| Situation | Required explanation |
| --- | --- |
| Bounded search did not find a proof | Name the remaining goal and relevant premises; say it is not yet proved, not false. |
| Click lacks the needed rule | State the unsupported operation and the valid proof obligation that cannot yet be represented or checked. |
| Verification exceeded a budget | Identify the operation/phase and budget; do not invent a missing program assumption. |
| Internal checker/certificate inconsistency | Identify a Click failure and preserve a reproducible case; do not blame the C program. |
| A counterexample is established | Show the admitted path and violated requirement, distinguishing symbolic evidence from an executed test. |

Preserving helpers now support abstract guard opening. The remaining limitation
on lock-changing helper contracts should eventually be reported along these lines:

```text
Cannot yet verify pthread_mutex_unlock(mu) at helper.c:<line>.
Available: owns g: mutex_guard(mu)
Click does not yet support consuming an acquisition across a helper boundary.
This is a verifier limitation, not a missing contract resource.
```

Printing `Requires false = true` as a substitute for that explanation is unacceptable.
Likewise, "resource transfer failed" or "protocol state mismatch" is useful only
as a secondary implementation label, after the program-level requirement.

Do not claim a necessary resource is absent from the entire state merely because
a tactic did not expose it. Distinguish absent, folded, borrowed away, associated
with another mutex, and associated with an earlier acquisition when the checked
evidence supports that distinction.

## Technical obligations behind the human interface

The kernel needs generative initialization identities tied to storage lifetimes,
fresh acquisition identities, checked use borrows, and a protected assertion held
exactly once. An abstract contract universally reasons about its input
identities. A call instantiates those identities with the caller's resources;
produced identities must be justified by checked transitions. Loop assertions
can existentially hide acquisition identity without hiding the obligation to
supply ownership.

On acquisition, shared protected memory is interpreted at a fresh state
satisfying its assertion. Old observations retain their old states. No
particular scheduler order is assumed. A member may constrain the fresh state
only through the control's checked invariant; possession of one member does not
expose the population total or payload.

Declarations should supply reusable, checked resource summaries so ordinary
calls and diagnostics visit the relevant inputs and effects, not every mutex,
resource, or historical state. Diagnostic witnesses retain source origins
when obligations/transfers are built. Rendering a message must not rerun search
or scan the whole project to reconstruct why a failure occurred.

The reference ownership-transfer rule is the
[Iris lock specification, slides 4–5](https://iris-project.org/tutorial-pdfs/lecture11-cas-spin-lock.pdf).
It separates the shareable lock description, exclusive lock token, and protected
assertion. Its basic interface does not include explicit destruction. The
lifetime borrows and initialization generations above are additional C-specific
obligations, not claims that the tutorial already proves Click's design.

## Review decisions and handoff criteria

The current design direction is:

1. Use the names `mutex_live` and `mutex_use`. Both have implemented preserving
   contract forms; mutable protocol transitions remain future work.
2. Keep the existing ownership-clause vocabulary. Do not introduce a `uses`
   keyword or a general protocol-effect annotation.
3. Permit automatic checked lending and reborrowing, provided a failure prints
   the exact Click resource or fact required and identifies a relevant blocked
   borrow when one exists.
4. Use preserved guard occurrences for continuity and consumed/produced guards
   for replacement. Do not add a separate surface continuity witness initially.
5. Lead semantic proof failures with `Requires <Click proposition or resource
   clause>`. English supplies context; it does not replace the obligation.

The remaining design work is the checked lifetime-borrow and abstract-identity
rules, including returned guards and conditional loops. Their implementation
must support these contracts without strengthening ordinary wrapper semantics
or granting current-memory facts from obsolete acquisitions.

Implementation of each remaining rule should come with the accepted contract
sketch, operation rules, and paired positive/negative examples for preserving,
acquiring, releasing, releasing/reacquiring, conditional loop ownership, worker
lifetime, returned guards that retain a use borrow, and stale observations. Each
negative example must pin the program-level obligation and its source location,
not just an internal error string. Verification, expansion/reverification,
profile, and audit must agree. The frozen C stays unchanged.

## Implemented use, guard, and lifecycle transport

### Lifetime holds and use borrows

The borrow ledger separates possession of a live share from permission to read a
resource description. A lifetime binding names the exact borrow, scope, share,
and backing occurrence; every use checks those identities against the current
ledger and participant. Holding a lifetime prevents scope closure and ownership
recovery. It grants no memory view, ownership, new share, or recovery right.
Transferring a share does not release its outstanding holds; ending a reborrow
stays blocked until they are released. View authorization and reborrow
rechecking share one possession check.

The mutex adapter lends one concrete initialization's `mutex_live` owner into
this ledger. It selects the exact owned occurrence and exchanges it for an owned
`mutex_use(mu)` resource. That resource's identity includes the exact borrow,
share, and initialization identity; two shares or initializations at the same
printed address are not interchangeable. It is unit and exclusive, with no view,
persistent core, memory permission, or `Count` observation. Ordinary exact
resource matching, framing, and consumption apply. Ordinary stable-view lending
still rejects mutex owners, a stable view cannot be converted to mutex use, and
a mutex reborrow cannot produce a stable view.

Reborrowing exchanges a parent use occurrence for a child that pins exactly the
supplying share and refers directly to the root borrow's escrowed owner, so a
nested helper's acquisition does not search the chain of parent scopes. The
child can acquire only that initialization; its holds keep every supplying scope
open. Ending a reborrow requires the lender's close right and the complete child
share, and restores only the pinned parent occurrence. Recovery requires the
matching borrow receipt, the whole root share, the lender's close/recovery rights,
and no outstanding hold or child scope; it returns the escrowed owner once. An
ended, pinned, or stale share cannot be revived by a leftover resource or by a
later child at the same address.

### Preserving use contracts

The surface form is `owns mutex_use(mu);`, as a direct clause or a named binder.
A helper receives and returns that permission without receiving lifecycle
ownership or an acquisition. A synchronous caller supplies it by lending an
owned `mutex_live(mu)` or reborrowing an owned `mutex_use(mu)`. The ordinary
contract planner selects the exact clause occurrence, performs the checked
exchange, keeps the caller's unrelated frame, retains entry and recovery
evidence, and restores the original source. Abstract lifecycle owners can be
lent too; their assumed identity is escrowed and restored, never replaced by a
concrete initialization.

Independent proof entry binds each `mutex_use` input to a caller-supplied root
with an abstract initialization description, no close or recovery right, no
view, and no memory access. Ordinary call sites never use this assumption rule
to satisfy a missing requirement. A preserving return requires the exact input
resource, its complete share, the checked borrow transitions connecting that
call's entry to its returned ledger, and no outstanding guard or child scope.
Missing authority is reported as `Requires owns mutex_use(mu)`. The
unary opaque-use path does not grant worker payload transfer. Typed
`mutex_use(mu, R(args))` permissions use the separately implemented
[shared-worker protocol](mutex-resource-contracts.md), including checked
create/join recovery.

When the caller has a concrete mutex ledger, the transfer also selects the
initialization-bound protected interface for the callee's permission; a
same-address permission from another initialization is refused. This metadata
grants no payload ownership and contains no observed payload values.

### Acquisition and initialization identities

Independent proof entry binds each direct `owns mutex_guard(mu)` input to a
fresh internal acquisition identity, and each direct `owns mutex_live(mu)` input
to a fresh initialization identity. A preserving return selects the entry
identity, so another guard or a reinitialized lifetime at the same address
cannot discharge it. Runtime acquisitions and initializations share private
allocators with these assumed inputs, so identifiers cannot collide. The binding
requires an actual, unique, unit owned occurrence and survives folding and
nested preserving calls. A description alone grants no ownership, does not
establish `held(mu)`, and does not initialize runtime storage.

The modeled `pthread_mutex_lock` selects an owned `mutex_use` occurrence when
present, validates its participant, live share, and initialization, and attaches
a lifetime hold to the new guard; otherwise the lifecycle-owner path applies.
Unlock consumes the guard, restores the invariant, and releases the hold. These
hold/release transitions are retained in the checked borrow-call evidence chain,
which must connect the exact predecessor and successor states.

### Protected-interface bindings

Runtime publication checks the selected resource's installed declaration and
the initialized mutex, and requires actual folded ownership of the instance
before moving it into escrow. The resulting interface records the resource
family, parameters, field schema, and mutex address, but not the instance binder
or observed field values. The mutex ledger keeps this interface bound to the
fresh initialization identity. Lock and unlock preserve the binding; destroy
removes it; publishing again at the same address creates a different binding.
Loop protocol continuity compares this binding, initialization, and heldness;
binding identity is compared in constant time.

### Balanced acquisitions in use helpers

A helper with `owns mutex_use(mu)` may lock and unlock that mutex. Lock creates
a fresh guard and a branch-local acquisition receipt and pins the use scope with
a lifetime hold. Unlock requires the actual guard occurrence and matching
receipt. Returning or throwing with an acquisition created by the current
participant is refused; a nested helper may still preserve its caller's guard.
This path grants no protected resource or payload observation, and `held` is
unavailable for opaque protocol inspection. Direct preserving lifecycle and
entry-guard contracts keep their restrictions on init/destroy and on replacing
an entry acquisition.

Every synchronous use call may acquire. The caller must supply an available
matching concrete initialization, or show that possible abstract entry guards
are separate. A guard-only footprint projection, computed once at entry,
includes guards hidden in wrappers and undecided match arms; runtime-created
receipts have their own indexed footprints. Unknown aliases are refused. Both
direct lock/unlock and modular use-call summaries invalidate the mutex's
representation bytes through an explicit runtime-authorized storage effect and
reject conflicting stable storage borrows.

### Named runtime binders

Runtime mutex binder schemas supply names and transfer roles to ordinary
call-map validation. Initialization consumes the named `state` input and
produces `lifetime`; destruction accepts that lifecycle name. Old `invariant`
input maps are rejected as unknown binders. Preserving named `mutex_live`,
`mutex_guard`, and `mutex_use` helpers use ordinary call maps; names are checked
references to raw owned authority, not field-bearing composite instances, and
primitive unfold is refused. A named lifetime can supply a use borrow and a named
use can supply a reborrow; the call restores the caller's original name after
recovery. See [the complete contract design](mutex-resource-contracts.md) for
the supported subset.

## Remaining gaps

The typed shared-worker counter and one-shot release/acquire publication
examples have landed. The [counter overview](https://github.com/clicklang/click/blob/master/design/concurrency-probes/README.md)
records exact contribution/credit accounting and hostile controls;
[publication](https://github.com/clicklang/click/blob/master/design/concurrency-publication/README.md)
records its release/acquire boundary. They are conditional on the modeled
runtime, not verification of pthread or a general atomic memory model.

Unary opaque-use helper restrictions above must not be read as restrictions
on every typed mutex permission. Current typed payload, helper, authority and
transfer rules belong to [Mutex resource contracts](mutex-resource-contracts.md).
Initialization and destruction can name their storage and protected state.
Extensions need exact acquisition and lifetime identity, current protected
observations, checked authority recovery, and bounded work. A condition
variable needs a checked release, wait, and reacquire protocol. Reader/writer
locks need shared-reader authority. Detached threads need a lifetime argument
beyond a parent join. Reclaiming storage requires evidence that no thread can
still access it. Any additional atomic order or operation needs a memory
model that accounts for interference and races. Deadlock freedom, fairness,
and termination each need a separate progress argument.
