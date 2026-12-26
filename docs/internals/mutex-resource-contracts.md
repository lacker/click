# Mutex operations as resource contracts

A caller should be able to replace a call to a verified locking helper with
a direct library call and use the same proof steps. The contract determines
which resources move. The runtime establishes when the transfer is safe.

The [selected interface](../reference/library/index.md#pthread-contracts)
declares all four mutex operations. The verifier implements named storage,
protected-state transfer across the full lifetime and synchronous helpers
that can forward an abstract payload. The [thread design](#threads-as-deferred-calls)
uses the same distinction between a contract and a runtime transition.
See [the implementation boundary](#current-boundary-and-implementation-sequence)
and [the concurrency model](concurrency-contracts-and-diagnostics.md#remaining-gaps).

This refines [Concurrency contracts and failure explanations](concurrency-contracts-and-diagnostics.md).

## Ordinary library contracts

### Verifier design check

This changes the fast part of [verification](verifier-design.md). Every
explicit call must check its transfers, including calls replayed by expansion.
There is no new tactic or search. Resolve a declaration once by callee identity.
At a call, index the supplied map by formal binder ID and the ownership context
by the selected actual ID. Read the associated type from that authority.
Look up protocol state by initialization ID, a hold by acquisition ID and a
completion by creation ID. Maintain outstanding borrow counts on the affected
owner so destruction need not enumerate borrowers. Check equality of supplied
arguments through the existing equality index.

Charge for the instantiated clauses, selected footprints and actual state
delta. Never walk all instances of a resource family, all aliases of a mutex,
or all children of a parent to fill in an argument. Measure deterministic work
for lock, rejected unlock and join at 1, 16 and 256 unrelated live objects,
then vary sibling shares of the same mutex and outstanding invocations of the
same worker. Hold the selected transfer fixed. Include missing and stale IDs
and replay the expanded proof with search disabled.

### One declaration for callers and execution

The runtime loads `library/c/pthread.interface.click` against its declaration-only
header. The C name table resolves the call. The interface supplies parameter
types, status guarantees and named transfers. The selected ABI supplies storage
size and alignment. The dependency identity includes the interface and the
synchronization specification.

A resource type can come from an earlier named input. `type_of(before)`
copies its resource family and captured arguments. A permission has an
associated type `payload`. The projection `type_of(access.payload)` denotes
that assertion. Neither projection reads protected memory.

```text
int pthread_mutex_lock(pthread_mutex_t *mu) {
    owns access: mutex_use(mu);
    produces guard: mutex_guard(mu);
    produces state: type_of(access.payload);
    ensures result == 0;
}

int pthread_mutex_unlock(pthread_mutex_t *mu) {
    owns access: mutex_use(mu);
    consumes guard: mutex_guard(mu);
    consumes state: type_of(access.payload);
    ensures result == 0;
}
```

The caller selects the permission. The associated type comes from its
authenticated initialization. Inside a unary helper the type stays abstract.
The helper can forward it with the guard. A helper that needs the fields
declares a concrete `mutex_use(mu, counter_state(p))`. Only the built-in
payload association is available today. User-defined associations such as
`type_of(container.element)` would need a declaration for that association.

Resolve the projection in two steps.

1. At declaration time resolve the input binder and association to stable IDs.
   Reject unknown associations, dependencies on outputs and cyclic definitions.
   The input type must declare the association. Renaming the binder changes
   neither the dependency nor the transition.
2. At application time authenticate the selected input, then substitute its
   resource declaration and captured arguments into every dependent clause.
   Capture them once at entry, including for a consumed input. A projection
   carries no occurrence ID, observed fields or ownership. Check each actual
   instance against the resulting type by ordinary resource matching.

For example, lock with `u: mutex_use(&a->mu, counter_state(a))` produces
`counter_state(a)`. Unfolding, incrementing and folding can produce a different
instance of that type. Unlock accepts that replacement. Supplying
`counter_state(b)` requires establishing that the arguments agree. Even if
two mutexes protect the same type with equal arguments, their guards cannot
be exchanged. The type answers *what must be returned*. The acquisition
answers *which hold can be ended*.

Initialization derives the association from the selected folded input and
records it on the fresh lifetime. A use borrow inherits it. Destruction
projects it from the consumed lifetime before retiring the initialization.
Keep three cases distinct.

- **Known payload.** A typed permission exposes the authenticated type. A
  lifecycle owner can supply it through the usual checked borrow.
- **Opaque payload.** A separately checked unary helper cannot inspect the
  payload. Balanced calls may carry it abstractly with the hold and return it
  unchanged. Omitting a name cannot discard ownership or prove emptiness.
- **Empty payload.** Initialization without a deposit selects the empty
  assertion. Its transfer has no instance to bind. Preserve existing guard-only
  proofs. An explicit empty resource with its own identity still transfers
  normally.

### What a trusted transition contributes

A declaration describes the public transfer. A selected runtime rule justifies
it. Link the rule to the checked declaration by operation and formal IDs.
Only the trusted interface can introduce such a rule. A user writing the same
clauses must prove them. The rule and ordinary call machinery construct one
successor together. Applying a postcondition after the rule has already minted
its outputs would duplicate ownership.

| Ordinary call machinery | Synchronization rule |
| --- | --- |
| Check argument types, storage and named transfers. | Establish a fresh initialization and retain its storage dependency. |
| Instantiate the state type and bind the produced instances. | Establish a fresh hold and expose the protected instance with valid observations. |
| Check the folded replacement and consume the selected inputs. | End that exact hold, deposit the replacement and forget released memory. |
| Bind the returned storage and state. | Require complete recovery of use authority and retire the initialization. |

Keep the existing release-time memory effect. Derive the footprint while the
releasing thread still owns the payload. A helper summary must preserve the
same forgetting at its call effect point. Acquiring a fresh instance cannot
make an old read current. A projection alone never authorizes depositing a
borrow, extending a storage lifetime, or manufacturing a guard.

## Threads as deferred calls

Consider two successful calls of the same worker followed by joins in reverse
order. Each call has its own inputs, entry observations and eventual outputs.
The parent may use the second result after the first join. It still owes a
join for the first child. A contract indexed just by worker name, argument
address or handle slot cannot express this distinction.

The kernel already does much of this. In `src/kernel/functions.rs`,
`suspend_verified_worker` uses ordinary verified function application.
In `src/kernel/threads.rs`, `ThreadContext::join` looks up one completion
right and composes its outputs with the current parent. The proposal exposes
that same right through contracts. Keep one owner for it throughout. A
contract binder refers to the existing right and cannot create a second one.

Represent a successful invocation by a linear completion resource. It binds a
fresh creation identity to a checked worker invocation, including termination
evidence, captured arguments, outstanding loans and the deferred result.
The handle value identifies the invocation. The right to collect it belongs
to the resource. Copying the handle preserves the identity and leaves exactly
one right. Reusing the output slot cannot retarget an earlier right.

| Outcome | Effect on the parent |
| --- | --- |
| Create returns zero | Store the handle, transfer the worker's inputs, retain the parent's shares and produce one completion right. |
| Create returns nonzero | Leave task ownership and earlier children unchanged, issue no right and forget the old contents of the handle slot. |
| Join succeeds | Consume the matching right, return that child's loans and apply its checked output delta and postconditions once. |

In schematic contract notation, let `call` be the verified application of
`worker(arg)` at creation. These clauses describe effects, not executable
calls or accepted syntax.

```text
create, result == 0
    suspend call;
    produces child: completion(*out, call);
create, result != 0
    preserves inputs(call);
    forgets *out;

join, result == 0
    consumes child: completion(handle, call);
    collect call;
```

Here `*out` in the success output denotes the newly stored handle. At join,
`call` is bound by the selected completion. It is never reconstructed by
evaluating `worker(arg)` again. Collecting makes the worker's guarantees
available even when the pthread result pointer is null. The worker's C
return value and the status returned by join remain distinct.

For example, the worker in `examples/concurrency-fork-join/fork_join.click`
consumes an output range and produces a folded `filled_range`. In the
following transfer sketch, `A` and `B` stand for disjoint jobs. The table
tracks only their output resources and completion rights.

| Program point | Parent owns |
| --- | --- |
| Before either call | Writable ranges A and B |
| Create A succeeds | Completion A and writable range B |
| Create B succeeds | Completion A and completion B |
| Join B | Completion A and `filled_range` for B |
| Join A | `filled_range` for A and `filled_range` for B |

If create B fails, the parent instead keeps completion A and writable range
B. It can fill B itself while A runs. Joining A must preserve those writes.
A helper that accepts only a C handle cannot justify either join. Its
contract must also receive the corresponding completion.

Two general contract operations are needed here.

1. **Choose transfers by result.** Evaluate the C arguments once and check
   the worker preconditions and writable, disjoint handle slot before the
   call. Until the status is known, allow only effects valid in both outcomes.
   A named success output becomes usable only on the success path. Preserve
   changes to unrelated locals made before the branch. Failure of a second
   create never cancels the first.
2. **Defer and collect a checked invocation.** Use ordinary worker contract
   application to prepare the transfer. On success reserve the child's
   resources and withhold its postconditions. At join apply the selected
   delta to the *current* parent. Restoring the creation-time snapshot would
   undo intervening parent writes and could resurrect another child's loans.
   Keep shared observations subject to interference. Recovering all shares
   permits destruction but proves no particular final counter value.

A preserving helper or loop must return the same completion right. A joining
helper must consume it and expose the corresponding outputs. Packaging the
right must retain every loan and scope dependency. Reject a second join via
a copy, early use of worker outputs, or return with an unaccounted child.
Initially retain the [modeled pthread restrictions](../../src/languages/c/modeled_pthread_spec.md),
including a direct verified terminating worker, null attributes, a null join
result slot and a unique joining parent. This design adds no progress or
deadlock guarantee.

## Migration and acceptance tests

1. **Shared binders.** The parser builds the runtime declarations once in
   `src/surface/parser/transfers.rs`. Both call paths use
   `FunctionContractInterface::explicit_call_bindings`. The parser tests
   rename inputs and outputs and reject invalid dependencies, signature
   changes and transfers incompatible with the selected operation.
2. **Acquire and release.** The original typed and unary helpers coexist
   with `mdtests/type_of_abstract_forwarder.md`. The caller may replace
   the folded instance. `mdtests/type_of_input_transfer.md` exercises the
   same type projection outside the mutex protocol. The expansion tests
   replay the explicit selections with search disabled.
3. **Lifecycle.** `mdtests/named_memory.md` uses named memory in ordinary
   functions. `mdtests/named_storage.md` selects the returned storage for
   another initialization. `mdtests/type_of_lifecycle.md` carries a
   replacement through destruction and then uses an empty mutex.
4. **Expose deferred calls.** Migrate create and join together. Preserve
   `mdtests/modeled_pthread_second_failure_requires_join.md`,
   `mdtests/modeled_pthread_copied_handle_join_twice.md` and
   `mdtests/modeled_pthread_two_create_reverse_join.md`. Add a helper that
   returns a completion right and another that collects it. Exercise a loop
   carrying the right and reject a path that silently drops it.

Each stage should remove the superseded path. Keep public names in the
interface, explicit selections in expanded proofs and synchronization
identities in the kernel. Atomic publication can migrate independently.

## Ordinary contracts determine the proof interface

The public name of an output comes from its contract. If the contract
says `produces item: R`, a proof can say `let { item: x } = step(...)`.
The caller chooses `x`. The C result has a separate slot.

The standard runtime contracts choose the names below. User-defined contracts
may choose different binder names for the same resource types.

| Contract binder | Resource | Meaning |
| --- | --- | --- |
| `lifetime` | `mutex_live(mu)` | Exclusive lifecycle authority for one initialization, including responsibility for destruction. |
| `access` | `mutex_use(mu)` | Permission to use that initialization while its lifetime is guaranteed. |
| `guard` | `mutex_guard(mu)` | Ownership of one particular acquisition. |
| `state` | The user-defined protected resource | Ownership of the protected data and its currently observed values. |
| `storage` | Existing exclusive memory authority for the mutex representation | Storage consumed by initialization and recovered by destruction. |

The last row uses the ordinary memory clause `storage: *mu`. It requires
one selected owned segment covering the representation. A caller can also
leave that selection implicit.

## The invariant association

An *invariant* is the assertion that must hold whenever the mutex is unlocked.
A `state` instance owns resources satisfying that assertion. For example,
`counter_state(counter)` specifies the family and arguments of the protected
resource. Its observed fields belong to a particular instance.

The unary `mutex_live(mu)` and `mutex_use(mu)` forms retain this association
internally. An independent helper can use `mutex_use(mu, counter_state(p))`
to describe a payload it will inspect. See
[Resource arguments and mutex associations](resource-parameters.md).

## The four runtime contracts

The [interface](../reference/library/index.md#pthread-contracts) gives
the declarations. In this table `P` stands for the associated resource
assertion. If initialization deposited nothing, `P` is empty and there
is no separate `state` transfer.

| Operation | Required inputs | Produced outputs |
| --- | --- | --- |
| Initialize | Consume `storage` and folded `state: P`; require alignment and valid initialization arguments. | `lifetime`; the protected state is placed under the mutex. |
| Lock | Preserve `access` for this initialization. | A new `guard` and freshly observed `state: P`. |
| Unlock | Preserve `access`; consume the matching `guard` and restored folded `state: P`. | No new resource. |
| Destroy | Consume `lifetime`; require every use borrow recovered and no outstanding acquisition. | `storage` and folded `state: P`. |

### Initialization

When depositing a resource, the caller must own the folded state matching its
checked resource declaration. Initialization establishes the association from
that input and the selected mutex, and gives it a fresh initialization identity.
A resource definition or an association alone supplies no ownership. An
ordinary resource needs no mutex-specific member to be associated. Typed use,
acquisition, release, and helper calls retain and check that authenticated
association.

Consuming storage removes ordinary write authority over the initialized mutex
representation. It does not consume ownership of the surrounding allocation
or unrelated fields. The lifecycle resource retains the storage dependency;
it cannot outlive the allocation or local object containing the mutex.

A named segment selects its exact owned occurrence at initialization.
Destruction can bind the returned storage under a new name. While the
mutex is live, exclusive ownership of those bytes is unavailable. This keeps
every write and every transferred footprint off them, in this thread and in
any thread the mutex is shared with. A worker writing protected memory reached
through a pointer into another object therefore needs no separation premise
(`mdtests/mutex_protected_pointer_write.md`), and a contract input's mutex
storage is not checked against the body's writes. Freeing or reallocating the
allocation, and a store or call that needs the bytes, report the live mutex
rather than the missing ownership.

Automatic storage is owned by its scope rather than by a resource, so there
is nothing to consume. Its initialization keeps a write reservation in the
ledger instead, which refuses stores and transferred footprints that may reach
it. No resource can be folded over automatic memory, so a deposited protected
resource cannot carry it either. Allocation-lifetime protection, retirement
refusals, and scope-end checks are unchanged for both kinds.

### Acquisition

The guard records a fresh acquisition of this initialization. The state grants
payload ownership; the guard by itself does not grant access to the payload.
The pair carries a checked association with the same protocol and acquisition.

Observed fields are fresh on each acquisition and constrained by `P`. Earlier
observations remain descriptions of earlier states, not facts about current
memory. Reusing a local name must not reuse an old observation identity.

The use permission survives the call. The guard retains a lifetime dependency
until release, so returning from the lock call or an acquiring helper does not
make the initialization destroyable. This escaping dependency is part of the
contract transfer, not a source-level continuity witness.

### Release

Release requires the actual acquisition authority and a restored folded
instance of the associated assertion. Values may have changed while held;
they must satisfy the resource's invariant when returned. A same-address guard
from another acquisition, or a same-family state for different parameters,
cannot substitute. Outstanding payload borrows must end before release.

Folding a wrapper around the guard does not release the mutex. The wrapper
must expose the required authority through ordinary resource operations.
Likewise, renaming a local binder has no effect on acquisition identity.

### Destruction

Lifecycle authority is exclusive. All borrows and guard holds must be discharged
before it can be consumed. Destruction returns the protected resource and raw
mutex storage; freeing the allocation is a separate operation.

If the mutex has been shared, destruction cannot revive the values originally
supplied at initialization. Its returned state is constrained by the invariant
and any separately established guarantees, not by stale observations.
Reinitializing the same address creates a different initialization.

An empty mutex follows the same protocol with the empty protected assertion.
There is no payload ownership to expose. The empty assertion has no
instance binder. A declared resource with an empty body remains an instance.

## Call syntax follows from those contracts

With an available named use instance `u`, ordinary named input and output
transport follows the library declaration.

```text
let { guard: g, state: s } =
    step(pthread_mutex_lock, { access: u });

// Unfold s, verify the C operations, and restore the folded state.

step(pthread_mutex_unlock, {
    access: u,
    guard: g,
    state: s
});
```

The input map names owned resources. The output pattern names produced
occurrences. The interface supplies the formal names `guard` and `state`.
The C result has its own slot.

For initialization, `owns bytes: *p` names an ordinary segment. This
excerpt from `mdtests/named_storage.md` shows the same returned storage
selected again.

<!-- verified-example: mdtests/named_storage.md -->
```click
    let { lifetime: live } = step(pthread_mutex_init, { storage: bytes });
    let { storage: released } = step(pthread_mutex_destroy, { lifetime: live });
    let { lifetime: second } = step(pthread_mutex_init, { storage: released });
```

For a typed deposit, `mdtests/type_of_lifecycle.md` names the state when
the mutex is destroyed. Both storage and state can be selected in the same
output pattern. The use borrow from a named lifecycle selects that exact
initialization. An exported guard keeps the borrow outstanding.

## Preserving, replacing, and packaging resources

An ordinary helper with `owns guard: mutex_guard(mu)` preserves that acquisition.
Unlocking and relocking cannot satisfy that promise. A helper that replaces an
acquisition must consume an input guard and produce a new output guard, just
as it would replace any other resource occurrence.

User-defined wrappers may package a guard and protected state together. They
may also package lifecycle or use authority subject to the ordinary lifetime
rules. Folding a wrapper changes the presentation of owned resources; it does
not initialize a mutex, acquire it, grant access, or discharge a borrow.

The selected runtime supplies the default contracts. User-defined helpers can
use the same clauses and binding machinery. Trusted code remains responsible
for the actual mutex transition, fresh identities, interference, and storage
effects; it must not bypass ordinary resource input/output validation.

The current modeled runtime assumes successful valid operations under its
checked preconditions. These sketches do not prove the operating system's
implementation, absence of deadlock, or termination. A runtime profile that
models failure or a future try-lock operation needs outcome-dependent resource
contracts: failure cannot produce a successful acquisition's guard or state.
The status result and resource outputs must describe the same outcome.

## Failures should name the missing requirement

Missing authority should use existing Click resource terms:

```text
Requires owns mutex_use(mu)
Requires owns mutex_guard(mu)
Requires owns counter_state(counter)
Requires owns mutex_live(mu)
```

An association mismatch should identify the supplied authority and its
protected resource, alongside the required resource such as
`counter_state(counter)`. Matching by address must not suppress this failure,
and a separate description argument must not be offered as a repair.

Where a supplied occurrence is incompatible, identify it and its source: the
required entry guard versus the newly acquired guard, or the lifetime whose
borrow remains outstanding. Do not invent a `not_held` fact just to phrase a
protocol failure as a missing proposition. Report the outstanding resource or
borrow and its source location. Distinguish an unsupported contract form from
missing ownership.

The checker may track generations, receipts, and borrow identities internally.
Ordinary diagnostics should name the relevant Click resources and binders,
not expose those implementation structures.

## Current boundary and implementation sequence

`ThreadRuntimeBinding::declare` links the lowered contract to the selected
transition. Runtime declarations cannot run as opaque extern contracts. A
projection names a formal binder ID. The application retrieves the family and
captured arguments from the selected occurrence. The transition establishes
the actual ownership and records the acquisition or initialization.

<!-- verified-example: mdtests/type_of_lifecycle.md -->
```click
    let { lifetime: live } = step(pthread_mutex_init, { storage: bytes, state: before });
    let { guard: g, state: prior } = step(pthread_mutex_lock, { access: live });
```

For an empty mutex, initialization has no state input:

<!-- verified-example: mdtests/mutex_helper_transfers_unary.md -->
```click
let { lifetime: lifetime } = step(pthread_mutex_init);
```

An omitted state input initializes an empty mutex; it does not infer or deposit
an owned resource from any declaration.

The kernel applies those maps and binds the output to the actual
owned initialization. Named preserving `owns life: mutex_live(mu)` and
`owns g: mutex_guard(mu)` helpers are implemented. Names select exact authority;
they have no fields or body to unfold. Checked preserving calls reconnect each
name only to the same returned authority. Old lifecycle names fail after
destruction and reinitialization at the same address.

Direct unary preserving `mutex_use` contracts support balanced opaque
lock/unlock, exposing no protected state. Named use inputs are supported:
`owns access: mutex_use(mu)` accepts an explicit named use or lifecycle authority.
The call borrows the selected authority, binds a scoped callee use permission,
and restores the caller's original authority and name after checked recovery.
Nested reborrows select the same exact source; matching only the mutex address
cannot substitute a sibling permission.

Typed permissions also identify the protected resource with
`mutex_use(mu, counter_state(p))`. Their runtime acquisition returns a fresh
state, and release accepts a restored replacement instance of that same type.

Unlocking forgets the memory the released instance owns, so that a thread
caches nothing about protected memory while it does not hold it. The
footprint is derived at release, while the thread still owns the instance and
its memory names the footprint exactly. Inside a contract call, a helper's
release and a typed use's forgetting derive it at the call's entry, which the
callee's effects leave the protected footprint unchanged at, and their memory
is a step of the call's one effect point
(`mdtests/a_helper_released_pointer_footprint_stale_read_is_rejected.md`); a footprint the derivation cannot name
forgets every cell the thread does not keep owning. Acquisition then changes
no memory: it mints the fresh instance, and its unfolding names the protected
memory again. The protected resource may own named children, and its
footprint may depend on memory, such as a vector reached through a pointer
cell. Field schemas must not be matched, conditional, recursive or
witness-bearing. `mdtests/mutex_protected_named_child.md` acquires a named
child, and `mdtests/mutex_protected_pointer_footprint_stale_read_rejected.md`
refuses a value read through a pointer in an earlier critical section.

### Acquiring and releasing helpers

A verified helper can expose those transfers in an ordinary contract:

<!-- verified-example: mdtests/mutex_helper_transfers.md -->
```click
void acquire(struct counter *p) {
    owns access: mutex_use(&p->mu, counter_state(p));
    produces guard: mutex_guard(&p->mu);
    produces state: counter_state(p);
}

void release(struct counter *p) {
    owns access: mutex_use(&p->mu, counter_state(p));
    consumes guard: mutex_guard(&p->mu);
    consumes state: counter_state(p);
}
```

The `mdtests/mutex_helper_transfers.md` executable example includes their
proofs, nested wrappers, and callers. It uses ordinary named call maps:

<!-- verified-example: mdtests/mutex_helper_transfers.md -->
```click
let { guard: acquired, state: contents } = step(acquire, { access: permission });
step(release, { access: permission, guard: locked, state: contents });
```

The output names belong to each contract. A wrapper may rename them, and its
proof may name the actual acquisition differently from its declared output.
Neither renaming nor a `produces` clause creates authority. The acquiring body
must establish the real acquisition and the owned protected state. The
releasing body must discharge the acquisition's lifetime hold by unlocking;
dropping its visible guard resource does not establish `consumes`.

Independent helper entry ties permission to one rooted input use authority.
Return checks tie the exported guard to that exact root and initialization.
A caller summary applies the checked acquire/release exchange in the caller's
scope, preserving its original use or lifecycle source. This keeps an exported
guard's lifetime dependency alive across nested synchronous calls. A preserving
`owns guard` contract still returns the exact entry acquisition; unlock followed
by relock cannot satisfy that promise.

The initial helper subset has one directly named preserved use input, one
produced or consumed guard, and, for typed use, one matching protected-state
transfer. Viewed or conditional resource clauses and additional mutex protocol
transfers are outside this subset. Empty-mutex helpers can use unary
`mutex_use(mu)` without a state clause; they cannot stand in for a typed
transfer that must restore exposed protected state. Helper transfers accept
only unconditional leaf resources with fixed memory footprints; runtime typed
use also accepts named children and memory-dependent footprints. These
transfers are synchronous and stay on the same thread. They do not permit moving pthread guard ownership to a worker.

A worker created with `pthread_create` under `runtime "modeled-pthread"`
receives its preserved `mutex_use` the same way, as a borrow split from the
parent's `mutex_live` or retained use share, so the parent keeps a retained
share and may lock while the worker is pending. `pthread_join` returns only
that borrow: it ends the worker's scope, rejoins the shares, and restores the
parent's source, `mutex_live` once the last worker has joined. The worker's
preserved use fact is a borrow of that source and is not composed into the
parent's frame, so after join the parent holds exactly what it held before
the create, and a plain lock, a further create, or destroy proceeds with no
use fact left behind. `mdtests/modeled_pthread_lock_after_join.md` is the
regression.

A releasing helper can modify the payload and deposit a replacement instance.
Its summary must forget earlier field and memory observations consistently
with that mutation. Acquiring again does not recover an old value merely
because the proof reuses a resource type or name.

### Remaining boundary

An acquiring or releasing helper can pair its guard with
`type_of(access.payload)` in the same direction. Its body proof uses an
opaque permission. Its caller instantiates the ordinary guard transfer
from the selected authority and checks the folded instance. See
`mdtests/type_of_abstract_forwarder.md`. A helper that creates or retires
a lifetime still needs a broader protocol. Direct `pthread_mutex_t *`
parameters work in `mdtests/mutex_helper_transfers_empty.md`.

The acceptance boundary includes independently checked bodies and call
certificates, missing lock/unlock rejection, stale acquisition and observation
rejection, and refusal to destroy while acquisitions or use borrows survive.
Preserve existing C as the regression boundary. Do not rewrite C into a more
convenient proof shape.

Exact shared-counter accounting, richer protected-resource composition, and
atomic publication remain separate work in the concurrency roadmap.

## Ordinary memory helpers under a held lock

A synchronous helper may receive memory exposed by unfolding the protected
state, using an ordinary `owns` or `views` contract. It need not receive the
mutex guard when it does not perform a mutex operation. Argument binding and
summary recovery preserve the caller's protocol ledgers, including folded
guards and opaque acquisition receipts. A live mutex's storage is owned by no
one, and automatic storage stays reserved, so absence of a protocol clause does
not authorize reinitialization or raw writes to a live mutex.

The worker admission restriction remains separate: this change does not relax
suspended-worker protocol transfer or stateful population confinement.
`mdtests/mutex_population_body_helper.md` and
`mdtests/mutex_guard_frames_ordinary_call.md` exercise ordinary helper framing.


## Authority-bearing controls

A mutex protecting a population protects an ordinary control that owns the
population's authority; no mutex rule refers to populations. The control
declares a
proof field so that it is a named instance, which the initialization `state`
binder requires:

<!-- verified-example: mdtests/authority_mutex_control_deposit.md -->
```click
resource control(obj: struct object*) {
    field refs: int32;
    owns obj->refs;
    owns authority(reference(obj));
    fact obj->refs == refs;
    fact refs == count(reference(obj));
}
```

The creator establishes the authority, folds the control, and deposits it at
initialization. Locking returns the same control with the acquisition guard.
Inside the critical section the returned authority permits member changes and
count observations. Unlocking requires the control folded again under the
deposited binder, with its facts true at the current population total.
Destruction returns the control.

While the control is in the mutex, its authority is in no thread's resource
context. A member held outside the mutex therefore grants no count
observation, and no thread can change the population. Locking a different
mutex returns no control, and an earlier initialization's lifetime cannot
destroy a later one. The same control also works sequentially with no mutex.

The regressions are `authority_mutex_control_deposit.md`,
`authority_mutex_control_sequential.md`,
`authority_mutex_control_unlock_open_rejected.md`,
`authority_mutex_control_bad_increment_rejected.md`,
`authority_mutex_member_alone_rejected.md`,
`authority_mutex_control_wrong_mutex_rejected.md`,
`authority_mutex_control_stale_initialization_rejected.md`, and
`authority_control_instance_duplicate_authority_rejected.md`.

The acquiring and releasing helpers described earlier on this page also carry
an authority-bearing control. Click admits exactly that contract shape: one preserved typed `mutex_use`, one produced or consumed guard, and
the matching protected state, with no other clause. The caller applies the
checked runtime exchange, so the control moves between the mutex and the
caller without any population change. Each acquisition returns a fresh
instance whose fields are unknown. The control's facts tie it to the current
population total, so a count observed before an earlier critical section
remains historical. The regressions are `authority_mutex_control_helpers.md`,
`authority_mutex_control_helper_stale_count_rejected.md`,
`authority_mutex_control_helper_missing_state_rejected.md`, and
`authority_mutex_control_helper_wrong_mutex_rejected.md`.

A helper's own proof may also open the control it acquires. The typed lock
enters the control's population into that proof with a fresh total, bounded
below only by the members the helper already owns and carrying no creator
right. A proof enters each population at most once, so a second acquisition
in the same helper is refused rather than allowed to reuse the first total.
Under that authority the helper may observe the total and use `create`
or `destroy` to change membership. Its contract keeps one preserved typed `mutex_use` and declares at
most one member effect, a `consumes` or `produces` of one member of the
acquired population. At return, the checked births and deaths under the
acquired authority must equal that declaration exactly: an undeclared change,
a declared death that was not spent, and a member of a population the helper
never acquired are each refused. Births and deaths are the only events that
change the recorded total, and both need the authority, so the change stays
authentic after unlock returns the authority to the mutex. The caller applies
the declared member effect to the population held by the mutex. The
regressions are `authority_mutex_control_helper_open.md`,
`authority_mutex_locked_release.md`,
`authority_mutex_locked_release_unspent_rejected.md`,
`authority_mutex_locked_release_other_population_rejected.md`,
`authority_mutex_locked_release_stale_rejected.md`,
`authority_mutex_locked_undeclared_birth_rejected.md`, and
`authority_mutex_locked_reacquire_rejected.md`.

A locked helper may also run as a `pthread_create` worker, and several may be
outstanding at once. Create lends no authority; each worker's declared change
applies at its join, and the parent cannot count the population until then
(the [worker authority protocol](worker-authority-protocol.md#workers-that-lock-the-populations-control)).
The regressions are `authority_mutex_locked_workers.md`,
`authority_mutex_locked_workers_reverse_join.md`,
`authority_mutex_locked_workers_parent_lock.md`,
`authority_mutex_locked_workers_pending_count_rejected.md`,
`authority_mutex_locked_workers_stale_rejected.md`, and
`authority_mutex_locked_workers_destroy_before_join_rejected.md`.

A locked helper may declare one member effect per population whose control it
acquires, such as a retain that consumes a `permit(obj)` and produces a
`reference(obj)`. A proof that holds only a typed `mutex_use` share may call a
locked helper: the call enters the escrowed populations into that proof with
fresh totals, as a lock would, and the proof's exit check compares its own
declared change with what the calls changed. `examples/shared-refcount` uses
both, with a stated cap on references that bounds the retain's increment.
