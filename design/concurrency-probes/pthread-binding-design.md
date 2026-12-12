# Pthread calls as ordinary checked C steps

The modeled binding and [frozen parent proof](../../examples/concurrency-fork-join/)
are implemented. This record explains the checked create/join rule and its
trust boundary. Click's built-in `<pthread.h>` and the
[modeled pthread specification](../../src/languages/c/modeled_pthread_spec.md)
are the interface: a proof holds for any C library that implements them, and
Click does not import or verify a platform's pthread headers or runtime.

## Selecting the worker

The [fork/join sidecar](../../examples/concurrency-fork-join/fork_join.click)
uses ordinary `step()` and `branch` on the C control flow. The callee at
creation is `pthread_create`. The worker is a separate function argument.
Resolve the direct designator to the verified worker contract and its
termination evidence. Instantiate that contract at the evaluated argument.
For `fill_range`, the worker views its stack job and owns just the selected
output interval. The parent must keep that storage live until join.

## The checked transition

Each recognized creation has an immutable event identity. Record the source
call, modeled runtime binding, selected worker and termination rules,
evaluated C arguments, task bindings, handle output location, and fresh status
value.
Evaluate C arguments once with the ordinary expression engine. Pointer/handle
stores must use its normal authority and alias checks.

| Outcome | Parent authority | Handle and completion | Worker facts |
| --- | --- | --- | --- |
| `rc != 0` | Original task authority and loans remain unchanged. | No child or completion right. Handle output is not usable as a new child handle. | None. |
| `rc == 0` | Suspend exactly the task's ownership and loans; havoc its mutable footprint. | Store a symbolic pthread value and bind it to one fresh completion right in this parent. | Retained behind that right. |
| Matching join | Recover only that child's returned authority and close its loans against the current ledger. | Consume the right once; return zero under the scoped runtime assumption. | Publish the child's checked postconditions with current observation support. |

"Unchanged" in the failure row describes task authority, not a guarantee about
the handle output bytes. Conservatively treat those bytes as unspecified on
failure unless the locked runtime specification establishes a stronger fact.
Check writable authority for the output slot before either outcome; do not
allow it to overlap the worker's borrowed or transferred footprint.

The create operation must check that the success task is valid whenever
success is possible. An invalid worker/precondition cannot be hidden by
choosing the failure outcome. Likewise a proof cannot simply assume success:
it must cover both possible statuses unless checked runtime evidence narrows
them. Failure changes no task authority and creates no child.

Start makes initialized borrowed job fields available to the worker under the
selected runtime specification. While it runs, exclusive transfers exclude
parent access and views forbid all conflicting writes and lifetime endings.
Join makes that worker's completed effects available. This reasoning covers
arbitrary compatible interleavings without enumerating schedules. It does not
establish scheduler fairness or unqualified pthread termination.

The valid-join-success assumption is explicit in artifact/audit metadata:
this parent's unique, live, joinable child, the exact terminating worker,
no detach, cancellation, competing join, or self-join. Unsupported APIs must
not acquire an external-call fallback that bypasses these checks. Keep this
runtime assumption distinct from the worker's proved termination.

## Handles are values; completion is authority

A copied C handle can identify the same child. It creates no second right.
Join through either checked copy consumes the one registry entry; another
join through either copy fails. Reusing the handle variable for another
creation cannot retarget an older copy or overwrite the older right.

Bind through the symbolic value and its creation generation, not the spelling
or address of the handle variable. Ordinary value-preserving copies and
checked aliases retain the association. An integer literal, arithmetic guess,
user-defined token, or merely equal machine representation cannot issue a
right. The initial binding refuses operations that lose the required identity.
Runtime reuse of a numeric representation after join must not revive a stale
handle. Certificate validation checks creation identity as well as C value.

A join needs no user-written completion argument. It resolves the evaluated
C handle through the indexed binding and checks that the right is live in
this parent and on this path. Child rights cannot escape through an ordinary
function contract in the first slice. A function may return only after its
children have been joined; scope exit separately checks every borrowed local.

## Delayed tests and branch continuations

The status is a C value. The
[delayed create](../../mdtests/modeled_pthread_delayed_create.md) and
[disjoint store](../../mdtests/modeled_pthread_disjoint_pending_store.md)
examples allow independent work before the source tests it. Until that
test establishes success, the parent cannot join the proposed child or
assume the worker's result. The parent also cannot assume failure to
justify access to possibly transferred memory.

A [copied handle](../../mdtests/modeled_pthread_copied_handle.md) can join
the child. A [second join](../../mdtests/modeled_pthread_copied_handle_join_twice.md)
through either copy must fail. Keep evidence keyed by creation identity
so delayed tests do not require enumerating unrelated outcomes.

## Future C++ threading

Keep task transfer and one-time completion independent of the C status code,
output pointer and handle representation. A C++ binding would have to account
for moved captures and exception cleanup even when creation fails. Moving
a thread object must preserve its unique completion right. Cleanup that joins
a worker must meet the same obligations as an explicit join.

## The modeled runtime is the interface

The modeled header provides declarations only. A trusted create/join
specification is bound to the exact built-in header and resolved
declarations. This path runs on any host while retaining the
`x86_64-unknown-linux-gnu` user-space source target. It proves the unchanged C client under
the stated create/join assumptions, for any C library that implements them.

The modeled record contains the target and ABI, exact built-in header
origin/digest, resolved external declarations and canonical types, the
trusted specification version/digest, supported null-attribute/null-result
restrictions, and scoped valid-join-success assumption. Select it explicitly;
the target directive, an include spelling, or a same-named function alone must
not grant authority. Reject local definitions, shadowing, incompatible
redeclarations, changed modeled headers, and stale artifacts. Carry its
identity and assumption through verification, certificates, caches, profile,
and audit.

The declarations come only from Click's built-in header. A compiler import,
even of the platform's real `<pthread.h>`, cannot supply them: the runtime
refuses a prepared import, and a declaration from any other header is refused
with a diagnostic naming the built-in one. A compiler import remains the way
to verify a program whose own headers carry code under verification; the
calls that code makes to pthread still use this interface.

The complete binding digest must participate in certificate and cache identity,
along with the concurrency semantics version. Reuse the existing invalidation
path and bump the affected artifact/resource versions when interpretation
changes. Copying a proof to another runtime profile must force rechecking.

## Evidence and work bounds

Keep the selected worker, runtime identity, evaluated arguments, status,
handle and transferred resources associated with the creation. Join must
apply only that worker's effects to the current parent state. Restoring a
saved state would erase intervening writes and other joins. A failed join
proof should identify the missing status evidence or completion right.

Checking should depend on the named worker contract, its footprint and the
explicit branches. Vary unrelated resources, earlier joins and pending
children independently in scaling regressions. Verify the expanded proof
with the same runtime binding and source identities.
