# Shared mutex protocol for the counter

The [C program](mutex_counter.c) starts two workers before joining either.
The [sidecar](mutex_counter.click) proves that a return value of one implies
`counter->value == 2u32`. Initialization or creation failure returns zero.
If only the first worker started, the parent joins it before destroying the
mutex. That path need not have two increments.

## Required authority

Initialization deposits a single folded `counter_control(counter)` under
the mutex. A worker borrows `mutex_use` for that control. This permits
locking and conveys neither direct access to the value nor permission to
destroy the mutex. The parent recovers full lifetime authority only after
joining all started workers.

Lock acquisition supplies the guard and the current protected control.
Another worker may have run since the last unlock, so observations made
before releasing the lock remain facts about the old state. The holder
must reestablish the control invariant before returning it with the guard.
Joining a worker updates the current state without restoring a stale copy.

## Exact result

The control owns the value and two exclusive population authorities.
Its invariant equates the value to the contribution count and fixes the
sum of contributions and unused credits at two. The parent initially creates
two credits. Each worker consumes one credit and produces one contribution
while incrementing the value under the lock. Once both joins establish those
transfers, no credit remains and the contribution count is two. Reading the
final count while a worker is outstanding is refused.

The [worker protocol](../../docs/internals/worker-authority-protocol.md)
explains join accounting. The [probe overview](README.md) lists rejection
tests. Safety and the result depend on the
[modeled runtime](../../src/languages/c/modeled_pthread_spec.md). They do
not establish deadlock freedom or verify a pthread implementation.
