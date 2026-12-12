# Rust borrow authority

The pinned compiler checks whether safe Rust may form and use a borrow.
Click checks the effects of the program against its contract. This distinction
matters when a reference crosses a call or a sidecar specifies a smaller
footprint than the Rust type permits.

## Local references are trusted to rustc

A local reference denotes the storage of its referent. A write through
`&mut *r` updates the same place that the parent reads after the last child
use. A local may remain live across calls, branches and loops. A compiler
frontier or a sidecar name gives no additional permission to read or write.
Click relies on rustc for the legality of the reborrow and parent reuse.
Reconstructing a second lifetime checker would reject valid programs when
its local lifetime approximation disagreed with rustc.

## Function contracts

The [Rust signature rules](../docs/reference/rust.md#signatures-in-rust-syntax)
define which parameters supply a default resource clause. For example,
an ordinary scalar `&mut T` supplies ownership of the referent for the call
and `&T` supplies a view. A supported slice covers its whole length. A
written clause naming that parameter replaces the default. A function
taking `&mut Pair` can promise only `views parent.right`. This gives the
caller a stronger frame guarantee and prevents the callee from writing
through that view. Shared references cannot grant exclusive access.

Trait methods, generic functions and external declarations rely on written
clauses. Check the reference for the exact type restrictions and the rules
for moving boxes. A borrow alone cannot authorize deallocation.

## Call recovery

The caller supplies the required footprint and retains the frame outside it.
The [exclusive-call ledger](../src/kernel/borrows/exclusive_calls.rs) records
the call identity, caller, callee, parent and selected memory fragments.
Recovery must match the original binding and wait for nested borrowers.
It restores the updated contents once. Returning a stale receipt, recovering
twice or substituting another call's holder would invalidate the frame.

## Evidence

- In [Rust import tests](../tests/rust_import.rs),
  `rust_exclusive_reborrow_updates_value_before_parent_reuse_without_child_drop`
  checks a write through the child followed by parent reuse.
  `rust_owned_disjoint_mutable_fields_verify` covers simultaneous field borrows.
- The ledger tests reject a wrong receipt and missing recovery and check
  disjoint parent authority. The [scaling test](../src/scaling_tests/kernel/borrows/exclusive_calls/tests.rs)
  varies unrelated scopes.
- The [worked correspondence](rust-resource-correspondence.md) illustrates
  the resource laws with independent model traces. Its local child operations
  describe that experiment only. The [Charon assessment](rust-charon-assessment.md)
  describes the trusted extraction boundary.
