# Place-based resource clauses

Resource clauses name source-language places or ranges of places. The
[C resource-clause reference](../docs/reference/language/c.md)
and [Rust reference](../docs/reference/rust.md#signatures-in-rust-syntax)
describe the current syntax and checked fixtures.

## Places and ranges

A bare place names its own storage: a variable, field, element or dereference.
For a pointer, `owns p` names its slot and `owns *p` names its referent.
A pointer parameter's private slot cannot be transferred by its caller;
the contract must name the referent instead.

A range counts elements of the pointer or array type. For a pointer to a
struct, `views p[0..n]` covers `n` structs. A symbolic `n` works when the
proof establishes the required bounds. Compare the
[in-bounds read](../mdtests/symbolic_struct_range_at.md) with the
[refusal at the exclusive end](../mdtests/symbolic_struct_range_at_rejects_end.md).
[Typed indices](typed-indices.md) and [allocation sizes](heap-allocation-sizes.md)
describe the conversion to offsets and the extent limits. Name scalar storage
with a field or dereference. The parser refuses `&place`, `object(p)` and a
range on a scalar field in these clauses.

C++ reference parameters name the referent directly; Rust references use `*r`
and automatic field dereference, `r.field`. C++ receivers use `this`.
For supported Rust parameters the type can supply a default clause.
For example, `bytes: &[u8]` gives a view of the whole slice. An explicit
clause naming the parameter replaces its default. See the
[reference rules and exclusions](rust-borrow-authority-assessment.md#function-contracts).

Place lowering uses the admitted layout. C++ base-tail padding and Rust's
compiler-selected field layouts cannot be inferred from a handwritten cell
count. Storage, initialization and authority remain separate obligations.

Diagnostics print the source place when one exists, including nested fields,
pointer chains and array elements. A range spanning unrelated fields may
still need byte offsets; it must not be mislabeled as a single field.

## Reference locals

Scalar C++ reference locals use a carrying pointer named `&r`, so a proof
reads the referent as `r` and its address as `&r`. Binding a reference is not
an assignment; `assignment(r, N)` is refused. Struct/class reference locals
carry the same address and retain their nominal layout: `r.field` reads a
field of the referent and `&r` names its address. They introduce no ownership,
copy, or destruction of that object; reads and writes use the caller's held
permissions. Pointer-based bindings check the entire record's live storage
without loading fields. Struct/class reference results retain the same nominal
layout through calls: `result.field` reads a field and `&result` names the
returned address. A local binding to that result keeps the existing reference
carrier and permissions. See [supported C++](../docs/reference/cli/capture.md).

## Reading at another width

Use the checked byte representation or an explicit load. A range always
uses its element type. See the [specification rulings](proof-language-rulings.md).
