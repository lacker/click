# Borrowed C strings

The [C string interface](../library/c/string.interface.click) defines
`cstr_at(p, len)` as an owning resource. It owns the half-open byte range
`p[0..len + 1u64]`. The length leaves room for the terminator, all bytes
are defined, the prefix contains no zero and the byte at `len` is zero.

## Lending a string

The contract selects the authority. A reader views the resource, a
preserving owner uses `owns`, and a change of length can consume the old
instance and produce a new one. A view lends the underlying bytes without
granting writes or consuming the owner's instance.

```click
uint64 strlen(const uint8* bytes) {
    let n: uint64;
    views cstr_at(bytes, n);
    ensures result == n;
}
```

The [value parameter](../mdtests/cstr_at_value_parameter_names_a_length_the_c_signature_lacks.md)
is universally quantified in the callee. Each call instantiates it from the
held string or a call map such as `{ n: k }`. The caller must establish the
resource at that length. Naming a value cannot create a string or change its
length. The length travels through the contract without changing the C ABI.

## Assembly at a call

A caller with [owned bytes](../mdtests/cstr_at_call_assembles_a_view_from_owned_bytes.md)
can supply the temporary view by proving the full resource body. The
[terminator test](../mdtests/cstr_at_call_assembly_needs_the_terminator_fact.md)
shows why ownership of enough storage alone cannot establish the string.
A held composite view can be lent directly. Assembly from raw bytes that
the caller only views remains outside this rule.

Use byte-range contracts for data that can contain zero. `memcmp` views
both ranges and requires defined bytes. `memcpy` views its source and owns
the destination as uninitialized storage. Neither requires a terminator.
