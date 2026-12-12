# An index keeps its type until it is an offset

For heap-block extents, see
[Allocation sizes](heap-allocation-sizes.md). Current public behavior is specified in the
[C reference](../docs/reference/language/c.md) and
[Rust reference](../docs/reference/rust.md).

## Index and range rules

An index keeps its integer type until it becomes an offset. A C `int` index
is sign-extended; a C `size_t` or Rust `usize` index retains its 64-bit value.
The kernel does not silently narrow a wide index because facts show it fits.
A written narrowing cast still means truncation and can name a different
address from the original program's access.

`CMemoryRange` distinguishes `Int32` and `UInt64` coordinates. Any 64-bit
bound selects the wide kind, including a constant or nonzero start. Signed
64-bit bounds are read through sign extension; range guards exclude negative
values. A range's kind must not depend on facts established by its contract.

Wide membership requires the selected index to lie between the range's bounds
and the complete byte span to fit the modeled object limit,
`end <= i64::MAX / element_width`. Wide scaled offsets are exact products;
constant folding must not turn them into wrapping offsets. Calls must prove
range guards, including `start <= end`, before transferring a range.
Entry may assume guards already established by its caller.

Wide ownership can split into windows and suffixes and rejoin after calls.
Cross-kind reasoning must compare exact byte offsets, rather than interpret
one kind's bounds through the other's comparisons. Full-width `viewable`,
quantifiers, folds and order reasoning support the same coordinates.
The checksum proofs use a full-width specification with a bounded int32
per-batch layer; the old overall `INT_MAX` length cap is unnecessary.

## Representation and scaling

Keep range-kind identity in equality, hashing and ordering. Narrow-only
accessors must refuse wide ranges. A low-word fact cannot determine an entire
64-bit bound. Constant readers, struct strides and cross-width footprints must
respect the same distinction.

Queries use the selected base and index, without scanning unrelated ranges or
all inequalities sharing a bound. Existing deterministic regressions live in
`src/scaling_tests/kernel/tests/memory_scaling_tests.rs`,
`src/scaling_tests/kernel/tests/resource_scaling_tests.rs` and
`src/scaling_tests/surface/tests/scaling_tests.rs`.

## Rulings

Use the [machine-integer design](machine-integers.md) for the shared
comparison family and format-carrying terms. Variable width comes from its
context. The debug width audit rejects inconsistent uses. See the
[kernel reference](../docs/internals/kernel.md).
