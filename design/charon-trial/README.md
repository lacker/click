# Native Charon Rust adapter

The native adapter imports unchanged `trial.rs` through Charon and checks its
three contracts with Click's existing execution, memory, and certificate rules.
The scalar increment and the increment inside an owned guard both use ULLBC
control flow. The latter restores the caller's value on early return and after
a whole-value move followed by explicit drop. It has no whole-function HIR/MIR
coverage switch and no generated processed count.

The [Rust reference](../../docs/reference/rust.md) and
[coverage matrix](../../docs/reference/coverage.md) define current support.
This directory holds locked source/contract regressions and historical frozen
proofs; extraction coverage alone is not checked language support.

## Migration completion

Charon is the sole Rust extraction backend. The [parity inventory](parity.json)
tracks the original Rust bodies and contracts separately from archived proof
scripts. Current examples use native imports. The archived scripts check
compatibility with earlier proof syntax and compiler-generated names. Use
the canonical sidecars to assess current proof coverage.

## Build and reproduce

The committed capture supports offline verification from the repository root.

```sh
cargo run --bin click -- verify --locked design/charon-trial/trial.click
```

To regenerate the capture, use the [pinned profile](../../src/languages/rust/charon-profile.json)
and the [frontend build instructions](../../examples/basic-rust/README.md).
Run `click capture design/charon-trial/trial.click` with that frontend available.
The live `charon_trial_live_refresh_and_compiler_rejections` test also checks
that borrow and move errors prevent publication of an artifact. The shared
engine checks false results, overflow, missing authority and cleanup.

## Profile, locks, and trust

[charon-profile.json](../../src/languages/rust/charon-profile.json) is the
machine-readable authority for compiler/extractor pins, flags and semantic
versions. The default profile uses optimized MIR, ULLBC, precise drops,
overflow checks and panic abort. `reconstruct_fallible_operations` replaces
compiler overflow/assert and indexing patterns; the adapter restores the
corresponding arithmetic and bounds obligations in the shared engine.
No preset or borrow-check bypass grants additional semantics.

The compiler/extractor/adapter establishes Rust-to-model correspondence;
rustc establishes source borrow legality. Click checks the submitted functional
claims, memory authority, initialization and cleanup through the shared engine.
Resolved external library models are named assumptions, not verification of
their Rust implementations. Lookalike names must not acquire those models.
Production local-reference coverage is recorded in the
[borrow-authority assessment](../rust-borrow-authority-assessment.md).

Locks bind source/configuration, selected artifacts, compiler/extractor and
adapter/model identity. Verification loads locked artifacts offline; refresh
runs the compiler. Partial artifacts and incompatible identities are refused.
Crate closure and dependency admission follow the current reference and
[Rust delivery item](../../roadmap/rust-support.md), not the old single-file
trial restrictions. Interpretation changes version their named profile entry
and deliberately refresh affected locks.

## Fixture guide

| Responsibility | Fixtures |
| --- | --- |
| Calls and callable contracts | `function-pointers`, `extern-functions`, `closures`, `capturing-closures`, `impl-fn`, `parameterized-contracts` |
| Construction, storage, copies | `constructors`, `plain-record-loop`, `copy-after-call`, `loop-array-copy`, `array-values` |
| Bounds and compact arrays | `array-lengths`, `scalar-constants`, `gate-fixtures` |
| Slice/chunk values and loops | `split-slices`, `slice-iter`, `chunk-proof`, `chunk-view-loop`, `chunk-lane-results`, `iterator-proof`, `into-slices`, `loop-headers` |
| Whole-program checksum composition | [adler2](../adler32/project/adler2/README.md) and the [C/Rust demonstration](../adler32/project/checksum-correspondence.md) |
