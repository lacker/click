# Rust extraction through Charon

## Completed Linux frontend delivery

Click uses Charon as its sole Rust extraction backend. The Linux x86-64 GNU
demonstration checks [basic Rust](../examples/basic-rust/README.md) and the
[matched C and Rust checksum claims](adler32/project/checksum-correspondence.md).
The [host and dependency requirements](../roadmap/rust-support.md) also cover
Apple silicon macOS and third-party crates. The [language baseline](../roadmap/rust-language-baseline.md)
tracks coverage separately. Consult the [Rust reference](../docs/reference/rust.md)
for accepted programs and contracts.

## Compiler and proof boundary

The [pinned profile](../src/languages/rust/charon-profile.json) selects the
compiler, driver, extraction options and semantic versions. Charon supplies
typed unstructured basic blocks (ULLBC), resolved calls, places, checks and
drop control flow. Keeping those edges explicit lets Click reason about
branch-specific moves and cleanup while retaining source locations for
contracts and diagnostics.

A capture binds the compiler and extraction identities, source inputs and
target to the artifact. Use `click capture` to prepare it and
`click verify --locked` to check it offline. A successful capture establishes
neither supported execution semantics nor a verified claim.

The adapter must preserve bounds, overflow and panic obligations, selected
drop order and storage lifetimes. The shared engine checks memory authority,
contracts, loop invariants and proofs. Compiler borrow checking alone cannot
establish a sidecar's permission to recover a resource. See the
[borrow authority assessment](rust-borrow-authority-assessment.md).

## Evidence

The [fixture guide](charon-trial/README.md#fixture-guide) maps source features
to proof and refusal tests. The [compiler probes](borrow-probes/README.md)
isolate extraction behavior. Frozen migration sidecars measure compatibility
with earlier proofs and do not determine current language coverage.
