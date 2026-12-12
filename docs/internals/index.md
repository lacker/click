# Internals

Internals describe the current Click implementation for contributors. They are
not additional user syntax. Where an internal Rust name and a Surface Click
name differ, user-facing documentation uses the Surface Click name.

Start with [Verifier design](verifier-design.md): the verifier's parts, which
of them are fast and which search, and what each may cost.

## Architecture and trust

- [System architecture](architecture.md)
- [Surface names and source printing](source-names-and-printing.md)
- [Raise-lower principle](raise-lower-principle.md)
- [The verification pipeline](../concepts/verification-pipeline.md)
- [Surface Click and Kernel Click](../concepts/surface-and-kernel.md)
- [Proof landscape](../concepts/proof-landscape.md)
- [Proof objects](proof-objects.md)
- [Pure fact store (design)](pure-fact-store.md)
- [Kernel implementation](kernel.md)
- [Separation logic](separation-logic.md)
- [Stable views](stable-views.md)
- [Resource invariants and synchronization](resource-invariants.md)
- [Object-anchored population authority](authority-establishment-review.md)
- [Worker authority protocol](worker-authority-protocol.md)
- [Byte representation](byte-representation.md)
- [Memory derivation DAG](memory-dag.md)
- [The resource tracker](resource-tracker.md)
- [Fold read ranges](fold-read-ranges.md)
- [Mathematical integers](mathematical-integers.md)
- [Canonicalization](canonicalization.md)
- [Equality closure design](equality-closure.md)

## Engineering constraints

- [Verification efficiency](verification-efficiency.md)
- [Testing Click](testing.md)
- [Feature playbook](feature-playbook.md)
- [Contributing](contributing.md)
- [Maintainer quickstart](maintainer-quickstart.md)

## Project direction

- [Rbtree launch roadmap](roadmap.md)
- [Design index](https://github.com/clicklang/click/blob/master/design/README.md)
- [Supporting C, C++ and Rust](https://github.com/clicklang/click/blob/master/design/supporting-more-languages.md)
- [Concurrency contracts and diagnostics](concurrency-contracts-and-diagnostics.md)
- [Resource arguments and mutex associations (design)](resource-parameters.md)
- [Mutex operations as resource contracts](mutex-resource-contracts.md)
- [User-defined tactics (design)](user-defined-tactics.md)

The roadmap tracks active work, including verification of rbtree for the
launch demonstration. The technical reference describes current behavior.
