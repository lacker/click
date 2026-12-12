# Click design index

Use the [reference](../docs/internals/index.md) for current behavior and the
[roadmap](../roadmap/README.md) for active work. For Linux rbtree, start with
the [launch checklist](../roadmap/rbtree-example.md#launch-claim) and the
[offline proof command](../integrations/linux-rbtree/README.md#verify-the-pinned-proofs).

**Implemented** describes the supported subset. **Accepted** includes work
still in progress. **Proposed** identifies a design under discussion.
**Historical** marks evidence about a fixed revision or experiment. Keep
decisions, constraints and reproducible evidence here. Leave rollout journals
and superseded proposals in Git.

## Proof language and checking

| Design | Status | What to look up |
| --- | --- | --- |
| [Proof-language rulings](proof-language-rulings.md) | Accepted | Syntax decisions and their rationale |
| [Proof reuse](proof-reuse.md) | Implemented | When to consolidate case proofs and retain mutation coverage |
| [Proof operations and search](proof-operations-and-search.md) | Accepted | Driver, obligations and remaining dependencies on search |
| [Proof boundary classification](proof-boundary-classification.md) | Historical | Caller inventory at a fixed revision |
| [Kernel pure functions](kernel-pure-functions.md) | Proposed | Representation of logical functions |
| [Typed Surface](typed-surface.md) | Proposed | Stages between parsing and kernel terms |
| [Machine integers](machine-integers.md) | Implemented | Width-independent rules and conversions |
| [Abstract types](abstract-types.md) | Accepted | Layout, ownership and verification over a type parameter |
| [Tuples](tuples.md) | Accepted | Logical tuples, program values and library results |

## Objects, memory and resources

| Design | Status | What to look up |
| --- | --- | --- |
| [Object model](cpp-object-model.md) | Accepted | Shared laws and language-specific restrictions |
| [Object-model audit](object-model-current-audit.md) | Historical | Evidence for specific repairs and their limits |
| [Aggregate construction](aggregate-construction.md) | Implemented | Return destinations, copies and cleanup |
| [Effective types](effective-types.md) | Implemented | Aliasing checks and compiler assumptions |
| [Pointer model](pointer-model.md) | Accepted | Address and provenance design |
| [Subobject bounds](pointer-subobject-bounds.md) | Implemented | Permitted arithmetic and pointer origins |
| [Pointers in integers](pointer-integer-representations.md) | Implemented | Packed words and designation |
| [Typed indices](typed-indices.md) | Implemented | Index widths and offsets |
| [Heap allocation sizes](heap-allocation-sizes.md) | Implemented | Byte counts and checked extents |
| [Place-based clauses](place-based-resource-clauses.md) | Implemented | Fields, referents and ranges |
| [Borrowed C strings](borrowed-c-strings.md) | Implemented | Length parameters and temporary views |
| [Loads](loads.md) | Accepted | Memory operations and migration boundaries |
| [Exact reads](exact-reads.md) | Accepted | Specifying the read a proof uses |
| [Point-named reads](point-named-reads.md) | Accepted | Identifying reads across program points |

## Frontends and checked examples

| Design | Status | What to look up |
| --- | --- | --- |
| [Language support](supporting-more-languages.md) | Accepted | Shared engine and frontend responsibilities |
| [Linux preprocessing](kernel-preprocessing-inventory.md) | Implemented | Locked projection and limits of whole-unit parsing |
| [Charon](rust-charon-assessment.md) and [fixture guide](charon-trial/README.md#fixture-guide) | Implemented | Rust extraction and compiler boundary |
| [Rust resources](rust-resource-correspondence.md) | Historical | Paired compiler witnesses and resource-model experiments |
| [Borrow authority](rust-borrow-authority-assessment.md) | Implemented | Compiler borrow checks and call recovery |
| [Rust slices](rust-slice-values.md) | Implemented | Wide pointers and metadata |
| [Rust iterators](rust-iterators.md) | Implemented | Source-visible iterator state |
| [Typed method resolution](typed-method-resolution.md) | Implemented | Slice and library method lookup |
| [Adler-32](adler32/project/checksum-correspondence.md) | Implemented | Matched inputs and contracts for C and Rust |
| [Shared heap](shared-heap-probes/README.md) | Implemented | Shared children and final release |
| [Pthread binding](concurrency-probes/pthread-binding-design.md) | Implemented | Create, join and runtime assumptions |
| [Fork/join](concurrency-probes/README.md) and [counter](concurrency-probes/mutex-shared-protocol.md) | Implemented | Worker authority and contribution counts |
| [Mutex composition](concurrency-composition/shared_log.click) | Implemented | Shared log under a mutex |
| [Publication](concurrency-publication/README.md) | Implemented | One-shot release/acquire transfer |

The [borrow probes](borrow-probes/README.md) and frozen Charon sidecars
are historical experiments. Use the [coverage matrix](../docs/reference/coverage.md)
to answer support questions. The retained [Linux capture inventory](kernel-import-stage0.json)
and [checksum source inventory](rust-checksum-sources.json) identify inputs.
Use the current project captures to reproduce proofs.
