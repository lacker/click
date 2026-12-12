# Verify the core sequential Linux rbtree operations

Soundness: not soundness. This milestone tracks the scope and evidence for the
launch demonstration.

## Launch claim

Verify the following operations on the [unchanged Linux v6.8.12 input](../integrations/linux-rbtree/README.md)
under the recorded `linux-6.8-x86_64-kbuild` profile (GCC 13.3.0, x86-64 LP64).
This table defines the required proof boundary.

| Operation | Required result |
| --- | --- |
| `rb_link_node` | Link exactly the supplied node at the caller's empty slot, with the correct parent, color and children. Establish the starting conditions for insertion repair. |
| `rb_insert_color` and insertion repair | Restore red-black invariants, preserving the linked nodes and their in-order sequence. |
| `rb_erase` and deletion repair | Remove exactly the designated node, preserving the relative order of all survivors and restoring balance. |
| `rb_first`, `rb_last`, `rb_next`, `rb_prev` | Return the corresponding endpoint or adjacent node in the model sequence, or null when absent. |
| `rb_replace_node` | Substitute the replacement at exactly the victim's position, preserving shape and color. |
| `rb_insert_augmented`, `rb_erase_augmented` | Establish the corresponding structural results and preserve the augmentation invariant under explicit modular contracts for writable callbacks. |

Include the actual rotations, repair loops and header helpers these operations
use. Rotations preserve the exact in-order sequence. Prove sequential memory
safety, defined behavior, parent/child consistency, acyclicity and termination
on finite inputs. State each intermediate imbalance and where color and
black-height invariants are restored. Node identity and order matter even when
the implementation knows nothing about the caller's keys.

The [checked dependency closure](../design/kernel-preprocessing-inventory.md)
suffices. Every required body must be checked with its original linkage and
source attribution. Handwritten substitutes and opaque declarations cannot
discharge these obligations. State compiler and runtime assumptions explicitly.

Postorder traversal, RCU entry points, cached roots, `rb_add*`, `rb_find*`,
other convenience wrappers, additional compiler profiles and parsing unrelated
kernel declarations are outside this launch requirement. Retain existing
regressions for these operations. Sequential reads and writes establish no
claim about concurrent readers, atomic ordering, grace periods or races.

## Verification evidence

The [integration inventory](../integrations/linux-rbtree/README.md#contents)
maps sidecars to all 26 functions in the locked projection of 32 declarations
from 2,575. The base `rbtree.click` selects the source. Its sibling sidecars
contain the proofs, including postorder traversal and sequential RCU replacement.
Import success, presence of a contract and proof of the full launch property
are three different checks.

The [model](../examples/rbtree/rbtree-model/README.md),
[insertion](../examples/rbtree/rbtree-insert/README.md),
[erasure](../examples/rbtree/rbtree-erase/README.md) and
[augmentation](../examples/rbtree/rbtree-augmented/README.md) projects
supply focused proofs and mutation tests on extracts. The PR gate checks
source pins, the projection frontier and selected examples. The three larger
projects, offline pinned contract verification and expansion audits run
separately in nightly. A passing PR gate alone cannot certify this milestone.

### What the pinned contracts establish

Read the postconditions together with the consumed and returned resources.
`rb_at` owns the fields of each nonempty node and both subtrees recursively.
`ctx_at` owns the path and siblings around a hole. Exclusive field ownership
prevents a repeated node in the finite decomposition.

| Entry | Connection to the input tree |
| --- | --- |
| [Insertion repair](../integrations/linux-rbtree/rbtree_insert.click) | `rb_insert_color` starts **after linking**. It preserves the in-order sequence of the plugged context and red subtree, returning a balanced root with consistent parents. For an empty slot with a valid context and matching parent, `linked_leaf_ready_for_insert` proves all six model preconditions for the red leaf. |
| [Erasure](../integrations/linux-rbtree/rbtree_erase.click) | `rb_erase` returns the removed node's three fields separately. The new root is balanced and parent-consistent. Its sequence is the old context around the concatenated left and right sequences of the removed node. |
| [Traversal](../integrations/linux-rbtree/rbtree_traversal.click) | First and last return the model endpoints. Next and previous prove adjacency for a nonnull result and establish that the input was the corresponding endpoint for a null result. The latter case returns the tree through `rb_remainder_at`. |
| [Replacement](../integrations/linux-rbtree/rbtree_replace.click) | `rb_replace_node` preserves the context and returns `rb_substitute` at the hole. This changes the identity, reparents both children and retains the color and subtree shape. |

The insertion and color-repair loops decrease the remaining context. Successor
descent and traversal down a branch decrease the remaining subtree. Traversal
back up decreases the context. These measures cover finite trees.

## Violated invariant

A proof of a mutable tree operation must connect the old and new models to
the owned nodes of the actual program. An arbitrary well-formed output tree
or a proof restricted to an extracted helper cannot establish that relation
for a public entry point.

## Intended regression

Check the pinned bodies with the launch contracts. Keep negative cases for
losing a subtree, duplicating a child, skipping a parent or color write,
reordering nodes and corrupting callback metadata. Require refusal at the
intended obligation.

## Open work

### Pinned source

The projection starts from definitions in `lib/rbtree.c`. It omits
`rb_link_node` and the public inline wrappers `rb_insert_augmented` and
`rb_erase_augmented`. Check their original header bodies through additional
projection roots or an equivalent checked use of those bodies. Keep the
current capture and its compiler options reproducible.

For the link proof, show that the empty root or child slot now points to
the supplied red leaf. Return its fields as `rb_at(node)` with model
`rb_leaf(node, parent)` and show how the caller recovers `ctx_at(node, root)`.
The model theorem covers the black height and parent links. It assumes the
caller has identified the parent of the hole and cannot verify the C stores.
The pinned header clears both children in one chained assignment. Keep
that expression intact.

### Augmented

Connect the concrete subtree-size proofs to the general entry points.
Cover arbitrary transferred subtrees in double rotations, flip chains
ending in rotations, and non-leaf erasure with writable propagate, copy
and rotate callbacks. Check both the callback footprint and the resulting
metadata. The pinned
[rotation](../integrations/linux-rbtree/rbtree_insert.click) and
[erase callback](../integrations/linux-rbtree/rbtree_erase_callbacks.click)
contracts grant no metadata writes. A proof using those contracts can
establish the structural result only.

The pinned bodies impose the following obligations on a subtree-size instance.

| Call site | Metadata transition to check |
| --- | --- |
| `__rb_insert` and `____rb_erase_color` in `lib/rbtree.c` | After each rotation, transfer the previous subtree size to the promoted node and recompute the demoted node from its new children. In a double rotation the first callback runs before the second rotation, while repair is incomplete. Cover both orientations. |
| `__rb_erase_augmented` in `include/linux/rbtree_augmented.h`, both successor cases | Copy the victim's size to its successor. Keep the copied value available until propagation updates it. |
| Deeper successor only | After detaching the successor, propagate from its former parent up to but excluding the successor. This path runs before the replacement's left link is installed. |
| All splice cases | Propagate toward the root from the original parent for zero or one child, or from the installed successor for two children. Allow a null starting point. Return valid metadata to any subsequent color repair. |

## Acceptance criteria

- Run the [offline reproduction](../integrations/linux-rbtree/README.md#verify-the-pinned-proofs)
  from a clean checkout. Extend it to cover every required entry point as
  the header proofs land. Preserve all input hashes and report any missing
  body, skipped claim or stale capture as a failure.
- Check the precise model changes above, including structural termination
  on every continuing back edge. Keep reasoning proportional to the model
  terms explicitly exposed by the proof.
- Before publishing, record the exact release commit, compiler profile,
  commands and successful results for the pinned proofs, all three large
  example projects, mutation tests, expansion audits and `scripts/check.sh`.
  Use the nightly results for that commit where applicable. Keep the
  ten-minute PR budget unchanged.
