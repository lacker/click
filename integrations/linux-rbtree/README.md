# Linux `lib/rbtree.c` input closure

This directory pins the inputs of one real compilation: `lib/rbtree.c` from
Linux v6.8.12, `x86_64_defconfig`, GCC 13.3.0, and the compiler-import lock
for it. The lock and artifact load offline. Verified contracts against the
pinned translation unit live beside `rbtree.click`, covering all 26 projected
functions (`rbtree_helpers.click`, `rbtree_postorder.click`,
`rbtree_replace.click`, `rbtree_rotate.click`, `rbtree_traversal.click`,
`rbtree_insert_helpers.click`, `rbtree_insert.click`,
`rbtree_erase_callbacks.click`, `rbtree_change_child.click`,
`rbtree_erase_augmented.click`, `rbtree_erase_color.click`, and
`rbtree_erase.click`); the PR gate pins the import frontier and nightly checks the
contracts. See the [launch scope](../../roadmap/rbtree-example.md#launch-claim)
for the required public operations and properties.

It is sized for this one translation unit. It is not a strategy for importing
a whole kernel tree.

## Contents

- [`input-closure.tar.gz`](input-closure.tar.gz): the 224 unmodified files the
  compilation reads (`lib/rbtree.c`, 216 headers from the release archive, and
  7 headers that the kernel build generates), plus the kernel's `COPYING` and
  the two license texts those files name. It is 345 KB.
- [`manifest.json`](manifest.json): the release archive URL and SHA-256,
  the tag and commit, the compiler and `cc1` hashes, the preprocessing
  argument vector and environment, the size and SHA-256 of the preprocessed
  output, and the size and SHA-256 of every closure file.
- [`rbtree.click`](rbtree.click) and [`click.project.json`](click.project.json):
  the base sidecar and the project, whose `linux` C unit is the recorded
  invocation with `inputs/` as its root.
- [`rbtree_base.click`](rbtree_base.click), [`rbtree_model.click`](rbtree_model.click),
  [`rbtree_helpers.click`](rbtree_helpers.click),
  [`rbtree_postorder.click`](rbtree_postorder.click), [`rbtree_replace.click`](rbtree_replace.click),
  [`rbtree_rotate.click`](rbtree_rotate.click), [`rbtree_traversal.click`](rbtree_traversal.click),
  [`rbtree_insert_helpers.click`](rbtree_insert_helpers.click), and
  [`rbtree_insert.click`](rbtree_insert.click):
  shared models/resources and verified Click contracts directly against the
  pinned `inputs/lib/rbtree.c` translation unit:
  - `rbtree_helpers.click`: `rb_red_parent`, `rb_set_black`, `rb_set_parent`,
    `rb_set_parent_color`, `dummy_copy`, `dummy_propagate`, `dummy_rotate`,
    `__rb_change_child`, and `__rb_change_child_rcu`.
  - `rbtree_postorder.click`: `rb_left_deepest_node`, `rb_first_postorder`,
    and `rb_next_postorder`.
  - `rbtree_replace.click`: `rb_replace_node` and `rb_replace_node_rcu`.
  - `rbtree_rotate.click`: `__rb_rotate_set_parents`.
  - `rbtree_traversal.click`: `rb_first`, `rb_last`, `rb_next`, and `rb_prev`.
  - `rbtree_insert_helpers.click` and `rbtree_insert.click`: `__rb_insert`,
    `rb_insert_color`, and `__rb_insert_augmented`.
  - `rbtree_erase_callbacks.click`, `rbtree_change_child.click`,
    `rbtree_erase_augmented.click`, `rbtree_erase_color.click`, and
    `rbtree_erase.click`: `__rb_erase_augmented`, `____rb_erase_color`,
    `__rb_erase_color`, and `rb_erase`.
- [`.click/captures/manifest.json`](.click/captures/manifest.json) and
  [`.click/captures/linux/lib/rbtree.c.i`](.click/captures/linux/lib/rbtree.c.i): the lock and
  the preprocessed artifact that `click capture` produced. The artifact is
  the recorded 637,604 bytes.
- [`make-closure.py`](make-closure.py): rebuilds the archive from a configured
  tree.

## Verify the pinned proofs

From a clean checkout at the repository root, use the committed capture
offline. The source archive supplies the untracked `inputs/` directory.

```sh
cargo build --release --bin click
mkdir -p integrations/linux-rbtree/inputs
tar -xzf integrations/linux-rbtree/input-closure.tar.gz -C integrations/linux-rbtree/inputs
for name in helpers postorder replace rotate traversal insert_helpers insert \
    erase_callbacks change_child erase_augmented erase_color erase
do
    target/release/click verify --locked "integrations/linux-rbtree/rbtree_${name}.click" || exit 1
done
```

These are the entry sidecars in `linux_rbtree_locked_contracts_verify_offline`.
Each supplies the C declarations needed by its imported model files. Checking
the directory also selects those model files on their own, where types such
as `struct rb_node` are unavailable. Selecting only `rbtree.click` loads the
source without checking the sibling proofs.
Refreshing the capture with `click capture integrations/linux-rbtree` is a
separate operation requiring the recorded compiler.

## What the gate checks

The tests in `src/languages/c/linux_rbtree_tests.rs` use local inputs.
The PR gate checks the manifest and artifact frontier. Nightly additionally
loads the locked import, checks the contracts and tests capture reproduction.

`linux_rbtree_closure_matches_its_manifest` runs everywhere. It checks the
archive hash, every member's size and hash, that no recorded file is missing
and no unrecorded file is present, and that the project's unit carries
every recorded argument except `-E` and the source operand, which the
importer supplies. The unit selects the `linux-6.8-x86_64-kbuild`
option profile, which accepts every recorded option; the classification and
reasons are in [`docs/reference/cli/capture.md`](../../docs/reference/cli/capture.md).
The options are not removed to make the import fit.

`linux_rbtree_locked_contracts_verify_offline` verifies the pinned proof
sidecars separately and asserts the selected proof count in each.

`linux_rbtree_locked_import_loads_offline` checks the import independently. It extracts the
closure into `inputs/` beside the committed project file, lock, and
artifact, loads them without the compiler, and parses the projected unit with
the optimizer-promise attributes refused. It pins the 26 functions the
dependency-closure projection defines, and checks that a changed header
cannot reuse the lock.

`linux_rbtree_locked_artifact_frontier` runs everywhere. On the committed
artifact, Click's C frontend rejects the whole unit first at
`././include/linux/compiler_types.h:176`, an anonymous struct inside a union member in the
artifact's first declaration, and the projection keeps 32 file-scope
declarations of 2,575.

`linux_rbtree_pinned_translation_unit_locks_and_reproduces_its_frontier` needs
the recorded compiler, identified by the SHA-256 of the driver and of `cc1`.
With it, `click capture` locks the project in a fresh copy; the
artifact is the recorded output and the lock agrees with the committed one in
everything but the paths of the preparing checkout. The recorded
preprocessing, run directly in the extracted closure, also yields exactly the
recorded 637,604 bytes.

The recorded compiler is Ubuntu 24.04's `gcc-13` package, which is what the
CI runners have. On a host with a different compiler that test checks
the closure, prints `linux-rbtree: NOT CHECKED` with the reason, and passes:
a different GCC is not a defect in the tree under test. Set
`CLICK_LINUX_RBTREE_REQUIRE_TOOLCHAIN=1` to make that case fail instead.

The unit omits `HOME` from the recorded environment, and the
importer does not allowlist it, because preprocessing does not read it: the
compiler driver and `cc1` do not name it, a traced run opens nothing under
it, and the output is byte-identical with it unset or set elsewhere. The
direct preprocessing step uses the recorded environment unchanged.

## Measuring the frontier

The first rejection says little about the rest of the artifact. To list
every file-scope declaration with its first rejection, run:

```sh
CLICK_LINUX_RBTREE_INVENTORY=/tmp/rbtree-inventory.tsv \
  cargo test --lib linux_rbtree_pinned
```

Each line has the original location, `accepted` or the diagnostic, and an
excerpt. A rejected declaration is blanked before the next one is tried, so
a declaration that needs it is rejected as well, and each declaration reports
only its first rejection. The measurement parses a growing prefix once per
declaration, so it is quadratic and is not part of the gate. The current
summary is in `design/kernel-preprocessing-inventory.md`.

## Rebuilding the closure

Download nothing inside the gate. To rebuild the archive, obtain the release
archive named in `manifest.json`, check its SHA-256, extract it, and build
the one object with the recorded compiler in a cleared environment:

```sh
env -i PATH=/usr/bin:/bin HOME=/tmp LC_ALL=C LANG=C make x86_64_defconfig
env -i PATH=/usr/bin:/bin HOME=/tmp LC_ALL=C LANG=C make lib/rbtree.o
python3 integrations/linux-rbtree/make-closure.py --linux-tree <tree>
```

The kernel build needs `flex`, `bison`, and the libelf development headers on
the host. The script checks every file against `manifest.json` before it
writes anything, and the archive is deterministic: sorted members, zero
timestamps and owners, fixed modes. A changed archive needs its new hash in
`manifest.json`.

One discrepancy is unresolved. The reproduced `.config` hashes to
`1d9edddb…bf1a90`, not the `75c6fd00…3797a` that the original capture
recorded. The `.config` is not read by this compilation. Every file that is
read matches its recorded hash where one was recorded, and the object file
and preprocessed output match theirs.

## License

The archive contains unmodified Linux kernel source, licensed under
GPL-2.0 with the Linux syscall note for the UAPI headers. The license texts
are in the archive.
