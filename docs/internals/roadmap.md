# Roadmap

Click's launch strategy is to verify the Linux kernel rbtree implementation
within the agreed minimum viable rbtree (MVR) scope and launch with that proof
as the key demo. The
[roadmap index](https://github.com/clicklang/click/blob/master/roadmap/README.md)
lists work we intend to pursue actively.

## Launch scope

Choose work by dependencies and what it unblocks. The selected stable-view, basic C++,
concurrency, representation-copy, cleanup and shared-heap demonstrations have
landed with bounded support claims. They are evidence for those slices, not
unfinished launch milestones or general language completeness.

C, C++ and Rust have equal standing in the public support claim. The
roadmap tracks host, dependency, language and proof-tooling requirements.

Verifier correctness and tooling stability precede feature work. A false
acceptance, broken expansion, unusable diagnostic or slow simple checker is a
blocker even if rbtree does not expose it. Follow
[proof-failure triage](../concepts/proof-failure-triage.md) and
[verification efficiency](verification-efficiency.md). Close a milestone only
when its implementation, relevant regressions and documentation land.

## Current rbtree status

The [rbtree milestone](https://github.com/clicklang/click/blob/master/roadmap/rbtree-example.md)
owns current proof progress and acceptance. Use its current witnesses and
existing defect reports, rather than treating an older sidecar count or an
implemented representation repair as evidence that an entire proof passes.
The [current object-model audit](https://github.com/clicklang/click/blob/master/design/object-model-current-audit.md)
likewise distinguishes selected passing mechanisms from remaining composition
checks. That audit is bounded evidence, not a full-corpus verdict.

The [launch checklist](https://github.com/clicklang/click/blob/master/roadmap/rbtree-example.md#launch-claim)
specifies the required operations, invariants and compiler profile. A checked
projection of the unchanged source suffices. The public header entry points
need their own coverage when the translation unit never calls them. Keep the
existing postorder and sequential RCU checks outside the launch claim.

Record successful pinned proofs, example runs, mutations, expansion audits
and the ordinary gate at the release commit. See the
[offline reproduction](https://github.com/clicklang/click/blob/master/integrations/linux-rbtree/README.md#verify-the-pinned-proofs)
and [trust assumptions](../concepts/trust.md).

## Launch and later work

Publish reproducible pinned sources, configuration, sidecars and verification
instructions. State exactly what is proved, under which target and assumptions,
and use that result in the launch demonstration. Let feedback from real
projects guide later work on language, compiler, concurrency, and
object-lifetime coverage.

The [historical launch note](https://github.com/clicklang/click/blob/2175760b9/docs/internals/roadmap.md)
retains the October 13 per-case counts and copied-header limitations. Those
counts were already superseded by general proof consolidation and later
regressions, so they must not be presented as current status.
