# Separation logic internals

This page describes Click's internal resource architecture. The algebraic
notation is explanatory; function contracts use the resource verbs described
in the language guide.

Click is not a full Iris implementation. It has a concrete `ResourceContext`
containing `ResourceFact` values and a `ResourceFamilyAlgebra` interface that
defines validity, entailment, consumption, normalization, core, and observable
facts for each built-in family.

## Current resource cases

The Click surface has memory resources and declared resources:

```text
memory(range)
name(arguments)
```

The kernel distinguishes resources from resource facts. A resource is the bare
thing being described, such as `memory(range)` or
`composite(name, arguments)`. A resource fact is the thing held in the proof
context: a resource plus an access mode. Internally, the Rust type for a
resource fact is currently `ResourceFact`.

```text
view(memory(range))
own(memory(range))
view(token(name, arguments))
own(token(name, arguments))
view(composite(name, arguments))
own(composite(name, arguments))
```

`allocation(base, bytes)` uses the token representation internally but has a
kernel-known stronger law: only its owned form exists at the surface, it is an
exclusive lifetime obligation, and it can be discharged only by the trusted
heap-free transition. It deliberately grants no memory access; an owning
wrapper normally contains both allocation authority and `*base`.

Abstract declarations use the token representation. Ordinary resource
declarations require a body and use the composite representation:

<!-- verified-example: mdtests/token_resource_consumed_by_call.md -->
```click
abstract resource open_fd(fd: int32);
```

For example, a composite resource is declared as:

<!-- verified-example: mdtests/owner_buffer_resource_clauses.md -->
```click
resource owner_buffer(owner: struct owner*) {
    owns owner[0..1];
    owns owner->data[0..owner->len];
    fact owner->len >= 0;
}
```

When `owner_buffer(owner)` is folded, the resource context holds an owned
composite resource fact. Its contained resource facts stay hidden until
`unfold(owner_buffer(owner))`. Its declared pure facts, and some pure facts
derived from the contained resource facts, may be observed without unfolding.

Surface verbs lower to these resource facts:

- `views range` lowers to `view(memory(range))`,
- `owns range`, `consumes range`, and `produces range` use
  `own(memory(range))`,
- the same verbs select owned or viewed elements for token and composite
  resources.

The access modes are `own` and `view`. The composite body is consulted by
proof-layer `fold`, `unfold`, and `observe` operations.

## Resource state

The algebraic carrier is `M`: the type of resource states. A value of type `M`
is not the whole C memory state. It is the proof-side state formed by composing
resource facts.

At the Click surface, a contract writes separate resource clauses:

<!-- verified-example: mdtests/owner_buffer_resource_clauses.md -->
```click
consumes p[0..1];
views q[0..1];
consumes owner_buffer(owner);
```

Internally, those clauses should be understood as resource facts composed
into one resource state:

```text
own(memory(p[0..1])) * view(memory(q[0..1])) * own(owner_buffer(owner))
```

The implementation represents this as a normalized list of concrete resource
facts. Algebraically, the whole list is one resource state in `M`.

## Algebraic operations

The minimal algebraic interface is:

```text
empty   : M
compose : M x M -> M
valid   : M -> Prop
core    : M -> M
```

`empty` is the resource state that holds nothing.

`compose(left, right)` combines two resource states. Conceptually this operation
is total: it can build a combined resource state even if the result is
incoherent.

`valid(m)` says whether a resource state is coherent. For example, two
exclusive owned memory resource facts over overlapping ranges should compose to
an invalid state:

```text
valid(own(memory(p[0..1])) * own(memory(p[0..1]))) = false
```

`core(m)` names the read-only description that an owned resource can be lent
as. The family's `entails` still uses it to decide which owner covers a view
requirement, but covering only selects the lender. The transition that
satisfies `views p[...]` from `owns p[...]` is a lend: it suspends the owner
for the borrow and recovers it at the return, and an owner is never held
alongside an independent view of the same memory.

In the current code `ResourceFact::core()` returns `Option<ResourceFact>`,
and the borrow ledger is its one consumer: escrowing an owner records the viewed
description the borrower reads through. Nothing composes an owner with its own
core.

## Total compose vs try compose

The design model separates `compose` from `valid` because those are different
questions:

- `compose` asks what it means to put two claims together.
- `valid` asks whether the combined claim can actually exist.

The Rust implementation does not have to expose an invalid state everywhere.
For engineering convenience, a resource-family implementation may use a partial
operation such as:

```text
try_compose(left, right) -> Result<M, InvalidReason>
```

That should be treated as `compose` followed by a validity check. The
conceptual model remains useful because it gives a clear answer to questions
like "why do two writes imply non-overlap?" They imply it because a valid
composition containing both write authorities rules out overlap.

## Assertions

Click resource clauses are assertions over `M`. Separating conjunction means
that a resource state can be split into independent pieces:

```text
P * Q
```

means there are `m1` and `m2` such that:

```text
P holds over m1
Q holds over m2
valid(compose(m1, m2))
```

This is the separation-logic meaning behind a function requiring several
resources. The function does not receive a bag of unrelated facts. It receives
a coherent resource state whose pieces can be transferred, consumed, observed,
or repackaged according to their algebraic rules.

## Proof script state

The internal proof-script model is a state transformer over:

```text
goal
pure facts
symbolic C state
resource facts
execution frontier
```

The execution frontier contains the program point where symbolic execution is paused
and the continuation stack for enclosing branch regions. The current
implementation has these frontier positions:

- function entry, before C execution has started,
- statement entry after `step()`, explicit entry into a selected `if`
  arm, or a straight-line `step_until(region(N).entry)` pause,
- function exit, after `step_until(function.exit)` or the implicit tail has
  executed the rest of the function on the current path.

Condition edges and statement execution produce shared certified transitions.
The ordinary execution tactics and region execution-proof traversal consume
those same transitions, so they cannot disagree about successor states, generated
facts, or missing prerequisites. Whether the frontier is inside a branch is
derived from its continuation stack rather than maintained as an independent
flag.

The loop preservation execution proof packages its abstract exit transitions as an
opaque kernel `VerifiedLoopRule`. The symbolic values in its entry state stand
for arbitrary values constrained by the rule's required assumptions. Later
execution may strengthen those assumptions, but it must apply the registered
rule when crossing an annotated loop. A missing or incompatible rule is a
proof failure, not a request to run automatic loop verification again.

Function contracts are packaged similarly. Each checked clause produces kernel
evidence keyed to that exact effect or postcondition. Only a complete evidence
set can construct a `VerifiedFunctionRule`; a theorem about
the same function is not sufficient by itself.
Crossing a call instantiates that rule at the caller's arguments and entry
state, checks its pure and resource premises, constructs a fresh abstract
post-state constrained by the mutation footprint, transfers output resources,
and publishes the instantiated postconditions. The callee body is not part of
this transition. Every call receives a monotonic fresh identity used for its
abstract result and memory havoc, including immutable calls. Rules accumulate
in verification order, so an unresolved callee is a direct error rather than
an invitation to inline its body.

Termination evidence is intentionally not part of this opaque call rule. A
checked `decreases` plan can additionally produce a
`VerifiedFunctionTerminationRule`, but partial contract application remains
valid without it and never manufactures a return frontier for a diverging
callee. Clients that need a total-correctness or reachability fact must request
the separate evidence explicitly.

This is the only call semantics, not behavior inferred from which entries
happen to be present in the execution environment: a missing function rule
fails the proof and never falls back to body execution. Only a contract-less
`static inline` helper runs its body, at the call site. Click also selects
`ExecutionSemantics::APPLY_VERIFIED_RULES`, so a missing loop rule fails the
same way.

Each loop-rule premise can be automatic or explicit. Explicit `initialize` is a
pure proof of the invariants at the actual loop entry. Explicit `maintain` is an
execution proof that advances through one arbitrary iteration and checks every
reached back edge. These proofs feed the abstract-exit constructor directly;
the kernel does not prove either supplied premise again. An omitted phase uses
automatic verification for that premise.

`apply(...)` and `have ... by { ... }` perform fixed-state proofs at the
current state. `observe(...)`, resource `unfold(...)`, and `fold(...)` perform
resource reasoning there. None advances execution. This lets deterministic
tactics prepare facts and resources before the next C statement. At function exit, operations
whose meaning depends on `result` or the post-state are checked separately for
each completed execution path.

`step()` is the simple execution tactic. It advances by one supported
transition with the whole proof context visible to the kernel.

`branch ensuring { Q } { true => { ... } false => { ... } }` is the sequencing rule
for a C conditional whose arms need an explicit common resource interface.
Every continuing arm must prove `Q`. Click then constructs one symbolic
frontier satisfying `Q`, while retaining exact common facts and resources.
The continuation therefore cannot depend on an arm-only fact or resource.
Stable function parameters and the function-entry state used by `old(...)`
retain their identity across the boundary. Listing a folded composite resource
exports that exact resource fact; it does not observe the composite definition.
Declared body facts, containment relations, and immediate child views require
a later explicit `observe(...)` unless they were independently common facts in
both arms.

Function entry projects `views composite(...)` resources one step
automatically: the view remains available, and the definition's checked
one-level frontier is available through its own views under the same borrow.
This is entry setup, not a general recursive execution heuristic.

Functions with structural loop proofs also publish the immediate read authority
of held owned composites during proof setup. Loop invariants and effect
footprints may therefore read dependent metadata needed to describe the owned
backing range. This is an observation supported by the owner the same context
holds, not a borrow: it is one step, it does not unfold or consume the owned
composite, and it cannot satisfy another contract's `views` clause.

`step_until(function.exit)` advances the current execution frontier to
function exit without splitting; the implicit tail does the same and splits at
each C branch the facts do not decide, each path running to exit on its own.

## Shared semantics for branching tactics

The target for `if`, `cases`, `match`, `branch`, `outcomes`, and `loop` is
one set of rules for what an arm owes and what it exports. Each tactic
still determines its arms from its own source of alternatives.

- A feasible arm that reaches a shared continuation contributes its checked
  state to that join. Facts available on every joining arm carry forward
  automatically when the enclosing scope can express them. If the join
  gives a changed value a fresh name, compare the facts about that joined
  value. Keep proof bindings local to their arms.
- `ensuring` adds obligations for the arms that reach the join. Each of
  those arms establishes the written assertions, and the continuation
  receives them together with the common facts. An empty interface adds
  zero obligations.
- A finishing arm proves the goals of the nearest enclosing block that
  owns proof goals. `finish()` opts one arm into this behavior.
  Further tactics in the arm start at its current program point with its
  current facts. The arm can step through shared code as needed. Its proof
  still checks any intervening resource scope restores. It does not
  contribute facts to a join that it leaves.

A `have` body, a loop's `maintain` proof, and a function proof each own
their own goals. Nested branching arms leave that goal boundary in place.
At a loop, a back edge owes preservation and decrease, an ordinary exit
contributes to the continuation after the loop, and a function return owes
the function's postconditions. A caught call outcome can rejoin a normal
one when they reach the same continuation. An uncaught throw finishes at
the function's exceptional exit.

The checker should determine an arm's destination from checked execution
and explicit proof control. The presence of tactics after an arm must not
change where it goes. Join comparisons should use the arm fact deltas and
the checked descriptions of the joined state. They should cost work
proportional to arm contributions and the written interface, with no
search for additional facts or scan of the inherited memory or facts.

Bare `if`, `cases`, and `match` in function proofs rejoin when their
arms meet at a live program point. They can also join arms after ordinary
steps in a loop body and over the shared returned state. In proposition proofs,
bare `if`, `cases`, and `match` rejoin the checked arms that still owe the
enclosing proposition. Explicit proposition interfaces use the shared
checked fact-join code. Live call outcomes can rejoin after a catch.
Loop interfaces apply to ordinary exits, including breaks. Function
returns from the loop have their own goals.

`finish()` is supported for direct C branch arms in function proofs and
`maintain`, direct arms of function-proof `if`, `cases`, and `outcomes`, and
logical arms in proposition proofs. A proposition interface applies to
continuing arms when a sibling finishes the enclosing proposition.
An execution `match` in a function proof can mix finishing arms with
several continuing constructors. The continuation runs once on the joined
state. A direct `if`, `cases`, or `match` arm in `maintain` can finish the
iteration. In a maintenance `match`, multiple continuing constructors can
share one checked continuation while finishing constructors prove the
iteration separately. In a function's resource scope, a direct logical arm
can finish when all paths complete execution within the scope. With a named
resource, a direct proof `if`, binary `cases`, or C `branch` can leave one
continuing arm that restores the resource and carries on outside the block.
In `maintain`, a finishing arm inside `with` restores the
resource before proving the iteration. The certificate spells that scope
as the checked unfold and its per-exit folds.

A loop's `otherwise` block can use `finish()` to run a separate proof from
the false-guard successor. A `break` may also leave with the guard false
after changing its inputs. The two destinations come from the checked
control-flow edges. Only the joining exits owe the loop's `ensuring`
interface.

See [the current tactic reference](../reference/tactics/index.md#what-facts-survive-a-join).

## Observable facts

Click also needs a deterministic way to turn held resource facts into
observable proof facts. This is the role currently played by composite-resource
fact projection and `observe(resource)`.

The deterministic interface is:

```text
observe : resource fact -> pure facts + resource facts
```

or, more precisely, each resource family defines which pure facts and
resource facts are observable from a valid held resource state.

Examples:

- Observing a folded composite resource exposes its declared pure `fact`
  clauses without consuming or unfolding the composite.
- A declared `fact viewable(data[0..cap])` exposes a pure memory-viewability fact
  for the segment without exposing the contained resource fact that justified it.
- A valid state containing two owned memory resources exposes that their ranges
  are separate.
- An owned memory resource supports a viewed observation of its own memory.
  That observation is a resource fact rather than a pure fact, and it is
  authority derived from the owner rather than a separately transferable
  borrow.

This distinction matters. `observe(...)` should be a deterministic tactic
that adds observable pure facts and viewed immediate contained resource facts.
It should not unfold hidden owned resource facts, and it should not consume the
observed resource fact. It should also stay one-step: recursive expansion of
large composite resources belongs behind an explicit bounded tactic or
future summary mechanism, not in the implicit closer.

`ResourceContext::observable_facts(...)` implements the pure-fact side of this
interface. It validates the concrete resource state and exposes a compact
composition for ownership-derived separation queries. Its persistent projection
omits never-address-taken private owners and their support descendants; resource
mutations advance that projection without rebuilding the unrelated frame.
Composite-resource `fact` clauses join the same explicit observation path.
Their lowering lives in the Click proof layer because it depends on resource
definitions, substitution, and memory materialization. Merely transporting a
folded composite through a branch interface does not invoke this path.

## Memory separation

Click does not expose a separate memory-specific non-overlap predicate. Memory
non-overlap is stated through the general resource-separation proposition:

The more general idea is valid composition of resource facts:

```text
valid(compose(own(memory(range1)), own(memory(range2))))
```

```text
separate(memory(range1), memory(range2))
```

`separate(r1, r2)` means the owned versions of `r1` and `r2` can coexist in the
resource algebra. For owned memory facts, that valid composition rules out
overlap between the memory ranges.

At a checked execution frontier, a selected fixed-size memory-separation goal
can use two distinct live owned members, including members opened from different
resource instances. The held-member lookup shares the address-class resource
index used for memory accesses, so a transitive pointer equality selects the
same owner without requiring a redundant direct equality or scanning unrelated
owners. Selection supplies the live occurrence identity; positive ownership and
containment of the entire physical byte span remain required. Two accesses
inside one owner do not supply the distinct-member observation, and a view
supplies no owned member. The logical pointer-cell convention used by permission
lookup does not shorten the physical span of a separation query. See
[`held_separation_uses_transitive_pointer_aliases.md`](https://github.com/clicklang/click/blob/master/mdtests/held_separation_uses_transitive_pointer_aliases.md).

Click also exposes resource inclusion/decomposition as:

```text
contains(parent, child)
```

`contains(parent, child)` means owning `parent` can provide `child` plus some
remaining resource. This is algebraic containment, not necessarily physical
field containment. For example, a future arena resource could contain a smaller
amount of arena space even when that space is interchangeable.

Composite resources project direct `contains(parent, child)` facts for owned
contained resources and direct `separate(child1, child2)` facts for owned
sibling resources. Deeper facts come from deterministic theorem steps:
`contains` is transitive, `separate` projects through contained children, and
memory `separate` implies memory non-overlap for frame reasoning.

## Memory resource rules

The memory family implements these rules:

- `view(memory(range))`, requested with `views range`, permits loads from
  `range`.
- `own(memory(range))`, requested with `owns`, `consumes`, or `produces`,
  permits loads and stores to `range`.
- `core(own(memory(range)))` names the viewed description that an owner is lent
  as. Entailment selects the covering owner; a lend is what satisfies the view
  requirement.
- Two viewed memory resources may cover overlapping ranges. Readers need not
  prove disjointness of what they read.
- owned memory resources are exclusive.
- A valid state cannot contain overlapping owned memory ranges. Overlap is
  decided bytewise, across differing element widths.
- An owned range overlapping a viewed one is refused at contract entry and at
  call planning, by the borrow ledger rather than by the family's
  `pair_validity_error`.
- Adjacent or covering memory resources may be normalized when facts prove the
  ranges line up. Normalization rewrites descriptions; the authority a borrow
  suspends lives in the ledger, so no rewrite of the fact list retires one.
- A store through owned memory updates the symbolic memory state. Later reads
  see the updated value unless another owner writes a new value.
- A write, a `free`, a `realloc`, a call's memory effect, and loop or branch
  havoc all consult the borrow ledger. A nonempty borrow over part of an allocation
  protects that whole allocation's lifetime.

Read stability is an access restriction, not an equality check afterward. While
a view is active, nothing in any compatible component may write the covered
bytes, so repeated loads are stable; a store of the value already there is
refused like any other store.

## Declared resource and population rules

Abstract resources are exact-match owned capabilities:

- exact-match entailment only,
- equal owned units normalize to a quantity,
- consuming a resource removes one unit,
- returning the same resource adds one unit, and
- one unit cannot satisfy a requirement for two.

Resources with bodies add a definitional layer: each folded head owns its body.

- `fold(resource)` consumes the body's resources and pure facts and produces
  the head.
- `unfold(resource)` consumes the head and exposes its body.
- `with(resource) { ... }` exposes the body without consuming the head and
  requires the complete body to be restored when the block closes.
- `observe(resource)` projects one view step without consuming the resource
  fact. It exposes immediate pure facts and viewed immediate contained resource
  facts, but not owned contained resource facts.

Populations are separate. A family declared `authorized` has members
governed by an exclusive `authority(R(..))` resource:

- `create(authority(R(..)))` establishes an empty population and
  `destroy(authority(R(..)))` retires one whose count is zero.
- `create(R(..))` adds one member and `destroy(R(..))` consumes one, each
  under the owned authority. Opening and restoring an existing member with
  `unfold` and `fold` preserves its membership and count.
- `count(R(arguments))` observes the exact population quantity under the
  owned authority, while `_` arguments sum all matching populations.

In the algebraic model, a composite resource is not a separate multiplicity
kind. It is a declared resource whose facts have laws connecting its head to
one body made from other resource facts and pure facts. Lending one exposes
its checked one-level frontier; a deeper child becomes readable only through a
checked projection under the same borrow.

## Implementation boundary

The code maps onto this model as follows:

- `ResourceContext` is the concrete representation of a resource state `M`.
- `try_compose_with_fact(s)` appends facts, checks validity before
  normalization, and then applies family normalization rules.
- `ResourceFamilyAlgebra` is the internal family contract. It supplies
  same-family validity, entailment, consumption and residual ownership,
  pair normalization, and the owner observation core.
- `MemoryResourceAlgebra` implements range coverage, splitting, joining,
  exclusive writes, and the viewed descriptions a lend records.
- `src/kernel/borrows.rs` is the borrow ledger. It holds the scopes, escrows,
  access shares, recovery rights, and dependencies that make a view a borrow,
  and every write, free, havoc, and branch join consults it.
- `TokenResourceAlgebra` implements strict exact-match tokens.
- `CompositeResourceAlgebra` implements the folded fact's exact-match algebra.
  Source declarations add separate definition laws connecting that folded fact
  to its body.
- `ResourceContext::observable_facts` exposes a retained composition whose
  owned members support separation queries. It does not eagerly emit pairwise
  family facts.
- Raw `unchecked_with_fact(s)` construction is limited to tests and
  assumption-free materialization paths that produce provisional states.

Composite definition laws remain in the Click proof layer because they require
source-level argument substitution, proposition lowering, and symbolic-memory
materialization. `observe`, `unfold`, and `fold` are the explicit operations
that apply those laws.

New primitive resource families should implement this interface rather than add
dispatch to `ResourceContext`. Allocation authority is the one current
kernel-known token specialization because it is coupled to concrete heap
lifetime transitions. Fractional ownership, general authoritative ghost state,
and invariants are not yet implemented.
