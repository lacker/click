# Program points

This page is the reference for program points: the names a proof uses for
places on its execution path, the `at(...)` and `old(...)` forms that read a
value or proposition at one, the region selectors that name them, and how a
read taken at a point relates to the version of memory it reads.

## Points and versions

A **program point** is an identity: it names where on the proof path an
expression is evaluated, such as `region(3).exit` or `function.entry`.
`at(point, e)` means `e` when the path was at that point, and a proof path
reaches each point at most once, so the point fixes what `e` means there. A
point is not the memory at a place: what a proof knows at a point is facts
about reads there.

A **version point** is the point a read is lowered to for one cell or
observed block, chosen from the execution effects that can change the cell
and independent of the pure facts available. A read's address, type and
version point determine its identity
([version points](#reads-at-a-point-and-version-points)). The verifier's own
terms for what it keeps per point are in the
[glossary](glossary.md).

## Reading at a point

`at(point, expression)` is a [special form](language/index.md#special-forms) that evaluates a
contract expression as it was when the proof path was at that point. In a
proposition position, `at(point, proposition)` evaluates the complete
proposition there. A proof path reaches each point at most once, so the point
fixes the meaning:

```text
at(function.entry, x)
at(loop_label.entry, x)
at(region(0).entry, x)
at(region(0).exit, x)
at(region(0).entry, p[0] == 7)
at(region(0).entry, viewable(p[0..n]))
```

`at(function.entry, expression)` is equivalent to `old(expression)`. The
proposition form reads every part of the proposition at the same point. This matters for propositions such as `viewable(...)`: both the
address expression and the memory in which it is viewable come from the
selected point.

A predicate takes a population count by value. For example,
`one(old(count(ticket(owner))) + 1)` can name a fact established after
creating the first ticket, even after creating a second ticket at the same
program point (`mdtests/predicate_retains_an_explicit_population_count.md`).

Where a resource is expected, in `separate(...)`, `contains(...)`, `preserve(...)`
or a `Resource` theorem argument, `at(point, resource)` evaluates the resource
descriptor at that point. It accepts memory, named instances, resource parameters,
and resource constructors using the same grammar. Parentheses only group:
`at(point, resource)` and `(at(point, resource))` mean the same thing.

`at(...)` reads locals as well as memory at the selected point. Inside
`at(...)`, reassigned parameters and declared scalar, pointer, and array
locals resolve to their values at that point. Outside `at(...)`,
function parameter names retain their ordinary contract meaning.

The contract `result` exists only once the function returns, so `old(...)` and
`at(...)` at any point but `function.exit` cannot name it; both are
refused where they are written (`mdtests/old_of_result_is_refused.md`,
`mdtests/an_entry_point_cannot_name_result.md`). A C binding named `result`
is still written `program::result` inside `at(...)` or `old(...)`.

`at(function.exit, ...)` reads values as the function returns. It is
available where `result` is: in a postcondition and in a proof step after
execution has returned, where it is the current point of the path. It is refused
before the return. Each returned path has its own `result`, so
`close()` can prove a `result` goal from what that path knows.
Expansion can write the ordinary proof on each
such path (`mdtests/a_returned_path_transports_a_result_goal_from_function_exit.md`,
`mdtests/a_function_exit_point_before_the_return_is_refused.md`,
`mdtests/a_function_exit_transport_of_a_false_result_claim_is_refused.md`).

## Regions and selectors

Every selector names a region: a stretch of the program with an `.entry` and
an `.exit`. `function` is the whole body and `loop(i)` is a loop. The regions
`step()` crosses one at a time are the *atomic* regions, and `region(N)` is the
`N`th of them, zero-based, in executable preorder. A C statement's calls are
each an atomic region of their own, before the one that uses their result:
`p->x = next(p);` is two atomic regions, the call and then the store, so the
point after `next` returns is the call region's `.exit`.

A region can also be written as a chain, each link a region inside the one
before it and counted from zero there:

| Region | Names |
|---|---|
| `statement(i)` | the `i`th block item of the function body as written, declarations included |
| `S.statement(j)` | the `j`th statement `S` controls or contains; an `if`'s arms share one count in source order |
| `loop(i).statement(j)` | the `j`th statement of loop `i`'s body |
| `S.region(j)` | the `j`th atomic region of `S`'s own, in executable order |
| `S.call(f, j)` | `S`'s `j`th call of `f`, in the order the calls run |
| `S.call(j)` | `S`'s `j`th call of any callee, a call through a function pointer included, in the order the calls run |
| `R.argument(j)` | the closure the call `R` creates as its `j`th argument (Rust); `.result` is the closure value, as in `Adds(statement(0).call(0).argument(0).result, { amount: k })`, and a `j` past `R`'s last argument is refused with its argument count |
| `call(f, j)` | the function's `j`th call of `f`, counting all its calls of `f` in the order they run |
| `call(j)` | the function's `j`th call of any callee, in the order the calls run |
| `loop(i).test()` | the decision of loop `i`, after any condition preparation; pure conditions have the same test region |
| `S.assignment(x, j)` | `S`'s `j`th atomic region of its own that assigns local `x` |
| `S.read(j)` | `S`'s `j`th atomic region of its own with an explicit scalar memory load |
| `S.and(j)`, `S.or(j)`, `S.ternary(j)` | `S`'s `j`th `&&`, `\|\|` or ternary operator whose operands make steps, where it decides which run; `.result` is its value on the path |

Three more selectors are execution targets for `step_until`, not points.
Unchained `assignment(local, N).entry` and `read(N).entry` are refused in
`at(...)`, which takes the chained `S.assignment(x, j)` or `S.read(j)` instead
(`mdtests/an_unchained_assignment_region_is_refused_as_a_point.md`,
`mdtests/an_unchained_read_region_is_refused_as_a_point.md`).
`loop.back_edge` and `loop(i).back_edge` have no `.entry` or `.exit`, so
`at(loop(0).back_edge, n)` does not parse
(`mdtests/a_back_edge_is_not_a_point.md`). A call's reference binding,
`R.argument(j).binding` or `R.receiver.binding`, and its transfer back,
`.binding.release`, are `step` targets
([calls with binder maps](tactics/index.md#calls-with-binder-maps)).
Their `.entry` and `.exit` are points. At `.binding.release.exit`, a name
that bound a held instance the binding consumed, such as the caller's
`owns state: cell(boxed.slot)`, names the instance the release produced for
it, so `at(call(put, 0).argument(0).binding.release.exit, state.value)` reads
`state` after the call, not before it
(`mdtests/cpp_a_release_exit_names_the_held_instance_the_release_restores.md`,
`mdtests/cpp_a_release_exit_does_not_name_the_instance_the_binding_consumed.md`).

A statement's `.entry` is before its first atomic region, its own or a
child's. Its `.exit` is after its `if` or loop region when it is one, after its
last atomic region otherwise, and after its last statement when it is a block.
A chained region names the point `step()` recorded at the atomic region it
resolves to. One that names a statement, region or call the function does not
have is refused with what it does have
(`mdtests/a_statement_region_past_the_written_statements_is_refused.md`).

<!-- verified-example: mdtests/statement_regions_name_points_of_statements_as_written.md -->
```click
have at(statement(1).call(f, 1).entry, y) == x + 1 by close();
have at(statement(1).region(1).entry, y) == x + 1 by close();
```

There `y = f(f(y));` is `statement(1)`, and its outer call is both its second
call of `f` and its second atomic region.

`call(f, j)` and `call(j)` on their own count the function's calls rather
than one statement's, so `call(twice, 1)` is the second call of `twice`
wherever it is written (`mdtests/a_function_level_call_is_named_among_the_function_s_calls.md`,
`mdtests/a_function_level_call_past_the_function_s_calls_is_refused.md`).
A Rust proof writes `f` as its path, such as
`call(result_values::ok_if, 0).result`.

A Rust function's statements as written are named the same way.
`statement(i)` is the `i`th statement of the body's block, its tail expression
included. `S.statement(j)` counts the statements of every block inside `S` in
source order, so an `if`'s arms share one count, and so do a `match`'s arms; an
arm whose body is no block is one statement. A closure is a function of its
own. Each region is in the innermost statement whose source holds the MIR it
was lowered from, so `step_until(statement(1).call(0).entry)` stops at the second
statement's call (`charon_rust_statements_as_written_name_their_calls`).

`.region(j)`, `.call(f, j)`, `.test()`, `.assignment(x, j)`, `.read(j)`,
`.and(j)`, `.or(j)` and `.ternary(j)` end a chain
and count only `S`'s own atomic regions, not those of statements nested in
it: an `if`'s own region is its test
(`mdtests/a_chained_region_ends_in_an_assignment_or_read.md`,
`mdtests/a_chained_assignment_counts_only_the_statement_s_own_regions.md`).

## Points of a region

Every region has an `.entry` and an `.exit`. `function.entry` and
`function.exit` are the function's; `loop_label.entry` and `loop_label.exit`
are a labeled loop's.

`function.entry` is the point after by-value parameter setup: a by-value
parameter, including an aggregate one, already holds its incoming value
there, so `at(function.entry, dst.size)` reads the caller's length, not the
body's private copy after a later assignment
(`mdtests/by_value_parameter_entry_range_separation.md`).

A call to a function with a contract also has an `.effect` point between
its `.entry` and `.exit`: the point once every value the call writes is in
place, before its effects on initialization, liveness and allocation, which
reach `.exit`. Every value is the same at `.effect` as at `.exit`; a read the
call makes before its exit, such as one in a fact the call states about the
memory it produced, is named there. `.effect` is a migration measure, to be
removed once reads are named by the write that made their value
(`mdtests/a_contract_call_names_its_effect_point.md`). A statement whose own
region is that call names the same point, so `clear(p);` as `statement(0)`
has `statement(0).effect`, the form refusals print
(`mdtests/a_statement_that_is_a_contract_call_names_its_effect_point.md`).

<!-- verified-example: mdtests/a_contract_call_names_its_effect_point.md -->
```click
have at(call(set, 0).effect, *p) == 7 by close();
```

A successful modeled `pthread_create` records its worker's memory view at the
create's `.effect` point when the proof selects the successful status. The
caller receives the worker's returned resources and postconditions at
`pthread_join`. Reads through `.effect` use the caller's permissions.

A loop proved by its rule also has a `.head` point: `loop(i).head` is the
head of an arbitrary pass before its test, the point its invariants
describe. A loop proof labeled `L` names the same point `L.head`
(`mdtests/a_labeled_loop_names_its_head.md`). It is named after the loop, where it is the head of the pass that
exits, and inside the loop's `maintain` proof, where it is the head of the
pass being preserved. A value the head introduced, such as a location the
loop writes, is raised there. A loop whose passes are stepped one at a time
reaches its head several times, so `loop(i).head` is refused for it
(`mdtests/a_loop_proved_pass_by_pass_has_no_head.md`).

<!-- verified-example: mdtests/a_loop_head_names_the_state_of_an_arbitrary_pass.md -->
```click
have at(loop(0).head, n) >= 0 by close();
```

`at(loop_label.entry, expression)` is supported inside invariants for that
same labeled loop code region. It evaluates `expression` at the loop's entry
point, just before the loop region starts, and uses that value for invariant
entry and preservation checks. Inside an explicit `maintain` proof, the same
form continues to denote the value at that pre-loop point; the value at
the arbitrary loop-head iteration being checked is the ordinary unwrapped
expression.

## Values a region names

A call's region also has a value: `R.result` is the result of the call `R`
names, such as `statement(0).call(make, 0).result`. It is the value the
call returned, retained at the region's exit even if the source discards it.
It still names that result after every local or cell that held it has lost it,
and a fact the call produced lowers from it exactly
(`mdtests/a_call_result_is_spelled_by_its_call.md`,
`mdtests/a_discarded_call_result_keeps_its_call_name.md`). A pointer result
indexes by its pointee, so `R.result[1]` for a `uint8 *` result is its
second byte (`mdtests/a_byte_call_result_indexes_by_its_byte_pointee.md`);
a `void *` result has none and is cast first. Allocation regions also
expose their nullable return through `.result`. In C++, the region that
reserves storage for a materialized object exposes its address through
`.result` before construction. Reading a field still requires initialized
storage. In a Rust function, the region that writes the function's return
value also has `.result`: `statement(0).read(0).result` is the value a tail
expression `b.value` loaded, before `b` is dropped (the nightly
`charon_return_expression_result_survives_cleanup` in `tests/rust_import.rs`).
Void calls and other regions that do not produce a result are refused, a C
read region among them
(`mdtests/a_void_call_has_no_result_value.md`,
`mdtests/a_c_read_region_has_no_result.md`). Click writes a value only the frontend's
temporary for a call held this way
(`mdtests/an_unbound_call_result_is_reported_by_its_call.md`).

A call's region also names the callee's copy of each by-value aggregate
argument. As C specifies, the argument is copied into a parameter object
before the call; that copy is an atomic region of its own (the object's
allocation, then the copy), so the call's region is the call alone and its
`.entry` is the callee's entry, where its contract is read; the object's
lifetime ends when the call returns. `R.parameter(name)` names that object,
the way a local's name does: from its allocation until the call returns, it
is read at the current point, one field (or one element of an array field, by
a literal index) at a time, as `statement(3).call(first, 0).parameter(p).a`,
and the bare `R.parameter(name)` is the object itself, as in its `memory`.
The step that runs the call starts at the call's entry, so a `requires` entry
of that step can state a field of it; after the call, read it as
`at(R.entry, R.parameter(name).a)`. A name the callee takes neither as a
by-value aggregate nor, in C++, as a reference parameter is refused
(`mdtests/a_call_parameter_names_no_scalar_parameter.md`).
The object's whole storage is `memory(R.parameter(name))`: one object of the
parameter's type at its address, the allocation the call made for the copy,
so it is separate from the argument it was copied from.

<!-- verified-example: mdtests/a_call_parameter_object_names_its_whole_memory.md -->
```click
have separate(memory(statement(3).call(first, 0).parameter(p)), memory(q)) by close();
```

<!-- verified-example: mdtests/a_by_value_struct_argument_is_spelled_by_its_call_parameter.md -->
```click
step() {
    requires statement(3).call(first, 0).parameter(p).a <= 1000u32 by close();
}
have at(statement(3).call(first, 0).entry, statement(3).call(first, 0).parameter(p).a) == x;
```

In C++, a call that passes an object to a reference parameter of a
polymorphic class binds a view of it for the call: the reference binding
`R.argument(j).binding`, acquired before the call and released after it.
`R.parameter(name)` for such a parameter names the instance that binding
produced, and `R.parameter(name).f` reads its model field `f` as a binder's
field is read, in the state in scope: write it at the binding's exit or the
call's exit, `at(call(reset, 0).exit, call(reset, 0).parameter(shape).size)`.
No binder of the caller's proof names that view, so this is also how a fact
about it is written back. Before the binding has run there is no view, and
the spelling is refused
(`mdtests/cpp_a_reference_parameter_view_is_named_once_its_binding_runs.md`).

<!-- verified-example: mdtests/cpp_a_reference_parameter_names_the_view_its_call_binds.md -->
```click
have at(call(reset, 0).argument(0).binding.exit, call(reset, 0).parameter(shape).size)
    == at(call(reset, 0).argument(0).binding.entry, square.side) by close();
```

A completed volatile read exposes its observed value as
`R.read_event(i).result`, where `i` counts volatile reads in execution order
within the atomic region `R`; volatile writes do not count. For example,
`statement(1).read_event(0).result` and
`statement(1).read_event(1).result` distinguish the two observations in
`x = volatile_value + volatile_value`. Select an atomic subregion first when a
source statement contains several regions. If the region has exactly one read
and no call result, `R.result` is also accepted. A call result takes precedence.
These names retain the typed observed value after locals are overwritten;
they do not perform another read or grant permission to access memory. Mentioning
a volatile object in a specification likewise does not create a C access event. The
current sequential volatile model may give several observations equal values.
An unexecuted event or an out-of-range index is refused. `read_event(i)` selects
a result, not an `.entry`/`.exit` point or a stepping target
(`mdtests/volatile_read_event_results.md`,
`mdtests/volatile_read_event_requires_execution.md`,
`mdtests/volatile_read_event_rejects_false_value.md`).

An allocation region also exposes `R.allocation`, the fresh heap identity
reserved for its successful outcome. For example, `statement(1).allocation`
keeps this identity distinct from the nullable `statement(1).result`. The
name is available after the allocation step and survives reassignment and
`free`. Pointer casts and `byte_offset(R.allocation, N)` can use that identity
to name a typed range in a `memory(...)` descriptor.
Naming it does not prove that allocation succeeded or grant access
to freed memory (`mdtests/an_allocation_result_keeps_its_name_after_reassignment.md`,
`mdtests/an_allocation_name_does_not_keep_freed_memory_readable.md`).

A recorded region exposes `R.footprint`, a resource descriptor for its effects:
writes, mutable call resources, and allocation lifetime changes. It grants no
ownership. `separate(R.footprint, B)` is the preservation premise consumed by
[`preserve(...)`](tactics/index.md#preservation). Effects
are recorded during execution; this property does not reconstruct history.
The current simple separation rule handles one checked transition. Longer
transports use individual transition footprints and explicit equality composition;
not every branch/loop boundary currently has a complete recorded footprint.

## Naming a point

In a proof, `let name = <point>;` names a point: a later `at(name, e)` reads
that point exactly as if it were written there. The name ends with its block,
like any proof binder, and may not spell a C variable. Naming it after its
block has ended is refused with "unknown point name"
(`mdtests/a_point_let_names_a_program_point_for_at.md`,
`mdtests/a_point_let_ends_with_its_proof_if_arm.md`,
`mdtests/a_point_let_cannot_take_a_c_variable_name.md`). Expansion writes each
use as the point itself and keeps the `let` line.

Use a point alias for a source location. A `branch ensuring` fact can read a
point recorded before the split. A point recorded in just one arm is private
to that arm.

For example, name the entry to the store before stepping over it.

<!-- verified-example: mdtests/a_point_alias_before_a_write.md -->
```click
let before_write = region(0).entry;
step();
have p[0] == at(before_write, p[0]) + 1;
```

A point alias always reads the recorded program state. To refer to an
earlier resource value between two tactic calls at the same program point,
use [`shadowed(k, name)`](language/index.md#shadowed).

`at(function.entry, ...)` can name an incoming by-value aggregate used in a
resource clause. For example, `at(function.entry, dst.data)` and
`at(function.entry, dst.size)` name the pointer and length in the entry
separation fact.

<!-- verified-example: mdtests/by_value_parameter_entry_range_separation.md -->

## Scope at joins, blocks and loops

For a named instance, `at(point, name)` and `at(point, name.field)` read the
instance as it was at that point. It is how a proof names an instance a call
has since consumed, which the proof no longer holds. Each case is one lookup:

1. The path held the instance at `point`: its value there.
2. The path retired the instance (consumed, unfolded, freed or passed to a
   call) at or before `point`: the value it last held. A retired instance's
   fields no longer change, so this is its value at `point`.
3. The instance was introduced at `point` after the path's values there were
   recorded, by a loop head, a join or a contract entry: its current value.
   An instance a call returns or produces exists only after the call.
4. Otherwise the instance did not exist yet at `point`, which is refused with
   "`name` did not exist yet at `point`; it was introduced at `<point>`",
   naming where it starts to exist.

A read never grants ownership: `at(point, name)` used as a resource names the
instance's value, not a resource the proof holds
(`mdtests/a_consumed_resource_instance_is_named_at_call_entry.md`,
`mdtests/at_a_point_reads_the_last_value_of_an_instance_retired_before_it.md`,
`mdtests/at_a_point_before_an_instance_exists_names_where_it_is_introduced.md`).

A tactic call can produce an instance without advancing C execution.
The next statement's entry records it if the proof still holds it there.
For example, after a call consumes `b`, `at(statement(0).entry, b)` names
the instance passed to that call when it was the first statement
(`mdtests/tactic_instance_at_statement_entry.md`).

A bare `name.field` in a `have`, a `fold` initializer or a tactic argument
reads the current instance or the last value it held before retirement
(`mdtests/fold_reads_a_consumed_instance.md`). A contract's `requires` and
`ensures`, a loop invariant and a `branch ensuring` fact do not use this
fallback. In a postcondition a consumed instance names its value at entry,
so `ensures b.tag == 1` over a `b` the proof rebound and retired is refused
rather than certified against the proof's own instance
(`mdtests/a_proof_clause_reads_a_field_of_an_instance_it_retired.md`,
`mdtests/a_postcondition_does_not_read_a_retired_instance.md`,
`mdtests/a_branch_ensuring_does_not_read_a_retired_instance.md`).

Inside `at(point, ...)`, a resource instance name is read in the scope it had
at `point` where it had one there, and otherwise in the scope where `at` is
written. A name bound inside a proof block, which ends with its block, can
therefore still be read as `at(point, name.field)` at a point inside that
block. Where the name was bound in several ended blocks, each point reads the
binding it was taken under. A name whose block has ended, at a point taken
outside the block, is refused with
"the resource instance `name` is not in scope at `point`"
(`mdtests/at_a_point_reads_an_instance_name_whose_block_has_ended.md`,
`mdtests/at_a_point_before_an_instance_name_s_block_is_refused.md`). A name
rebound since `point` reads the instance it named at `point`. A point inside
one arm of a two-arm join is not kept past the join unless both arms recorded
it alike, so such a point is read inside the arm. A read after the join is
refused naming the join: "… was recorded inside one arm of a branch, so it is
not available after the arms join", or, where both arms recorded it at
different states, "both arms of a branch recorded …, each on its own path"
(`mdtests/a_point_inside_one_arm_is_refused_after_the_join.md`,
`mdtests/a_private_statement_entry_is_refused_after_the_join.md`,
`mdtests/arm_local_point_aliases_end_at_the_join.md`).
A point a nested branch dropped stays dropped through every enclosing join
(`mdtests/a_nested_arm_point_is_refused_after_the_outer_join.md`).

A field read such as `at(saved, c.model)` keeps the model held at the
selected point, including any constructor and its payloads. The proof can
match on that saved value after unfolding the instance
(`mdtests/a_saved_resource_model_keeps_its_constructor_payload.md`).

## Recording points

The expression and proposition forms of `at(region(N).entry, ...)` and
`at(region(N).exit, ...)` are supported in explicit proof-script claims after deterministic execution records that statement point.
`step()`, `step_until(...)`, and the implicit tail all record every
deterministic statement boundary they cross. Executing an annotated loop uses
its verified abstract rule and records both `at(loop_label.entry, expression)`
and the unique post-loop point `at(loop_label.exit, expression)`. Branches still
require explicit arm proofs and a checked join before the path reaches a
unique exit point.

`step_until(region(N).entry)` starts at the current execution frontier, so it can
follow earlier `step` or joined `branch` steps. The
target must be forward and reachable on that selected path; it cannot be used
to rewind execution or enter an unselected branch.

## How Click writes points

Click writes points the same way. A diagnostic, a suggested premise or an
expansion names a recorded point by its statement: `.entry` or `.exit` when
the point is one, and the statement's `.call(f, j)` or `.region(j)` otherwise.
A call that belongs to no statement as written is written `call(f, j)` among
the function's calls. Click writes `region(N)` only for another atomic region
that belongs to no statement as written, such as a `break` or a Rust drop the
compiler added, or in a function whose frontend records none.
Nested statements and loop bodies are in
`mdtests/statement_regions_count_the_arms_of_an_if_together.md` and
`mdtests/statement_regions_reach_a_loop_body.md`.

## Reads at a point and version points

Reading a place at a point lowers to a read whose identity is its address,
type and version point
([memory model](../concepts/memory-model.md#version-points)).
Evaluating a read at a later program point can select an earlier version
point when the intervening operations leave that cell unchanged. Two
program points can therefore name the same read without being the same
program point. A version point need not have a direct surface name; raising
uses a program point whose recorded execution selects that exact read.

`exact(place)` instead keys the read by the selected program point itself
([`exact(...)`](language/index.md#exact)).
