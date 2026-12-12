# Proof-language rulings

Use the [tactic reference](../docs/reference/tactics/index.md) for accepted
forms. These decisions explain how contracts and proofs express their intent.

- Rust function contracts use Rust signatures, `impl` blocks and field
  access through `.`. This keeps names and places aligned with the source.
- `reveal` introduces a pure definition fact. `unfold` opens one layer of
  an owned resource, accounting for the population of an authorized member.
  Opening a resource changes the available authority.
- Some words have several uses. Each use sits
  in a position no other use can occupy: `count(r(args))` is the
  population operator only when its single argument is a resource call,
  and the prelude `count` takes four arguments; `fold` is a range method
  after `.` and a resource tactic in statement position; `function` starts
  a pure function at top level and is the `function` region selector in a
  proof; `as` names what a structural form binds, and in a Rust sidecar it
  is Rust's cast. Arithmetic search now expands to ordinary tactics and
  library laws; its former public certificate syntax has been removed.
- Commit expanded proof steps when eliminating search matters. A separate
  certificate cache would duplicate the proof and hide its dependencies.
  Expansion uses ordinary tactics and library laws. Recorded program points
  name the state in which a fact holds.
- A recorded non-void call has a source name, `R.result`, even when the
  program discards its result. The name selects the value retained at
  that call's exit. See the [call-result reference](../docs/reference/language/index.md#at)
  and the [discarded-result regression](../mdtests/a_discarded_call_result_keeps_its_call_name.md).
- `owns p` for a pointer is the pointer's own slot. `owns *p` is what it
  points at.
- A separate tactic for conjunction and disjunction goals was dropped;
  `close()` closes them.
- `requires`, `ensures`, `fact` and `invariant` stay four words: each says
  where its proposition holds.
- `requires` takes no label. Requirement labels were removed on 2026-09-23
  when proofs began citing a precondition by its proposition, and nothing
  would read one. A resource's `fact` takes none either: a refused fold
  names the fact by its declaration. `ensures` and `invariant` take a
  label, which names the claim in a failure.
- A range at another width gets no form. Closed 2026-10-08 after an
  inventory by text search: no Click source names a second width for a
  range. Reading at another width happens in C (`(unsigned char*)(void*) q`,
  `memcpy` on a wider object, about 48 files) and the kernel's byte view
  handles it (`docs/internals/byte-representation.md`). A specification that
  must state one byte of a wider cell writes the explicit load,
  `load<uint8>(byte_offset(p, n))`.
- Holding a resource, viewed or owned, lets C read the memory it owns
  directly; a write needs `unfold`, and a child's memory is not read
  through. The views are attached to the owner and retire with it. The
  kernel derives them again wherever it makes the owner anew: at a loop
  head, from the definition or under the invariants, and at a fold of a
  resource with fields, as views of the cells the fold consumed.
- A C++ reference local reads in a proof as a reference parameter does:
  `r` is the referent and `&r` its address. For a record reference,
  `r.field` names the referent's field. See [reference locals](place-based-resource-clauses.md#reference-locals).
- A resource without fields holds a child that has them by a hidden
  record, which remembers the child's values across a fold. A rule under
  which each unfold yields fresh values was considered and dropped: the
  kernel treats a fieldless resource's body as a function of its arguments
  and memory in about thirty places. Diagnostics and `click expand` show
  the record (`record { first.v: ... }`; a comment in expansion output),
  as the maintainer decided on 2026-10-14 (launch review item M4).
- A call binds a callee's instance binder automatically when only one
  binding is possible, and never chooses between two.
- `diverges` stays on the signature and `decreases` stays a clause: one is a
  property of the function, the other a measure with an expression.
- Frames for owned cells stay explicit. A callee may change an owned cell
  unless an `ensures` states otherwise. A default frame would force writers
  to list exceptions and obscure what each claim proves. A view already
  promises stability during its lifetime.
- Name program points by source positions such as `region(N)`, `read(N)`
  and `loop(N)`. Prefer the implicit tail or `step()` when no position
  needs to be named.
- A read needs a covering view or ownership. `viewable` establishes bounds
  and grants no read authority. The [string contracts](borrowed-c-strings.md)
  show how callers lend read access.
