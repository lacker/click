# Abstract types: generic code verified once for every `T`

Status: approved (2026-12-01); section 2 revised the same day to zero-byte
allocations; a declared type's value revised 2026-12-04 to include what it owns
through itself. Steps 1-3 (`alignof(T)`, zero-byte ranges and allocations, and
`Box<T>` at a type parameter) are implemented; step 4's groundwork is (4a
below); the rest of step 4 and step 5 are not.

## Scope

Rust code generic over a type, `Box<T>`, `Vec<T>`, `Option<T>`,
`Stack<T>`, any `RandomThing<T>`, is verified **once**, at its abstract type
parameters, and every instantiation uses that proof. This design says what a
proof may know about a value of an abstract type `T`: its layout, what it
owns, and how it is dropped. It is the model `Box<T>` needs first and every
other generic container needs after it.

Monomorphizing, verifying each instance at its concrete types, is not this
design. It cannot verify a library once for its users, and an instance's
proof would differ from its siblings' only where the generic code depends on
facts the abstract proof cannot see.

## Problem

`fn boxed<T>(x: T) -> Box<T> { Box::new(x) }` imports, and its contract
calls the library's `Box::new<T>` at the abstract `T`. Two clauses of that
contract have no meaning there:

1. `ensures aligned(result, alignof(T));` — `aligned(p, n)` takes a number,
   and an abstract type's alignment is none. The instantiation is refused at
   parse ("the alignment of an abstract type is not one number").
2. `allocates(result, sizeof(T));` — an allocation needed `1 <= bytes <=
   PTRDIFF_MAX`, and nothing gives that for `sizeof(T)`. It is not only a
   missing fact: a zero-sized `T` has size 0, and Rust's `Box::new` of one
   calls no allocator.

A third problem waits behind them. A generic resource's type parameters are
bound by `Copy` or `Clone` (`docs/reference/rust.md`, generic resources), so
a value of an abstract type owns nothing. `Box<T>` at `T = Box<u32>` owns the
inner box too, and dropping the outer box drops it. A generic proof that
cannot say "whatever `T` owns" verifies only containers of values that own
nothing.

## Today

- `sizeof(T)` is a term, `sizeof<T>`, that is each instance's own number
  (`TypeParameterName::size_term`). A raw pointer to a `T` designates
  `p[0u64..sizeof(T)]`.
- A generic struct's instance at an abstract `T` has a symbolic layout:
  fields at `offsetof` terms and a size `sizeof(Wrap<T>)` term; two fields of
  one object are apart whatever their offsets.
- Type resources (`type Box<T> { owns allocation(self, sizeof(T)); owns
  *self; }`) and derived type resources for crate structs and enums exist for
  concrete types.
- Drop glue generic over its parameters is verified once
  (`impl<T> Destruct for generic_stack::Node<T>`), for `T: Copy`.

## The model

### 1. Layout terms and the facts every type has

Each abstract type `T` has two layout terms, `sizeof(T)` and `alignof(T)`,
and the facts Rust guarantees for every type:

| Fact | Rust's guarantee |
|---|---|
| `alignof(T)` is a power of two, `alignof(T) >= 1` | alignment of every type |
| `sizeof(T) % alignof(T) == 0` | size is a multiple of alignment |
| `sizeof(T) <= isize::MAX` | every type's size fits `isize` |

`sizeof(T)` may be 0. As what every layout satisfies is decided today
(`docs/internals/kernel.md#symbolic-layouts`), these facts are decided by
recognizing the terms, never stated per proof, and they hold at every
instantiation because every concrete type satisfies them. Each arrives with
its first consumer: `sizeof(T) <= isize::MAX` with step 3's allocation at an
abstract `T`. At a concrete instance the size is a number and needs no
fact.

`aligned(p, a)` takes an alignment term. With a number it is today's fact,
`(address(p) & (n - 1)) == 0`; with `alignof(T)` it is the same comparison
at the term, `(address(p) & (alignof(T) - 1)) == 0`, so `aligned(p,
alignof(T))` follows from itself, and a generic claim that `alignof(T)` is
any one number is refused. At an instance, the clause is read at the
type argument, where `alignof(u32)` is 4. A generic struct's size, alignment
and offsets are terms over its parameters' terms, as its size and offsets
are today, with its alignment the maximum of its fields'.

### 2. Size zero

Rust never calls the allocator with size 0: `Box`, `Vec`, `RawVec` and
`Rc` each test `size_of::<T>() == 0` and use a dangling, aligned, non-null
pointer instead. Click models that as an allocation of zero bytes, so every
box has an allocation and the library states one contract for every `T`:

```click
type Box<T> {
    owns allocation(self, sizeof(T));
    owns *self;
}

fn Box::new<T>(x: T) -> Box<T> {
    allocates(result, sizeof(T));
    produces *result;
    ensures result != 0;
    ensures aligned(result, alignof(T));
    ensures *result == x;
}
```

A zero-byte allocation holds no block: claiming it changes no memory, and
freeing it, giving up its token, frees nothing. `*self` of a zero-sized `T`
covers zero bytes. Owning it owns nothing, loading it reads the type's one
value, and storing it writes nothing. This is the ownership model taking a
zero-byte range, not a special case of boxes, and generic code over a box
needs no case on `sizeof(T)`.

A zero-byte allocation's address is not its own. Rust's dangling pointer is
the type's alignment, so two zero-sized boxes share one address, and a
dangling pointer may even equal a live allocation's. A new allocation is a
block whose bytes are disjoint from every other block's, which holds
trivially for zero bytes, but its address differs from another block's only
when both are known nonempty. An `allocates` whose size is not a positive
constant or a layout size its fields make positive returns a block marked
possibly empty, and a comparison of its address with another pointer is
decided only by the facts.

Decision (2026-12-01): this replaces an earlier plan in which the library
split on `if sizeof(T) != 0` around its allocation clauses. That split
forced every generic proof that makes or frees a box to case on the size;
a zero-byte allocation needs none.

### 3. What an abstract type owns, and its drop

Each type parameter `T` has an abstract type resource, `T(v)`: what a value
`v` of type `T` owns. It is opaque in generic code, as a trait object's state
is, and is passed, held and given up like any resource. At an instantiation
it is the concrete type's own type resource. `Box<u32>(v)` for `T =
Box<u32>`, and nothing for `u32`.

Holding a value of `T` holds its `T(v)`:

```click
type Box<T> {
    owns allocation(self, sizeof(T));
    owns *self;
    owns T(*self);
}
```

Dropping a value of `T` is an abstract drop: a call that consumes `T(v)`.
At an instantiation it is the type's drop glue, which consumes the same
resource. Drop glue generic over `T`, a container's, calls it for each value
it holds, and the bound `T: Copy` is no longer what makes a generic
container verifiable.

### Values that own memory, and `==`

Click's `==` is true equality: `a == b` says the two are one logical value,
so either may replace the other in any true statement. It is never
executed. Rust's `==` is `PartialEq`, an ordinary call with its own
contract; the two need not agree.

What a type's values are is the type's declaration. A value of a type with a
`type` declaration is its direct part together with the logical values of
the cells it owns through itself, `owns *self`. Ownership that is only
permission, `owns allocation(...)`, is not part of the value, and `owns
T(*self)` is already in the value of `*self` at `T`. With

```click
type Box<T> {
    owns allocation(self, sizeof(T));
    owns *self;
    owns T(*self);
}
```

a `Box<u32>` value is its address and the `u32` there, and a
`Box<Box<u32>>` value is its address and a `Box<u32>` value. A user's
`MyBox<T>` with the same kind of declaration has values of the same shape;
neither the kernel nor a front end knows `Box` by name
([library interfaces](../docs/concepts/library-interfaces.md), principle
3). A struct's value is its fields' values, so a box field contributes the
box's value.

A value is taken at a state: a parameter `x` at entry, `*result` at exit,
`old(*b)` at entry. Its owned part is what its cells hold in that state.
`==` is then plain equality of logical values, and it is true equality: two
boxes at one address in one state hold one value, and two boxes at different
addresses are never equal, whatever they hold, because a write through one
does not change the other. A proof that means address identity alone
compares the addresses, `b as (uint32*)`.

Lowering `a == b` at such a type states that equality in kernel terms: the
direct parts are equal, and each owned cell, read in its side's state, is
equal by its own type's `==`. Lowering follows the compared types and the
state each side is read in, so it stays fact-stable.

`Box::new`'s `ensures *result == x;` then says what Rust means by moving a
value into a box. At `T = Box<u32>` it gives the same inner address and the
same `u32`, so `fn wrap(b: Box<u32>) -> Box<Box<u32>>` proves
`**result == old(*b)` from the contract as written. No clause is added and
no syntax is new.

At an abstract `T`, a value of `T` is opaque, and an instantiation is the
concrete type's value. A generic proof holds `T(v)` without unfolding it, so
no step of it can change what `T(v)` owns, and a value of `T` it holds is
equal to itself in a later state. This is how `boxed<T>` proves
`*result == x` once for every `T`.

Decision (2026-12-04): this replaces taking a box's value to be its address
alone. With that meaning `Box::new`'s contract said nothing about the value
behind an inner box, and a generic contract could not say it: `T(x)` is
consumed and `T(*result)` produced, and owning memory permits writing it.
A model function on values or a clause marking a resource passed untouched
were considered and rejected. A box-only rule in the front end or the
kernel was rejected by principle 3: the value comes from the declaration.

### 4. Any `RandomThing<T>`

With 1-3 a generic struct or enum needs no model of its own:

- its layout is terms over its parameters' (1);
- its type resource is derived from its fields' type resources, as a
  concrete struct's is, where a field of type `T` contributes `T(field)` (3);
- its drop glue drops each field, `T`'s abstractly.

A library type whose invariant its own unsafe code keeps, `Vec<T>`'s spare
capacity or `Rc<T>`'s counts, states a `type` declaration as `Box<T>` does.
Everything else is derived.

## Soundness

A generic proof uses only facts true at every instantiation:

- the layout facts of section 1 hold for every Rust type;
- an allocation may be zero bytes, so a proof never relies on a box's
  allocation holding a byte, and an allocation not known to be nonempty is
  never taken to have an address of its own;
- `T(v)` is opaque: generic code cannot unfold it, so it cannot rely on what
  a particular `T` owns, and cannot change it: a value of `T` whose `T(v)`
  it holds unopened stays equal to itself (see "Values that own memory");
- a declared type's value is its direct part and its owned cells' values,
  so `==` stays true equality at every instantiation.

An instantiation substitutes the concrete terms into a proof already
checked for every value they can take. Nothing is checked again per
instance.

## Acceptance cases

1. `fn boxed<T>(x: T) -> Box<T>` and `fn unboxed<T>(b: Box<T>) -> T` verify
   once, and `unboxed(boxed(x))` at `u32` returns `x`.
2. The same at a zero-sized type, `()` or a crate unit struct: the box's
   allocation is zero bytes, no block is made or freed, and the box is not
   null.
3. `Box<Box<u32>>` through the generic functions: dropping the outer box
   frees the inner one, through `T(v)` at `T = Box<u32>`; boxing a box and
   moving it back out keeps the inner `u32` (`**result == old(*b)`).
4. `struct Wrap<T> { value: T, count: u32 }` gets a derived type resource and
   drop glue; `Wrap<Box<u32>>` drops its box.
5. A claim true only for some `T` is refused in generic code: `sizeof(T) >
   0`, `alignof(T) == 4`, or a read of what `T(v)` owns.

## Plan

Each step is one pull request.

1. `alignof(T)` as a layout term, and `aligned(p, a)` at a term `a`
   (implemented).
2. Zero-byte ranges: `*p` of a zero-sized type owns nothing, and loads and
   stores through it touch nothing (implemented;
   `design/charon-trial/zero-sized-boxes`).
3. `Box<T>` at a type parameter: guarded contract clauses at an abstract `T`
   (implemented as a general contract feature), `sizeof(T) <= isize::MAX`,
   zero-byte allocations with possibly-empty identities, the type resource
   `Box<T>(b)`, and `Box<T>` at a crate-struct type argument in the importer
   (implemented; `design/charon-trial/generic-boxes`, acceptance cases 1 and
   2, no written proof).
4. Abstract type resources `T(v)` and the abstract drop; lift the `Copy` and
   `Clone` bound on generic resources and drop glue (case 3).
   - 4a (implemented; `design/charon-trial/owned-generics`): `T(v)` keyed by
     the value (decided 2026-12-01 over keying by place). `type Box<T>` owns
     `T(*self)`; `Box::new` consumes `T(x)` and produces `T(*result)`; a
     by-value `x: T` consumes `T(x)` and `-> T` produces `T(result)`. At a
     concrete type `T(v)` is that type's resource or nothing; for an
     unbounded parameter, an opaque resource; a `Copy` parameter owns
     nothing. `Box<Box<u32>>` is typed and constructed.
   - `unboxed<T>` for an unbounded `T` (implemented;
     `design/charon-trial/owned-generics`): it consumes `Box<T>(b)` and
     returns `*b`. A whole `sizeof(T)` value a resource owns is one cell of
     type `T` (`ResourceCellLayout::name_range`), so `T(*self)` in `Box<T>`
     reads a value, and a `sizeof(T)` read is named by the last change to its
     object (`ProgramPoint::unchanged_since_extent`). Moving a box out of a
     box and acceptance case 3 remain.
   - Moving a box out of a box (implemented; `unwrap_nested` in
     `design/charon-trial/owned-generics`).
   - A declared type's value includes its owned cells' values, and an
     unopened `T(v)` keeps its value equal (section "Values that own
     memory"); with
     it `wrap`, `boxed` at `Box<u32>`, and `drop_nested`'s `result == x`
     prove from the contracts as written.
   - 4b, the abstract drop (implemented; `drop_nested`, `discard`,
     `discard_box` and `discard_nested` in
     `design/charon-trial/owned-generics`): the library's `mem::drop<T>`,
     `consumes T(x)`. The importer calls it for the compiler's drop of a
     value of a type parameter, and for the value in a box of a box or of a
     type parameter before `Box::drop`. At a concrete box type its contract
     is the box's resource, the library's own drop glue for a box; a crate
     struct's derived drop glue at `T` is step 5. Acceptance case 3 holds.
5. Derived type resources and drop glue for generic structs and enums (case
   4), then a first library container with its own `type` declaration.
   - Non-recursive generic structs (implemented; `wrap_value`,
     `discard_wrap` and `wrap_nested` in
     `design/charon-trial/owned-generics`): a generic struct with no box
     field owns what its fields' values own, `Wrap<T>(w)` is `T(w.value)`,
     written out transparently; a by-value value or result of one moves it;
     its drop is `mem::drop<Wrap<T>>`, a step consuming it, with no glue
     function. A struct holding a box (a list's node) keeps its sidecar's
     glue contract and its own resource. A named `Wrap<T>(v)` resource needs
     field access on a value in a resource body, which resource bodies do not
     have.
   - Type resources by type (implemented; `discard_boxed_wrap` and
     `boxed_wrap_nested` in `design/charon-trial/owned-generics`): the
     sidecar writer resolves each type a sidecar names by its own rule (a
     library `type` declaration at its arguments, a type parameter's `T(v)`,
     a generic struct's fields), not by box shapes, so `Box<Wrap<T>>` holds
     `T((*b).value)`. A field of abstract type in a whole object of symbolic
     layout is held by that object.

Paused here (2026-12-05) while the kernel's type representation is reworked
in another thread. Two box special cases remain in
`src/surface/parser/rust_type_resources.rs`:

- `Option<Box<R>>` is its own importer type (`Type::OptionBox`, the box's
  address or null), its sidecar `None`/`Some(b)` are rewritten to `0`/`b`,
  and its resource is written as `if p != 0 { owns Box<R>(p); }`. The
  direction agreed with the maintainer: `Option<T>` works as any generic
  enum, with no `Option` or `Box` case in the kernel (special lowering is
  acceptable). That is, `Option<Box<R>>` is a value of the library's
  `spec enum Option<T>` at `Box<R>` (spec datatypes already take pointer
  payloads, and resources already `match` on them), and a generic enum
  instance derives its type resource from its variants as a generic struct
  does from its fields: `Option<Box<R>>(o)` is `match o { Some(b) => owns
  Box<R>(b), None => {} }`. Safe Rust never reads an enum's bytes, so the
  null-pointer niche need not appear in the model.
- A struct field holding a box gains its box's resource by rewriting the
  field's `owns self.f;` clause (`owned_box_field`).

The first missing piece for the `Option` step is a Rust enum value stored in
memory, as a struct field. A prototype of `struct Slot { value: Option<u32>,
count: u32 }` found two gaps: the explicit layout check requires an opaque
(`InterfaceType::Parameter`) field to be 8-byte aligned, while `Option<u32>`
is 8 bytes aligned to 4 (algebraic values have one fixed model width,
`ABSTRACT_VALUE_WIDTH`, which may itself change with the type rework); and
`Elaborator::enum_program_value_type` does not treat an enum-typed
`SyntaxTerm::Field` as an enum value, so `s.value` does not lower in a
contract. Then: enum drop glue (drop the payload of the variant held),
`Option<Box<R>>` as `Type::Enum`, and removing `Type::OptionBox`. `Vec<T>`
is the acceptance test after both cases are gone.

Acceptance case 5 is part of every step.

## Design check

```text
- Part: fast — layout facts and the `aligned` fact at a term (kernel);
  frontend — the library contracts, the importer and sidecar spellings;
  slow — none planned
- Why this part: an abstract type's layout facts are constructed where its
  layout is first named, and an instance substitutes terms into a checked
  proof; nothing is searched
- Fast: per abstract type a proof names, a constant number of layout facts;
  `aligned(p, alignof(T))` is checked by the term's identity, one lookup;
  a zero-byte range is an empty range, no walk; whether a new allocation may
  be empty is read from the contract's size term and kept in its identity
- Slow: none
- Fact-stable: `sizeof(T)` and `alignof(T)` are terms fixed by the type,
  never chosen by facts
- Failure: acceptance case 5
```

## Open questions

- **Uninhabited types.** `!` and empty enums have size 0 and no values.
  Generic code cannot tell them from `()`, and the model treats a value of
  one as unreachable where one is produced. Nothing here depends on it.
- **`?Sized` types.** `Box<[T]>` and `Box<dyn Trait>` are not abstract
  `Sized` types and are out of scope. They need wide pointers, as Rust slices
  have today.
