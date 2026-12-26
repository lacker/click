# Click library

This page covers the modules you can use in a proof and the contracts
Click supplies for calls to C, C++ and Rust libraries. The declarations live
in [`library/`](https://github.com/clicklang/click/tree/master/library).

## Layers

Each library declaration is in one of three layers, and its layer decides
how far it is trusted:

- **Verifier primitives** are part of the language, not the library. The
  kernel gives meaning to the abstract resources `mutex_guard`, `mutex_live`,
  `mutex_use`, `publisher`, `subscriber`, `authority` and `allocation`.
  Their declarations sit in `library/primitives.click` and are documented under
  [verifier primitives](../language/index.md#verifier-primitives) in the
  language reference, not here.
- **Language library interfaces** describe calls to C, C++ and Rust
  libraries. Click assumes their contracts and checks the caller's
  obligations. A module can also export proof helpers. For example,
  `click::c::string` supplies the contract for `strlen` and the predicate
  `string::len`. The C front end handles
  [heap allocation](../language/c.md#heap-allocation) directly. See
  [library interfaces](../../concepts/library-interfaces.md) for how
  contracts are selected and [trust](../../concepts/trust.md#library-interfaces)
  for the assumptions.
- **The specification library** supplies types, pure functions, predicates,
  theorems and axioms. Click checks theorem proofs or matches declarations
  against kernel builders. Axioms, including the floating-point order laws
  and the `click::rust::vec` axioms, are trusted. See
  [the Click library](../../concepts/trust.md#the-click-library).

## Modules

| Module | Seen | Layer |
| --- | --- | --- |
| [`click::primitives`](../language/index.md#verifier-primitives) | implicit | verifier primitives |
| [`click::nat`](#clicknat) | implicit | specification |
| [`click::list`](#clicklist) | implicit | specification |
| [`click::option`](#clickoption) | implicit | specification |
| [`click::result`](#clickresult) | implicit | specification |
| [`click::fold`](#clickfold) | `import click::fold;` | specification |
| [`click::int_range`](#clickint_range) | implicit | specification |
| [`click::integer`](#clickinteger) | `import click::integer;` | specification |
| [`click::range`](#clickrange) | `import click::range;` | specification |
| [`click::float_order`](#floating-point-order) | `import click::float_order;` | specification, with trusted axioms |
| [`click::permutation`](#clickpermutation) | `import click::permutation;` | specification |
| [`click::bytes`](#clickbytes) | `import click::bytes;`, or with `click::c::string` | specification |
| [`click::c::stdarg`](#clickcstdarg) | `import click::c::stdarg;`, or when a contract declares `...args` | C language interface |
| [`click::c::stdio`](#clickcstdio) | `import click::c::stdio;`, or with the projected `<stdio.h>` | C library interface |
| [Formatted output contracts](#formatted-output-contracts) | C calls to `fprintf`, `printf` or `snprintf` | C library interface |
| [`click::c::assert`](#clickcassert) | C declaration or call of `__builtin_abort` | C library interface |
| [`click::c::errno`](#clickcerrno) | C declaration or call of `__errno_location` | C library interface |
| [`click::c::math`](#clickcmath) | C declaration or call of a modeled math function | C library interface |
| [`click::c::string`](#clickcstring) | `import click::c::string;`, or when the C declares or calls a modeled string function | C library interface and specification |
| [`click::cpp::vector_state`](#c-standard-library-interfaces) | `import click::cpp::vector_state;` | specification |
| [C++ standard library interfaces](#c-standard-library-interfaces), `library/cpp/` (not a module) | when a C++ import calls one of its functions | C++ library interface |
| [`click::rust::i8` ... `click::rust::usize`](#clickrusti8-through-clickrustusize) | `import click::rust::u32;`; named by path in Rust core-method contracts | specification |
| [`click::rust::option`](#clickrustoption) | `import click::rust::option;` | specification |
| [`click::rust::result`](#clickrustresult) | `import click::rust::result;` | specification |
| [`click::rust::vec`](#clickrustvec) | `import click::rust::vec;` | specification, with trusted axioms |
| [`click::rust::slice`](#clickrustslice) | `import click::rust::slice;` | specification |
| [`click::rust::str`](#clickruststr) | `import click::rust::str;`, or with a Rust sidecar's `&str` value | specification |
| [Rust core interfaces](#rust-core-interfaces), `library/rust/core.interface.click` and `library/rust/index.interface.click` | when a Rust import calls one of its methods | Rust library interface |
| [Rust integer methods](#rust-integer-methods), `library/rust/integers.interface.click` | when a Rust import calls one of its methods | Rust library interface |
| [Rust string slice methods](#rust-string-slice-methods), `library/rust/str.interface.click` (not a module) | when a Rust import calls one of its methods | Rust library interface |
| [`click::separation`](#clickseparation) | `import click::separation;` | specification |

A full path such as `click::integer::le_of_lt` works without an import. Write `import click::integer;`
to use `integer::le_of_lt`, or `import click::integer::{le_of_lt};` to
use `le_of_lt` alone. See
[Click library imports](../../concepts/sidecars.md#click-library-imports).

## Checking this page

Every declaration below is copied exactly from the library and checked by the
documentation gate. The same gate compares declaration names bidirectionally,
so adding, removing, or changing a public symbol requires a matching reference
update.
A C++ or Rust library interface is named by the path it models,
`std::span<T>::size` or `Vec::push`, and the gate checks that the tests its
**Verified use** cites call it.

A proof inside the library sees only the library theorems declared above
it, in module order. Built-in tactics apply library theorems by name without
a citation, so declaration order is what keeps library proofs acyclic; a
proof that cites a later theorem of its own module is refused with that
reason. Sidecars apply library theorems as declarations and are not limited
this way.

`reveal` adds the defining equality for a pure function call or the defining
equivalence for a predicate. A proof can also apply a theorem stating the
needed consequence when its requirements are available.

## `click::nat`

Source: `library/nat.click`, implicit.

### Natural numbers

`Nat` is an ordinary recursive logical datatype: `Zero` and `Succ(Nat)`.
Its values are mathematical naturals, with no machine-width bound or wrapping.
Unknown naturals remain symbolic; they are not eagerly built as successor chains.
Addition is a pure recursive definition with checked induction proofs, not a new
kernel arithmetic primitive. Checked `to_integer` and `to_nat` conversions are
available; this slice does not add numeral sugar or implicit conversions to C
integers.

### `Nat`

```click
spec enum Nat {
    Zero,
    Succ(Nat),
}
```

**Verified use:** [`mdtests/stdlib_nat.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_nat.md).

`to_integer(n)` observes a `Nat` as an exact Integer. `to_nat(z)` requires
`z >= 0` and remains symbolic even for large values. These conversions have
checked builtin meanings, and the laws below relate the two domains without
coercions.

### `nat::to_integer_zero`

```click
theorem to_integer_zero() {
    ensures to_integer(Nat::Zero) == 0;
}
```

### `nat::to_integer_succ`

```click
theorem to_integer_succ(n: Nat) {
    ensures to_integer(Nat::Succ(n)) == to_integer(n) + 1;
}
```

### `nat::to_integer_nonnegative`

```click
theorem to_integer_nonnegative(n: Nat) {
    ensures to_integer(n) >= 0;
}
```

### `nat::to_nat_to_integer`

```click
theorem to_nat_to_integer(n: Nat) {
    ensures to_nat(to_integer(n)) == n;
}
```

### `nat::to_integer_to_nat`

```click
theorem to_integer_to_nat(z: Integer) {
    requires z >= 0;
    ensures to_integer(to_nat(z)) == z;
}
```

### `nat::to_nat_zero`

```click
theorem to_nat_zero() {
    ensures to_nat(0) == Nat::Zero;
}
```

### `nat::add`

```click
function add(left: Nat, right: Nat) -> Nat
    decreases left
{
    match left {
        Nat::Zero => right,
        Nat::Succ(previous) => Nat::Succ(nat::add(previous, right)),
    }
}
```

**Verified use:** [`mdtests/stdlib_nat.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_nat.md).

### `nat::add_left_identity`

```click
theorem add_left_identity(n: Nat) {
    ensures nat::add(Nat::Zero, n) == n by {
        reveal(nat::add(Nat::Zero, n));
        close();
    }
}
```

**Verified use:** [`mdtests/stdlib_nat.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_nat.md).

### `nat::add_succ_left`

```click
theorem add_succ_left(n: Nat, m: Nat) {
    ensures nat::add(Nat::Succ(n), m) == Nat::Succ(nat::add(n, m)) by {
        reveal(nat::add(Nat::Succ(n), m));
        close();
    }
}
```

**Verified use:** [`mdtests/stdlib_nat.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_nat.md).

### `nat::to_integer_add`

The ordinary structural addition agrees with exact Integer addition. Its proof
uses Nat induction and explicit, locally checked linear certificates.

```click
theorem to_integer_add(n: Nat, m: Nat) {
    ensures to_integer(nat::add(n, m)) == to_integer(n) + to_integer(m) by {
        let ih = induct(n);
        match n {
            Nat::Zero => {
                reveal(nat::add(Nat::Zero, m));
                apply(nat::to_integer_zero());
                rewrite(to_integer(Nat::Zero), 0);
                close();
            }
            Nat::Succ(previous) => {
                reveal(nat::add(Nat::Succ(previous), m));
                rewrite(nat::add(Nat::Succ(previous), m), Nat::Succ(nat::add(previous, m)));
                apply(nat::to_integer_succ(nat::add(previous, m)));
                apply(ih(previous));
                apply(nat::to_integer_succ(previous));
                rewrite(to_integer(Nat::Succ(nat::add(previous, m))), to_integer(nat::add(previous, m)) + 1);
                rewrite(to_integer(nat::add(previous, m)), to_integer(previous) + to_integer(m));
                rewrite(to_integer(Nat::Succ(previous)), to_integer(previous) + 1);
                close();
            }
        }
    }
}
```

### `nat::add_right_identity`

```click
theorem add_right_identity(n: Nat) {
    ensures nat::add(n, Nat::Zero) == n by {
        let ih = induct(n);
        match n {
            Nat::Zero => {
                reveal(nat::add(Nat::Zero, Nat::Zero));
                close();
            }
            Nat::Succ(previous) => {
                apply(ih(previous));
                reveal(nat::add(Nat::Succ(previous), Nat::Zero));
                rewrite(nat::add(Nat::Succ(previous), Nat::Zero), Nat::Succ(nat::add(previous, Nat::Zero)));
                rewrite(nat::add(previous, Nat::Zero), previous);
                close();
            }
        }
    }
}
```

**Verified use:** [`mdtests/stdlib_nat.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_nat.md).

### `nat::add_succ_right`

```click
theorem add_succ_right(n: Nat, m: Nat) {
    ensures nat::add(n, Nat::Succ(m)) == Nat::Succ(nat::add(n, m)) by {
        let ih = induct(n);
        match n {
            Nat::Zero => {
                reveal(nat::add(Nat::Zero, Nat::Succ(m)));
                reveal(nat::add(Nat::Zero, m));
                close();
            }
            Nat::Succ(previous) => {
                apply(ih(previous));
                reveal(nat::add(Nat::Succ(previous), Nat::Succ(m)));
                rewrite(nat::add(Nat::Succ(previous), Nat::Succ(m)), Nat::Succ(nat::add(previous, Nat::Succ(m))));
                reveal(nat::add(Nat::Succ(previous), m));
                rewrite(nat::add(Nat::Succ(previous), m), Nat::Succ(nat::add(previous, m)));
                rewrite(nat::add(previous, Nat::Succ(m)), Nat::Succ(nat::add(previous, m)));
                close();
            }
        }
    }
}
```

**Verified use:** [`mdtests/stdlib_nat.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_nat.md).

### `nat::add_associative`

```click
theorem add_associative(a: Nat, b: Nat, c: Nat) {
    ensures nat::add(nat::add(a, b), c) == nat::add(a, nat::add(b, c)) by {
        let ih = induct(a);
        match a {
            Nat::Zero => {
                reveal(nat::add(Nat::Zero, b));
                reveal(nat::add(Nat::Zero, nat::add(b, c)));
                close();
            }
            Nat::Succ(previous) => {
                apply(ih(previous));
                apply(nat::add_succ_left(previous, b));
                rewrite(nat::add(Nat::Succ(previous), b), Nat::Succ(nat::add(previous, b)));
                apply(nat::add_succ_left(nat::add(previous, b), c));
                rewrite(nat::add(Nat::Succ(nat::add(previous, b)), c), Nat::Succ(nat::add(nat::add(previous, b), c)));
                apply(nat::add_succ_left(previous, nat::add(b, c)));
                rewrite(nat::add(Nat::Succ(previous), nat::add(b, c)), Nat::Succ(nat::add(previous, nat::add(b, c))));
                rewrite(nat::add(nat::add(previous, b), c), nat::add(previous, nat::add(b, c)));
                close();
            }
        }
    }
}
```

**Verified use:** [`mdtests/stdlib_nat.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_nat.md).

### `nat::add_commutative`

```click
theorem add_commutative(a: Nat, b: Nat) {
    ensures nat::add(a, b) == nat::add(b, a) by {
        let ih = induct(a);
        match a {
            Nat::Zero => {
                reveal(nat::add(Nat::Zero, b));
                apply(nat::add_right_identity(b));
                rewrite(nat::add(b, Nat::Zero), b);
                close();
            }
            Nat::Succ(previous) => {
                apply(ih(previous));
                reveal(nat::add(Nat::Succ(previous), b));
                rewrite(nat::add(Nat::Succ(previous), b), Nat::Succ(nat::add(previous, b)));
                apply(nat::add_succ_right(b, previous));
                rewrite(nat::add(b, Nat::Succ(previous)), Nat::Succ(nat::add(b, previous)));
                rewrite(nat::add(previous, b), nat::add(b, previous));
                close();
            }
        }
    }
}
```

**Verified use:** [`mdtests/stdlib_nat.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_nat.md).

## `click::list`

Source: `library/list.click`, implicit. `List` and its constructors keep bare names; functions and theorems are written `list::name`.

### Lists

`List<T>` is an immutable logical value, not a C layout or ownership resource.
It preserves order and multiplicity. Use explicit constructors and the functions
below; `[]`, `++`, and `in` still use the older sequence representation.

### `List`

```click
spec enum List<T> {
    Nil,
    Cons(T, List<T>),
}
```

**Verified use:** [`mdtests/stdlib_list.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_list.md).

### `list::append`

```click
function append<T>(xs: List<T>, ys: List<T>) -> List<T>
    decreases xs
{
    match xs {
        List::Nil => ys,
        List::Cons(head, tail) => List<T>::Cons(head, list::append(tail, ys)),
    }
}
```

**Verified use:** [`mdtests/stdlib_list.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_list.md).

### `list::contains`

```click
function contains<T>(xs: List<T>, value: T) -> Bool
    decreases xs
{
    match xs {
        List::Nil => false,
        List::Cons(head, tail) =>
            if head == value { true } else { list::contains(tail, value) },
    }
}
```

Returns `true` for membership and `false` otherwise, using element
equality. A call written alone is a claim: `ensures list::contains(xs, v);`
means `list::contains(xs, v) == true`.
Its checked laws support C scalar, pointer, and algebraic-valued elements,
including nested lists. Comparisons of unknown algebraic values stay symbolic.

**Verified use:** [`mdtests/stdlib_list.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_list.md).

### `list::append_left_identity`

```click
theorem append_left_identity<T>(xs: List<T>) {
    ensures list::append(List<T>::Nil, xs) == xs by {
        reveal(list::append(List<T>::Nil, xs));
        close();
    }
}
```

**Verified use:** [`mdtests/stdlib_list.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_list.md).

### `list::append_right_identity`

```click
theorem append_right_identity<T>(xs: List<T>) {
    ensures list::append(xs, List<T>::Nil) == xs by {
        let ih = induct(xs);
        match xs {
            List::Nil => {
                reveal(list::append(List<T>::Nil, List<T>::Nil));
                close();
            }
            List::Cons(head, tail) => {
                apply(ih(tail));
                reveal(list::append(List<T>::Cons(head, tail), List<T>::Nil));
                rewrite(list::append(List<T>::Cons(head, tail), List<T>::Nil),
                    List<T>::Cons(head, list::append(tail, List<T>::Nil)));
                rewrite(list::append(tail, List<T>::Nil), tail);
                close();
            }
        }
    }
}
```

**Verified use:** [`mdtests/stdlib_list.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_list.md).

### `list::append_cons`

```click
theorem append_cons<T>(head: T, tail: List<T>, ys: List<T>) {
    ensures list::append(List<T>::Cons(head, tail), ys)
        == List<T>::Cons(head, list::append(tail, ys)) by {
        reveal(list::append(List<T>::Cons(head, tail), ys));
        close();
    }
}
```

**Verified use:** [`mdtests/stdlib_list.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_list.md).

### `list::append_associative`

```click
theorem append_associative<T>(xs: List<T>, ys: List<T>, zs: List<T>) {
    ensures list::append(list::append(xs, ys), zs)
        == list::append(xs, list::append(ys, zs)) by {
        let ih = induct(xs);
        match xs {
            List::Nil => {
                reveal(list::append(List<T>::Nil, ys));
                reveal(list::append(List<T>::Nil, list::append(ys, zs)));
                close();
            }
            List::Cons(head, tail) => {
                apply(ih(tail));
                apply(list::append_cons(head, tail, ys));
                rewrite(list::append(List<T>::Cons(head, tail), ys), List<T>::Cons(head, list::append(tail, ys)));
                apply(list::append_cons(head, list::append(tail, ys), zs));
                rewrite(list::append(List<T>::Cons(head, list::append(tail, ys)), zs), List<T>::Cons(head, list::append(list::append(tail, ys), zs)));
                apply(list::append_cons(head, tail, list::append(ys, zs)));
                rewrite(list::append(List<T>::Cons(head, tail), list::append(ys, zs)), List<T>::Cons(head, list::append(tail, list::append(ys, zs))));
                rewrite(list::append(list::append(tail, ys), zs), list::append(tail, list::append(ys, zs)));
                close();
            }
        }
    }
}
```

**Verified use:** [`mdtests/stdlib_list.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_list.md).

### `list::contains_nil`

```click
theorem contains_nil<T>(value: T) {
    ensures list::contains(List<T>::Nil, value) == false by {
        reveal(list::contains(List<T>::Nil, value));
        close();
    }
}
```

**Verified use:** [`mdtests/stdlib_list.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_list.md).

### `list::contains_cons`

```click
theorem contains_cons<T>(head: T, tail: List<T>, value: T) {
    ensures list::contains(List<T>::Cons(head, tail), value)
        == if head == value { true } else { list::contains(tail, value) } by {
        reveal(list::contains(List<T>::Cons(head, tail), value));
        close();
    }
}
```

**Verified use:** [`mdtests/stdlib_list.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_list.md).

### `list::contains_append`

```click
theorem contains_append<T>(xs: List<T>, ys: List<T>, value: T) {
    ensures list::contains(list::append(xs, ys), value)
        == if list::contains(xs, value) { true } else { list::contains(ys, value) } by {
        let ih = induct(xs);
        match xs {
            List::Nil => {
                reveal(list::append(List<T>::Nil, ys));
                reveal(list::contains(List<T>::Nil, value));
                close();
            }
            List::Cons(head, tail) => {
                apply(ih(tail));
                apply(list::append_cons(head, tail, ys));
                rewrite(list::append(List<T>::Cons(head, tail), ys), List<T>::Cons(head, list::append(tail, ys)));
                if head == value {
                    apply(list::contains_cons(head, list::append(tail, ys), value));
                    rewrite(list::contains(List<T>::Cons(head, list::append(tail, ys)), value), if head == value { true } else { list::contains(list::append(tail, ys), value) });
                    apply(list::contains_cons(head, tail, value));
                    rewrite(list::contains(List<T>::Cons(head, tail), value), if head == value { true } else { list::contains(tail, value) });
                    have (if head == value { true } else { list::contains(list::append(tail, ys), value) }) == true by close();
                    have (if head == value { true } else { list::contains(tail, value) }) == true by close();
                    have (if (if head == value { true } else { list::contains(tail, value) }) { true } else { list::contains(ys, value) }) == true by {
                        rewrite((if head == value { true } else { list::contains(tail, value) }), true);
                        close();
                    }
                    rewrite((if (if head == value { true } else { list::contains(tail, value) }) { true } else { list::contains(ys, value) }), true);
                    close();
                } else {
                    apply(list::contains_cons(head, list::append(tail, ys), value));
                    rewrite(list::contains(List<T>::Cons(head, list::append(tail, ys)), value), if head == value { true } else { list::contains(list::append(tail, ys), value) });
                    apply(list::contains_cons(head, tail, value));
                    rewrite(list::contains(List<T>::Cons(head, tail), value), if head == value { true } else { list::contains(tail, value) });
                    rewrite(list::contains(list::append(tail, ys), value), if list::contains(tail, value) { true } else { list::contains(ys, value) });
                    have (if head == value { true } else { list::contains(tail, value) }) == list::contains(tail, value) by close();
                    rewrite((if head == value { true } else { list::contains(tail, value) }), list::contains(tail, value));
                    close();
                }
            }
        }
    }
}
```

Membership through append, proved by structural induction with explicit
conditional reduction in each constructor case.

**Verified use:** [`mdtests/stdlib_list_compositionality.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_list_compositionality.md).

### Natural-valued lengths

`list::length` returns `Nat`, so a length cannot be negative or overflow.
These laws hold for arbitrary element types, including nested lists.

### `list::length`

```click
function length<T>(xs: List<T>) -> Nat
    decreases xs
{
    match xs {
        List::Nil => Nat::Zero,
        List::Cons(head, tail) => Nat::Succ(list::length(tail)),
    }
}
```

**Verified use:** [`mdtests/stdlib_list_length.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_list_length.md).

### `list::length_nil`

```click
theorem length_nil<T>(xs: List<T>) {
    requires xs == List<T>::Nil;
    ensures list::length(xs) == Nat::Zero by {
        rewrite(xs, List<T>::Nil);
        reveal(list::length(List<T>::Nil));
        close();
    }
}
```

**Verified use:** [`mdtests/stdlib_list_length.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_list_length.md).

### `list::length_cons`

```click
theorem length_cons<T>(head: T, tail: List<T>) {
    ensures list::length(List<T>::Cons(head, tail)) == Nat::Succ(list::length(tail)) by {
        reveal(list::length(List<T>::Cons(head, tail)));
        close();
    }
}
```

**Verified use:** [`mdtests/stdlib_list_length.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_list_length.md).

### `list::length_append`

```click
theorem length_append<T>(xs: List<T>, ys: List<T>) {
    ensures list::length(list::append(xs, ys)) == nat::add(list::length(xs), list::length(ys)) by {
        let ih = induct(xs);
        match xs {
            List::Nil => {
                reveal(list::append(List<T>::Nil, ys));
                reveal(list::length(List<T>::Nil));
                reveal(nat::add(Nat::Zero, list::length(ys)));
                close();
            }
            List::Cons(head, tail) => {
                apply(ih(tail));
                apply(list::append_cons(head, tail, ys));
                rewrite(list::append(List<T>::Cons(head, tail), ys), List<T>::Cons(head, list::append(tail, ys)));
                apply(list::length_cons(head, list::append(tail, ys)));
                rewrite(list::length(List<T>::Cons(head, list::append(tail, ys))), Nat::Succ(list::length(list::append(tail, ys))));
                apply(list::length_cons(head, tail));
                rewrite(list::length(List<T>::Cons(head, tail)), Nat::Succ(list::length(tail)));
                apply(nat::add_succ_left(list::length(tail), list::length(ys)));
                rewrite(nat::add(Nat::Succ(list::length(tail)), list::length(ys)), Nat::Succ(nat::add(list::length(tail), list::length(ys))));
                rewrite(list::length(list::append(tail, ys)), nat::add(list::length(tail), list::length(ys)));
                close();
            }
        }
    }
}
```

**Verified use:** [`mdtests/stdlib_list_length.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_list_length.md).

## `click::option`

Source: `library/option.click`, implicit.

### `Option`

```click
spec enum Option<T> {
    None,
    Some(T),
}
```

**Meaning:** An optional value. A Rust `Option<u32>` parameter or result is
this value in a contract: `ensures result == Option<u32>::Some(x);`. The
importer lays the Rust value out itself; a contract never reads that layout.

## `click::result`

Source: `library/result.click`, implicit.

### `Result`

```click
spec enum Result<T, E> {
    Ok(T),
    Err(E),
}
```

**Meaning:** A value or an error. A Rust `Result<u32, u8>` parameter or result
is this value in a contract: `ensures result == Result<u32, u8>::Ok(x);`. As
for `Option`, the importer lays the Rust value out itself.

## `click::fold`

The range fold laws in `library/fold.click` use a mathematical
`Integer` accumulator. The name prefix selects the index type. Pass the
start, exclusive end, initial value and step function in that order.
An empty range returns the initial value. For a nonempty range, use
`last` to separate its final item. Use `append` to extend a prefix by one.
Machine endpoints must have room for that increment.

### `fold::int32_empty`

```click
theorem int32_empty(lo: int32, hi: int32, init: Integer, step: fn(Integer, int32) -> Integer) {
    requires hi <= lo;
    ensures (lo..hi).fold(init, step) == init by {
        apply(integer_range_fold_empty((lo..hi).fold(init, step)));
    }
}
```

**Verified use** in [range fold laws](https://github.com/clicklang/click/blob/master/mdtests/fold_library_laws.md).

### `fold::int32_append`

```click
theorem int32_append(lo: int32, hi: int32, init: Integer, step: fn(Integer, int32) -> Integer) {
    requires lo <= hi;
    requires hi < 2147483647;
    ensures (lo..hi + 1).fold(init, step) == step((lo..hi).fold(init, step), hi) by {
        apply(integer_range_fold_append((lo..hi).fold(init, step)));
    }
}
```

**Verified use** in [range fold laws](https://github.com/clicklang/click/blob/master/mdtests/fold_library_laws.md).

### `fold::int32_last`

```click
theorem int32_last(lo: int32, hi: int32, init: Integer, step: fn(Integer, int32) -> Integer) {
    requires lo < hi;
    ensures (lo..hi).fold(init, step) == step((lo..hi - 1).fold(init, step), hi - 1) by {
        apply(click::integer::le_sub_one_of_lt(to_integer(lo), to_integer(hi)));
        apply(click::integer::le_trans(-2147483648, to_integer(lo), to_integer(hi) - 1));
        have to_integer(hi) - 1 + 1 == to_integer(hi) by { close(); }
        apply(click::integer::lt_of_add_one_le(to_integer(hi) - 1, 2147483647));
        apply(click::integer::le_of_lt(to_integer(hi) - 1, 2147483647));
        have to_integer(hi - 1) == to_integer(hi) - 1 by { close(); }
        apply(integer_range_fold_append((lo..hi - 1).fold(init, step)));
    }
}
```

**Verified use** in [range fold laws](https://github.com/clicklang/click/blob/master/mdtests/fold_library_laws.md).

### `fold::uint64_empty`

```click
theorem uint64_empty(lo: uint64, hi: uint64, init: Integer, step: fn(Integer, uint64) -> Integer) {
    requires hi <= lo;
    ensures (lo..hi).fold(init, step) == init by {
        apply(integer_range_fold_empty((lo..hi).fold(init, step)));
    }
}
```

**Verified use** in [range fold laws](https://github.com/clicklang/click/blob/master/mdtests/fold_library_laws.md).

### `fold::uint64_append`

```click
theorem uint64_append(lo: uint64, hi: uint64, init: Integer, step: fn(Integer, uint64) -> Integer) {
    requires lo <= hi;
    requires hi < 18446744073709551615u64;
    ensures (lo..hi + 1u64).fold(init, step) == step((lo..hi).fold(init, step), hi) by {
        apply(integer_range_fold_append((lo..hi).fold(init, step)));
    }
}
```

**Verified use** in [range fold laws](https://github.com/clicklang/click/blob/master/mdtests/fold_library_laws.md).

### `fold::uint64_last`

```click
theorem uint64_last(lo: uint64, hi: uint64, init: Integer, step: fn(Integer, uint64) -> Integer) {
    requires lo < hi;
    ensures (lo..hi).fold(init, step) == step((lo..hi - 1u64).fold(init, step), hi - 1u64) by {
        apply(click::integer::le_sub_one_of_lt(to_integer(lo), to_integer(hi)));
        apply(click::integer::le_trans(0, to_integer(lo), to_integer(hi) - 1));
        have to_integer(hi) - 1 + 1 == to_integer(hi) by { close(); }
        apply(click::integer::lt_of_add_one_le(to_integer(hi) - 1, 18446744073709551615));
        apply(click::integer::le_of_lt(to_integer(hi) - 1, 18446744073709551615));
        have to_integer(hi - 1u64) == to_integer(hi) - 1 by { close(); }
        apply(integer_range_fold_append((lo..hi - 1u64).fold(init, step)));
    }
}
```

**Verified use** in [range fold laws](https://github.com/clicklang/click/blob/master/mdtests/fold_library_laws.md).

### `fold::integer_empty`

```click
theorem integer_empty(lo: Integer, hi: Integer, init: Integer, step: fn(Integer, Integer) -> Integer) {
    requires hi <= lo;
    ensures (lo..hi).fold(init, step) == init by {
        apply(integer_range_fold_empty((lo..hi).fold(init, step)));
    }
}
```

**Verified use** in [range fold laws](https://github.com/clicklang/click/blob/master/mdtests/fold_library_laws.md).

### `fold::integer_append`

```click
theorem integer_append(lo: Integer, hi: Integer, init: Integer, step: fn(Integer, Integer) -> Integer) {
    requires lo <= hi;
    ensures (lo..hi + 1).fold(init, step) == step((lo..hi).fold(init, step), hi) by {
        apply(integer_range_fold_append((lo..hi).fold(init, step)));
    }
}
```

**Verified use** in [range fold laws](https://github.com/clicklang/click/blob/master/mdtests/fold_library_laws.md).

### `fold::integer_last`

```click
theorem integer_last(lo: Integer, hi: Integer, init: Integer, step: fn(Integer, Integer) -> Integer) {
    requires lo < hi;
    ensures (lo..hi).fold(init, step) == step((lo..hi - 1).fold(init, step), hi - 1) by {
        apply(integer_range_fold_append((lo..hi - 1).fold(init, step)));
        have hi - 1 + 1 == hi;
    }
}
```

**Verified use** in [range fold laws](https://github.com/clicklang/click/blob/master/mdtests/fold_library_laws.md).

## `click::int_range`

The implicit module `library/int_range.click` declares the open
[bound](../language/grammar.md#bound-laws) `IntRange`. Write
`IntRange::value(x)`, `IntRange::clamp<T>(n)` and
`apply(IntRange::read<T>(n))`. The observing function is injective because
`rebuild` recovers the input. The image is the whole inclusive interval
because `read` gives the exact result inside its limits. This bound alone
supplies neither literal syntax nor machine arithmetic.

See [a user-defined instance](https://github.com/clicklang/click/blob/master/mdtests/bound_direction.md)
and [the ten native formats](https://github.com/clicklang/click/blob/master/mdtests/int_range_native.md).

```click
// Total conversions between a logical value and its inclusive interval.
function clip(n: Integer, l: Integer, h: Integer) -> Integer {
    if n < l { l } else { if n > h { h } else { n } }
}

theorem clip_inside(n: Integer, l: Integer, h: Integer) {
    requires l <= n;
    requires n <= h;
    ensures int_range::clip(n, l, h) == n by {
        reveal(int_range::clip(n, l, h));
        have not (n < l) by { close(); }
        have not (n > h) by { close(); }
        have (if n > h { h } else { n }) == n by { close(); }
        have (if n < l { l } else { if n > h { h } else { n } }) ==
            (if n > h { h } else { n }) by { close(); }
        close();
    }
}

theorem clip_range(x: Integer, l: Integer, h: Integer) {
    requires l <= h;
    ensures l <= int_range::clip(x, l, h) by {
        reveal(int_range::clip(x, l, h));
        if x < l { close(); } else {
            if x > h { close(); } else { close(); }
        }
    }
    ensures int_range::clip(x, l, h) <= h by {
        reveal(int_range::clip(x, l, h));
        if x < l { close(); } else {
            if x > h { close(); } else { close(); }
        }
    }
}

bound IntRange<T> {
    function lo() -> Integer;
    function hi() -> Integer;
    function value(x: T) -> Integer;
    function clamp(n: Integer) -> T;

    law limits() {
        ensures lo() <= hi();
    }
    law read(n: Integer) {
        ensures value(clamp(n)) == int_range::clip(n, lo(), hi());
    }
    law rebuild(x: T) {
        ensures clamp(value(x)) == x;
    }
}
```

### Native range instances

The specific functions and theorem names below are qualified by `int_range::`.
Each declaration selects `to_integer` for its observation. Clipping keeps the
input of every exact conversion in range.

```click
function lo_int8() -> Integer { -128 }
function hi_int8() -> Integer { 127 }
function clamp_int8(n: Integer) -> int8 {
    to_int8(int_range::clip(n, -128, 127))
}

theorem limits_int8() {
    ensures int_range::lo_int8() <= int_range::hi_int8() by {
        reveal(int_range::lo_int8());
        reveal(int_range::hi_int8());
        close();
    }
}

theorem read_int8(n: Integer) {
    ensures to_integer(int_range::clamp_int8(n)) == int_range::clip(n, int_range::lo_int8(), int_range::hi_int8()) by {
        reveal(int_range::lo_int8());
        reveal(int_range::hi_int8());
        rewrite(int_range::lo_int8(), (-128 : Integer));
        rewrite(int_range::hi_int8(), (127 : Integer));
        apply(int_range::clip_range(n, -128, 127));
        have to_integer(to_int8(int_range::clip(n, -128, 127))) == int_range::clip(n, -128, 127);
        reveal(int_range::clamp_int8(n));
        close();
    }
}

theorem rebuild_int8(x: int8) {
    ensures int_range::clamp_int8(to_integer(x)) == x by {
        reveal(int_range::lo_int8());
        reveal(int_range::hi_int8());
        have int_range::lo_int8() <= to_integer(x);
        have to_integer(x) <= int_range::hi_int8();
        apply(int_range::clip_inside(to_integer(x), int_range::lo_int8(), int_range::hi_int8()));
        apply(int_range::read_int8(to_integer(x)));
        have to_integer(int_range::clamp_int8(to_integer(x))) == to_integer(x);
        close();
    }
}

instance IntRange<int8> {
    function lo = int_range::lo_int8;
    function hi = int_range::hi_int8;
    function value = to_integer;
    function clamp = int_range::clamp_int8;
    law limits = int_range::limits_int8;
    law read = int_range::read_int8;
    law rebuild = int_range::rebuild_int8;
}

function lo_int16() -> Integer { -32768 }
function hi_int16() -> Integer { 32767 }
function clamp_int16(n: Integer) -> int16 {
    to_int16(int_range::clip(n, -32768, 32767))
}

theorem limits_int16() {
    ensures int_range::lo_int16() <= int_range::hi_int16() by {
        reveal(int_range::lo_int16());
        reveal(int_range::hi_int16());
        close();
    }
}

theorem read_int16(n: Integer) {
    ensures to_integer(int_range::clamp_int16(n)) == int_range::clip(n, int_range::lo_int16(), int_range::hi_int16()) by {
        reveal(int_range::lo_int16());
        reveal(int_range::hi_int16());
        rewrite(int_range::lo_int16(), (-32768 : Integer));
        rewrite(int_range::hi_int16(), (32767 : Integer));
        apply(int_range::clip_range(n, -32768, 32767));
        have to_integer(to_int16(int_range::clip(n, -32768, 32767))) == int_range::clip(n, -32768, 32767);
        reveal(int_range::clamp_int16(n));
        close();
    }
}

theorem rebuild_int16(x: int16) {
    ensures int_range::clamp_int16(to_integer(x)) == x by {
        reveal(int_range::lo_int16());
        reveal(int_range::hi_int16());
        have int_range::lo_int16() <= to_integer(x);
        have to_integer(x) <= int_range::hi_int16();
        apply(int_range::clip_inside(to_integer(x), int_range::lo_int16(), int_range::hi_int16()));
        apply(int_range::read_int16(to_integer(x)));
        have to_integer(int_range::clamp_int16(to_integer(x))) == to_integer(x);
        close();
    }
}

instance IntRange<int16> {
    function lo = int_range::lo_int16;
    function hi = int_range::hi_int16;
    function value = to_integer;
    function clamp = int_range::clamp_int16;
    law limits = int_range::limits_int16;
    law read = int_range::read_int16;
    law rebuild = int_range::rebuild_int16;
}

function lo_int32() -> Integer { -2147483648 }
function hi_int32() -> Integer { 2147483647 }
function clamp_int32(n: Integer) -> int32 {
    to_int32(int_range::clip(n, -2147483648, 2147483647))
}

theorem limits_int32() {
    ensures int_range::lo_int32() <= int_range::hi_int32() by {
        reveal(int_range::lo_int32());
        reveal(int_range::hi_int32());
        close();
    }
}

theorem read_int32(n: Integer) {
    ensures to_integer(int_range::clamp_int32(n)) == int_range::clip(n, int_range::lo_int32(), int_range::hi_int32()) by {
        reveal(int_range::lo_int32());
        reveal(int_range::hi_int32());
        rewrite(int_range::lo_int32(), (-2147483648 : Integer));
        rewrite(int_range::hi_int32(), (2147483647 : Integer));
        apply(int_range::clip_range(n, -2147483648, 2147483647));
        have to_integer(to_int32(int_range::clip(n, -2147483648, 2147483647))) == int_range::clip(n, -2147483648, 2147483647);
        reveal(int_range::clamp_int32(n));
        close();
    }
}

theorem rebuild_int32(x: int32) {
    ensures int_range::clamp_int32(to_integer(x)) == x by {
        reveal(int_range::lo_int32());
        reveal(int_range::hi_int32());
        have int_range::lo_int32() <= to_integer(x);
        have to_integer(x) <= int_range::hi_int32();
        apply(int_range::clip_inside(to_integer(x), int_range::lo_int32(), int_range::hi_int32()));
        apply(int_range::read_int32(to_integer(x)));
        have to_integer(int_range::clamp_int32(to_integer(x))) == to_integer(x);
        close();
    }
}

instance IntRange<int32> {
    function lo = int_range::lo_int32;
    function hi = int_range::hi_int32;
    function value = to_integer;
    function clamp = int_range::clamp_int32;
    law limits = int_range::limits_int32;
    law read = int_range::read_int32;
    law rebuild = int_range::rebuild_int32;
}

function lo_int64() -> Integer { -9223372036854775808 }
function hi_int64() -> Integer { 9223372036854775807 }
function clamp_int64(n: Integer) -> int64 {
    to_int64(int_range::clip(n, -9223372036854775808, 9223372036854775807))
}

theorem limits_int64() {
    ensures int_range::lo_int64() <= int_range::hi_int64() by {
        reveal(int_range::lo_int64());
        reveal(int_range::hi_int64());
        close();
    }
}

theorem read_int64(n: Integer) {
    ensures to_integer(int_range::clamp_int64(n)) == int_range::clip(n, int_range::lo_int64(), int_range::hi_int64()) by {
        reveal(int_range::lo_int64());
        reveal(int_range::hi_int64());
        rewrite(int_range::lo_int64(), (-9223372036854775808 : Integer));
        rewrite(int_range::hi_int64(), (9223372036854775807 : Integer));
        apply(int_range::clip_range(n, -9223372036854775808, 9223372036854775807));
        have to_integer(to_int64(int_range::clip(n, -9223372036854775808, 9223372036854775807))) == int_range::clip(n, -9223372036854775808, 9223372036854775807);
        reveal(int_range::clamp_int64(n));
        close();
    }
}

theorem rebuild_int64(x: int64) {
    ensures int_range::clamp_int64(to_integer(x)) == x by {
        reveal(int_range::lo_int64());
        reveal(int_range::hi_int64());
        have int_range::lo_int64() <= to_integer(x);
        have to_integer(x) <= int_range::hi_int64();
        apply(int_range::clip_inside(to_integer(x), int_range::lo_int64(), int_range::hi_int64()));
        apply(int_range::read_int64(to_integer(x)));
        have to_integer(int_range::clamp_int64(to_integer(x))) == to_integer(x);
        close();
    }
}

instance IntRange<int64> {
    function lo = int_range::lo_int64;
    function hi = int_range::hi_int64;
    function value = to_integer;
    function clamp = int_range::clamp_int64;
    law limits = int_range::limits_int64;
    law read = int_range::read_int64;
    law rebuild = int_range::rebuild_int64;
}

function lo_int128() -> Integer { -170141183460469231731687303715884105728 }
function hi_int128() -> Integer { 170141183460469231731687303715884105727 }
function clamp_int128(n: Integer) -> int128 {
    to_int128(int_range::clip(n, -170141183460469231731687303715884105728, 170141183460469231731687303715884105727))
}

theorem limits_int128() {
    ensures int_range::lo_int128() <= int_range::hi_int128() by {
        reveal(int_range::lo_int128());
        reveal(int_range::hi_int128());
        close();
    }
}

theorem read_int128(n: Integer) {
    ensures to_integer(int_range::clamp_int128(n)) == int_range::clip(n, int_range::lo_int128(), int_range::hi_int128()) by {
        reveal(int_range::lo_int128());
        reveal(int_range::hi_int128());
        rewrite(int_range::lo_int128(), (-170141183460469231731687303715884105728 : Integer));
        rewrite(int_range::hi_int128(), (170141183460469231731687303715884105727 : Integer));
        apply(int_range::clip_range(n, -170141183460469231731687303715884105728, 170141183460469231731687303715884105727));
        have to_integer(to_int128(int_range::clip(n, -170141183460469231731687303715884105728, 170141183460469231731687303715884105727))) == int_range::clip(n, -170141183460469231731687303715884105728, 170141183460469231731687303715884105727);
        reveal(int_range::clamp_int128(n));
        close();
    }
}

theorem rebuild_int128(x: int128) {
    ensures int_range::clamp_int128(to_integer(x)) == x by {
        reveal(int_range::lo_int128());
        reveal(int_range::hi_int128());
        have int_range::lo_int128() <= to_integer(x);
        have to_integer(x) <= int_range::hi_int128();
        apply(int_range::clip_inside(to_integer(x), int_range::lo_int128(), int_range::hi_int128()));
        apply(int_range::read_int128(to_integer(x)));
        have to_integer(int_range::clamp_int128(to_integer(x))) == to_integer(x);
        close();
    }
}

instance IntRange<int128> {
    function lo = int_range::lo_int128;
    function hi = int_range::hi_int128;
    function value = to_integer;
    function clamp = int_range::clamp_int128;
    law limits = int_range::limits_int128;
    law read = int_range::read_int128;
    law rebuild = int_range::rebuild_int128;
}

function lo_uint8() -> Integer { 0 }
function hi_uint8() -> Integer { 255 }
function clamp_uint8(n: Integer) -> uint8 {
    to_uint8(int_range::clip(n, 0, 255))
}

theorem limits_uint8() {
    ensures int_range::lo_uint8() <= int_range::hi_uint8() by {
        reveal(int_range::lo_uint8());
        reveal(int_range::hi_uint8());
        close();
    }
}

theorem read_uint8(n: Integer) {
    ensures to_integer(int_range::clamp_uint8(n)) == int_range::clip(n, int_range::lo_uint8(), int_range::hi_uint8()) by {
        reveal(int_range::lo_uint8());
        reveal(int_range::hi_uint8());
        rewrite(int_range::lo_uint8(), (0 : Integer));
        rewrite(int_range::hi_uint8(), (255 : Integer));
        apply(int_range::clip_range(n, 0, 255));
        have to_integer(to_uint8(int_range::clip(n, 0, 255))) == int_range::clip(n, 0, 255);
        reveal(int_range::clamp_uint8(n));
        close();
    }
}

theorem rebuild_uint8(x: uint8) {
    ensures int_range::clamp_uint8(to_integer(x)) == x by {
        reveal(int_range::lo_uint8());
        reveal(int_range::hi_uint8());
        have int_range::lo_uint8() <= to_integer(x);
        have to_integer(x) <= int_range::hi_uint8();
        apply(int_range::clip_inside(to_integer(x), int_range::lo_uint8(), int_range::hi_uint8()));
        apply(int_range::read_uint8(to_integer(x)));
        have to_integer(int_range::clamp_uint8(to_integer(x))) == to_integer(x);
        close();
    }
}

instance IntRange<uint8> {
    function lo = int_range::lo_uint8;
    function hi = int_range::hi_uint8;
    function value = to_integer;
    function clamp = int_range::clamp_uint8;
    law limits = int_range::limits_uint8;
    law read = int_range::read_uint8;
    law rebuild = int_range::rebuild_uint8;
}

function lo_uint16() -> Integer { 0 }
function hi_uint16() -> Integer { 65535 }
function clamp_uint16(n: Integer) -> uint16 {
    to_uint16(int_range::clip(n, 0, 65535))
}

theorem limits_uint16() {
    ensures int_range::lo_uint16() <= int_range::hi_uint16() by {
        reveal(int_range::lo_uint16());
        reveal(int_range::hi_uint16());
        close();
    }
}

theorem read_uint16(n: Integer) {
    ensures to_integer(int_range::clamp_uint16(n)) == int_range::clip(n, int_range::lo_uint16(), int_range::hi_uint16()) by {
        reveal(int_range::lo_uint16());
        reveal(int_range::hi_uint16());
        rewrite(int_range::lo_uint16(), (0 : Integer));
        rewrite(int_range::hi_uint16(), (65535 : Integer));
        apply(int_range::clip_range(n, 0, 65535));
        have to_integer(to_uint16(int_range::clip(n, 0, 65535))) == int_range::clip(n, 0, 65535);
        reveal(int_range::clamp_uint16(n));
        close();
    }
}

theorem rebuild_uint16(x: uint16) {
    ensures int_range::clamp_uint16(to_integer(x)) == x by {
        reveal(int_range::lo_uint16());
        reveal(int_range::hi_uint16());
        have int_range::lo_uint16() <= to_integer(x);
        have to_integer(x) <= int_range::hi_uint16();
        apply(int_range::clip_inside(to_integer(x), int_range::lo_uint16(), int_range::hi_uint16()));
        apply(int_range::read_uint16(to_integer(x)));
        have to_integer(int_range::clamp_uint16(to_integer(x))) == to_integer(x);
        close();
    }
}

instance IntRange<uint16> {
    function lo = int_range::lo_uint16;
    function hi = int_range::hi_uint16;
    function value = to_integer;
    function clamp = int_range::clamp_uint16;
    law limits = int_range::limits_uint16;
    law read = int_range::read_uint16;
    law rebuild = int_range::rebuild_uint16;
}

function lo_uint32() -> Integer { 0 }
function hi_uint32() -> Integer { 4294967295 }
function clamp_uint32(n: Integer) -> uint32 {
    to_uint32(int_range::clip(n, 0, 4294967295))
}

theorem limits_uint32() {
    ensures int_range::lo_uint32() <= int_range::hi_uint32() by {
        reveal(int_range::lo_uint32());
        reveal(int_range::hi_uint32());
        close();
    }
}

theorem read_uint32(n: Integer) {
    ensures to_integer(int_range::clamp_uint32(n)) == int_range::clip(n, int_range::lo_uint32(), int_range::hi_uint32()) by {
        reveal(int_range::lo_uint32());
        reveal(int_range::hi_uint32());
        rewrite(int_range::lo_uint32(), (0 : Integer));
        rewrite(int_range::hi_uint32(), (4294967295 : Integer));
        apply(int_range::clip_range(n, 0, 4294967295));
        have to_integer(to_uint32(int_range::clip(n, 0, 4294967295))) == int_range::clip(n, 0, 4294967295);
        reveal(int_range::clamp_uint32(n));
        close();
    }
}

theorem rebuild_uint32(x: uint32) {
    ensures int_range::clamp_uint32(to_integer(x)) == x by {
        reveal(int_range::lo_uint32());
        reveal(int_range::hi_uint32());
        have int_range::lo_uint32() <= to_integer(x);
        have to_integer(x) <= int_range::hi_uint32();
        apply(int_range::clip_inside(to_integer(x), int_range::lo_uint32(), int_range::hi_uint32()));
        apply(int_range::read_uint32(to_integer(x)));
        have to_integer(int_range::clamp_uint32(to_integer(x))) == to_integer(x);
        close();
    }
}

instance IntRange<uint32> {
    function lo = int_range::lo_uint32;
    function hi = int_range::hi_uint32;
    function value = to_integer;
    function clamp = int_range::clamp_uint32;
    law limits = int_range::limits_uint32;
    law read = int_range::read_uint32;
    law rebuild = int_range::rebuild_uint32;
}

function lo_uint64() -> Integer { 0 }
function hi_uint64() -> Integer { 18446744073709551615 }
function clamp_uint64(n: Integer) -> uint64 {
    to_uint64(int_range::clip(n, 0, 18446744073709551615))
}

theorem limits_uint64() {
    ensures int_range::lo_uint64() <= int_range::hi_uint64() by {
        reveal(int_range::lo_uint64());
        reveal(int_range::hi_uint64());
        close();
    }
}

theorem read_uint64(n: Integer) {
    ensures to_integer(int_range::clamp_uint64(n)) == int_range::clip(n, int_range::lo_uint64(), int_range::hi_uint64()) by {
        reveal(int_range::lo_uint64());
        reveal(int_range::hi_uint64());
        rewrite(int_range::lo_uint64(), (0 : Integer));
        rewrite(int_range::hi_uint64(), (18446744073709551615 : Integer));
        apply(int_range::clip_range(n, 0, 18446744073709551615));
        have to_integer(to_uint64(int_range::clip(n, 0, 18446744073709551615))) == int_range::clip(n, 0, 18446744073709551615);
        reveal(int_range::clamp_uint64(n));
        close();
    }
}

theorem rebuild_uint64(x: uint64) {
    ensures int_range::clamp_uint64(to_integer(x)) == x by {
        reveal(int_range::lo_uint64());
        reveal(int_range::hi_uint64());
        have int_range::lo_uint64() <= to_integer(x);
        have to_integer(x) <= int_range::hi_uint64();
        apply(int_range::clip_inside(to_integer(x), int_range::lo_uint64(), int_range::hi_uint64()));
        apply(int_range::read_uint64(to_integer(x)));
        have to_integer(int_range::clamp_uint64(to_integer(x))) == to_integer(x);
        close();
    }
}

instance IntRange<uint64> {
    function lo = int_range::lo_uint64;
    function hi = int_range::hi_uint64;
    function value = to_integer;
    function clamp = int_range::clamp_uint64;
    law limits = int_range::limits_uint64;
    law read = int_range::read_uint64;
    law rebuild = int_range::rebuild_uint64;
}

function lo_uint128() -> Integer { 0 }
function hi_uint128() -> Integer { 340282366920938463463374607431768211455 }
function clamp_uint128(n: Integer) -> uint128 {
    to_uint128(int_range::clip(n, 0, 340282366920938463463374607431768211455))
}

theorem limits_uint128() {
    ensures int_range::lo_uint128() <= int_range::hi_uint128() by {
        reveal(int_range::lo_uint128());
        reveal(int_range::hi_uint128());
        close();
    }
}

theorem read_uint128(n: Integer) {
    ensures to_integer(int_range::clamp_uint128(n)) == int_range::clip(n, int_range::lo_uint128(), int_range::hi_uint128()) by {
        reveal(int_range::lo_uint128());
        reveal(int_range::hi_uint128());
        rewrite(int_range::lo_uint128(), (0 : Integer));
        rewrite(int_range::hi_uint128(), (340282366920938463463374607431768211455 : Integer));
        apply(int_range::clip_range(n, 0, 340282366920938463463374607431768211455));
        have to_integer(to_uint128(int_range::clip(n, 0, 340282366920938463463374607431768211455))) == int_range::clip(n, 0, 340282366920938463463374607431768211455);
        reveal(int_range::clamp_uint128(n));
        close();
    }
}

theorem rebuild_uint128(x: uint128) {
    ensures int_range::clamp_uint128(to_integer(x)) == x by {
        reveal(int_range::lo_uint128());
        reveal(int_range::hi_uint128());
        have int_range::lo_uint128() <= to_integer(x);
        have to_integer(x) <= int_range::hi_uint128();
        apply(int_range::clip_inside(to_integer(x), int_range::lo_uint128(), int_range::hi_uint128()));
        apply(int_range::read_uint128(to_integer(x)));
        have to_integer(int_range::clamp_uint128(to_integer(x))) == to_integer(x);
        close();
    }
}

instance IntRange<uint128> {
    function lo = int_range::lo_uint128;
    function hi = int_range::hi_uint128;
    function value = to_integer;
    function clamp = int_range::clamp_uint128;
    law limits = int_range::limits_uint128;
    law read = int_range::read_uint128;
    law rebuild = int_range::rebuild_uint128;
}
```

### Native families

Click supplies the two sealed children of `IntRange` and their widths.
At width `w`, `int_range::half_range(w)` is 2 to the power `w - 1`.
Each native instance establishes the width and endpoint laws with ordinary
theorems. On unsigned parameters `uintn::bits<T>()` is the existing
`integer::bits<T>()` operation.

```click
// Half the number of values at a native width. Other arguments return zero.
function half_range(w: Integer) -> Integer {
    if w == 8 { 128 } else {
        if w == 16 { 32768 } else {
            if w == 32 { 2147483648 } else {
                if w == 64 { 9223372036854775808 } else {
                    if w == 128 { 170141183460469231731687303715884105728 } else {
                        0
                    }
                }
            }
        }
    }
}

bound intn<T> extends IntRange<T>, Packable<T> {
    function bits() -> Integer;
    law width() {
        ensures bits() == 8 or bits() == 16 or bits() == 32 or bits() == 64 or bits() == 128;
    }
    law endpoints() {
        ensures IntRange::lo<T>() == -int_range::half_range(bits());
        ensures IntRange::hi<T>() + 1 == int_range::half_range(bits());
    }
}

theorem width_int8() {
    ensures intn::bits<int8>() == 8 or
            intn::bits<int8>() == 16 or
            intn::bits<int8>() == 32 or
            intn::bits<int8>() == 64 or
            intn::bits<int8>() == 128 by {
        have intn::bits<int8>() == 8;
        close();
    }
}

theorem endpoints_int8() {
    ensures int_range::lo_int8() == -int_range::half_range(intn::bits<int8>()) by {
        reveal(int_range::lo_int8());
        have intn::bits<int8>() == 8;
        rewrite(intn::bits<int8>(), (8 : Integer));
        reveal(int_range::half_range(8));
        close();
    }
    ensures int_range::hi_int8() + 1 == int_range::half_range(intn::bits<int8>()) by {
        reveal(int_range::hi_int8());
        have intn::bits<int8>() == 8;
        rewrite(intn::bits<int8>(), (8 : Integer));
        reveal(int_range::half_range(8));
        close();
    }
}

instance intn<int8> {
    law width = int_range::width_int8;
    law endpoints = int_range::endpoints_int8;
}

theorem width_int16() {
    ensures intn::bits<int16>() == 8 or
            intn::bits<int16>() == 16 or
            intn::bits<int16>() == 32 or
            intn::bits<int16>() == 64 or
            intn::bits<int16>() == 128 by {
        have intn::bits<int16>() == 16;
        close();
    }
}

theorem endpoints_int16() {
    ensures int_range::lo_int16() == -int_range::half_range(intn::bits<int16>()) by {
        reveal(int_range::lo_int16());
        have intn::bits<int16>() == 16;
        rewrite(intn::bits<int16>(), (16 : Integer));
        reveal(int_range::half_range(16));
        close();
    }
    ensures int_range::hi_int16() + 1 == int_range::half_range(intn::bits<int16>()) by {
        reveal(int_range::hi_int16());
        have intn::bits<int16>() == 16;
        rewrite(intn::bits<int16>(), (16 : Integer));
        reveal(int_range::half_range(16));
        close();
    }
}

instance intn<int16> {
    law width = int_range::width_int16;
    law endpoints = int_range::endpoints_int16;
}

theorem width_int32() {
    ensures intn::bits<int32>() == 8 or
            intn::bits<int32>() == 16 or
            intn::bits<int32>() == 32 or
            intn::bits<int32>() == 64 or
            intn::bits<int32>() == 128 by {
        have intn::bits<int32>() == 32;
        close();
    }
}

theorem endpoints_int32() {
    ensures int_range::lo_int32() == -int_range::half_range(intn::bits<int32>()) by {
        reveal(int_range::lo_int32());
        have intn::bits<int32>() == 32;
        rewrite(intn::bits<int32>(), (32 : Integer));
        reveal(int_range::half_range(32));
        close();
    }
    ensures int_range::hi_int32() + 1 == int_range::half_range(intn::bits<int32>()) by {
        reveal(int_range::hi_int32());
        have intn::bits<int32>() == 32;
        rewrite(intn::bits<int32>(), (32 : Integer));
        reveal(int_range::half_range(32));
        close();
    }
}

instance intn<int32> {
    law width = int_range::width_int32;
    law endpoints = int_range::endpoints_int32;
}

theorem width_int64() {
    ensures intn::bits<int64>() == 8 or
            intn::bits<int64>() == 16 or
            intn::bits<int64>() == 32 or
            intn::bits<int64>() == 64 or
            intn::bits<int64>() == 128 by {
        have intn::bits<int64>() == 64;
        close();
    }
}

theorem endpoints_int64() {
    ensures int_range::lo_int64() == -int_range::half_range(intn::bits<int64>()) by {
        reveal(int_range::lo_int64());
        have intn::bits<int64>() == 64;
        rewrite(intn::bits<int64>(), (64 : Integer));
        reveal(int_range::half_range(64));
        close();
    }
    ensures int_range::hi_int64() + 1 == int_range::half_range(intn::bits<int64>()) by {
        reveal(int_range::hi_int64());
        have intn::bits<int64>() == 64;
        rewrite(intn::bits<int64>(), (64 : Integer));
        reveal(int_range::half_range(64));
        close();
    }
}

instance intn<int64> {
    law width = int_range::width_int64;
    law endpoints = int_range::endpoints_int64;
}

theorem width_int128() {
    ensures intn::bits<int128>() == 8 or
            intn::bits<int128>() == 16 or
            intn::bits<int128>() == 32 or
            intn::bits<int128>() == 64 or
            intn::bits<int128>() == 128 by {
        have intn::bits<int128>() == 128;
        close();
    }
}

theorem endpoints_int128() {
    ensures int_range::lo_int128() == -int_range::half_range(intn::bits<int128>()) by {
        reveal(int_range::lo_int128());
        have intn::bits<int128>() == 128;
        rewrite(intn::bits<int128>(), (128 : Integer));
        reveal(int_range::half_range(128));
        close();
    }
    ensures int_range::hi_int128() + 1 == int_range::half_range(intn::bits<int128>()) by {
        reveal(int_range::hi_int128());
        have intn::bits<int128>() == 128;
        rewrite(intn::bits<int128>(), (128 : Integer));
        reveal(int_range::half_range(128));
        close();
    }
}

instance intn<int128> {
    law width = int_range::width_int128;
    law endpoints = int_range::endpoints_int128;
}

bound uintn<T> extends IntRange<T>, Packable<T> {
    function bits() -> Integer;
    law width() {
        ensures bits() == 8 or bits() == 16 or bits() == 32 or bits() == 64 or bits() == 128;
    }
    law endpoints() {
        ensures IntRange::lo<T>() == 0;
        ensures IntRange::hi<T>() + 1 == 2 * int_range::half_range(bits());
    }
}

theorem width_uint8() {
    ensures uintn::bits<uint8>() == 8 or
            uintn::bits<uint8>() == 16 or
            uintn::bits<uint8>() == 32 or
            uintn::bits<uint8>() == 64 or
            uintn::bits<uint8>() == 128 by {
        have uintn::bits<uint8>() == 8;
        close();
    }
}

theorem endpoints_uint8() {
    ensures int_range::lo_uint8() == 0 by {
        reveal(int_range::lo_uint8());
        close();
    }
    ensures int_range::hi_uint8() + 1 == 2 * int_range::half_range(uintn::bits<uint8>()) by {
        reveal(int_range::hi_uint8());
        have uintn::bits<uint8>() == 8;
        rewrite(uintn::bits<uint8>(), (8 : Integer));
        reveal(int_range::half_range(8));
        close();
    }
}

instance uintn<uint8> {
    law width = int_range::width_uint8;
    law endpoints = int_range::endpoints_uint8;
}

theorem width_uint16() {
    ensures uintn::bits<uint16>() == 8 or
            uintn::bits<uint16>() == 16 or
            uintn::bits<uint16>() == 32 or
            uintn::bits<uint16>() == 64 or
            uintn::bits<uint16>() == 128 by {
        have uintn::bits<uint16>() == 16;
        close();
    }
}

theorem endpoints_uint16() {
    ensures int_range::lo_uint16() == 0 by {
        reveal(int_range::lo_uint16());
        close();
    }
    ensures int_range::hi_uint16() + 1 == 2 * int_range::half_range(uintn::bits<uint16>()) by {
        reveal(int_range::hi_uint16());
        have uintn::bits<uint16>() == 16;
        rewrite(uintn::bits<uint16>(), (16 : Integer));
        reveal(int_range::half_range(16));
        close();
    }
}

instance uintn<uint16> {
    law width = int_range::width_uint16;
    law endpoints = int_range::endpoints_uint16;
}

theorem width_uint32() {
    ensures uintn::bits<uint32>() == 8 or
            uintn::bits<uint32>() == 16 or
            uintn::bits<uint32>() == 32 or
            uintn::bits<uint32>() == 64 or
            uintn::bits<uint32>() == 128 by {
        have uintn::bits<uint32>() == 32;
        close();
    }
}

theorem endpoints_uint32() {
    ensures int_range::lo_uint32() == 0 by {
        reveal(int_range::lo_uint32());
        close();
    }
    ensures int_range::hi_uint32() + 1 == 2 * int_range::half_range(uintn::bits<uint32>()) by {
        reveal(int_range::hi_uint32());
        have uintn::bits<uint32>() == 32;
        rewrite(uintn::bits<uint32>(), (32 : Integer));
        reveal(int_range::half_range(32));
        close();
    }
}

instance uintn<uint32> {
    law width = int_range::width_uint32;
    law endpoints = int_range::endpoints_uint32;
}

theorem width_uint64() {
    ensures uintn::bits<uint64>() == 8 or
            uintn::bits<uint64>() == 16 or
            uintn::bits<uint64>() == 32 or
            uintn::bits<uint64>() == 64 or
            uintn::bits<uint64>() == 128 by {
        have uintn::bits<uint64>() == 64;
        close();
    }
}

theorem endpoints_uint64() {
    ensures int_range::lo_uint64() == 0 by {
        reveal(int_range::lo_uint64());
        close();
    }
    ensures int_range::hi_uint64() + 1 == 2 * int_range::half_range(uintn::bits<uint64>()) by {
        reveal(int_range::hi_uint64());
        have uintn::bits<uint64>() == 64;
        rewrite(uintn::bits<uint64>(), (64 : Integer));
        reveal(int_range::half_range(64));
        close();
    }
}

instance uintn<uint64> {
    law width = int_range::width_uint64;
    law endpoints = int_range::endpoints_uint64;
}

theorem width_uint128() {
    ensures uintn::bits<uint128>() == 8 or
            uintn::bits<uint128>() == 16 or
            uintn::bits<uint128>() == 32 or
            uintn::bits<uint128>() == 64 or
            uintn::bits<uint128>() == 128 by {
        have uintn::bits<uint128>() == 128;
        close();
    }
}

theorem endpoints_uint128() {
    ensures int_range::lo_uint128() == 0 by {
        reveal(int_range::lo_uint128());
        close();
    }
    ensures int_range::hi_uint128() + 1 == 2 * int_range::half_range(uintn::bits<uint128>()) by {
        reveal(int_range::hi_uint128());
        have uintn::bits<uint128>() == 128;
        rewrite(uintn::bits<uint128>(), (128 : Integer));
        reveal(int_range::half_range(128));
        close();
    }
}

instance uintn<uint128> {
    law width = int_range::width_uint128;
    law endpoints = int_range::endpoints_uint128;
}
```

The native width minimum used by derived signed range proofs is checked here.

```click
// Every native signed format includes all the signed bytes.
theorem half_range_minimum(w: Integer) {
    requires w == 8 or w == 16 or w == 32 or w == 64 or w == 128;
    ensures 128 <= int_range::half_range(w) by {
        reveal(int_range::half_range(w));
        if w == 8 { close(); } else {
            if w == 16 { close(); } else {
                if w == 32 { close(); } else {
                    if w == 64 { close(); } else {
                        have w == 128;
                        close();
                    }
                }
            }
        }
    }
}
```

## `click::range`

Source: `library/range.click`, `import click::range;`. It derives results from
the native interval laws and the ordinary Integer order theorems.

To prove `to_integer((-1 : T)) == -1` for `T: intn`, write
`apply(range::signed_byte<T>(-1))`.

```click
import click::int_range;
import click::integer;

// A signed literal in every native format has its mathematical reading.
theorem signed_byte<T: intn>(n: Integer) {
    requires -128 <= n;
    requires n <= 127;
    ensures IntRange::value(IntRange::clamp<T>(n)) == n by {
        apply(intn::width<T>());
        apply(int_range::half_range_minimum(intn::bits<T>()));
        apply(intn::endpoints<T>());
        apply(integer::negate_order(128, int_range::half_range(intn::bits<T>())));
        have -int_range::half_range(intn::bits<T>()) <= -128;
        have IntRange::lo<T>() <= n;
        have 127 <= IntRange::hi<T>();
        have n <= IntRange::hi<T>();
        apply(IntRange::read<T>(n));
        apply(int_range::clip_inside(n, IntRange::lo<T>(), IntRange::hi<T>()));
        close();
    }
}
```

Import `click::range` to calculate on any `T: IntRange`, including signed
and unsigned words. Let `s` be the sum of the two observations and let
`l` and `h` be the inclusive limits.

| Call | Result |
| --- | --- |
| `range::checked_add(x, y)` | `Some` of the exact value inside the interval and `None` outside it |
| `range::saturating_add(x, y)` | Clamp `s` to the interval |
| `range::wrapping_add(x, y)` | Read back `l + mod_euclid(s - l, h - l + 1)` |
| `range::wrapping_sub(x, y)` | Use the same rule for the difference |

For an exact result use `apply(range::exact_add(x, y))`. Both endpoint
requirements must hold. It proves the checked result is `Some` of the
saturating result and that the latter reads back as `s`. To handle overflow
use `range::outside` or the total `range::saturating_read` equation.
`range::add_sub_cancel` proves wrapping cancellation for every instance,
including intervals whose low endpoint is negative.

See the [endpoint cases](https://github.com/clicklang/click/blob/master/mdtests/range_add.md)
and the [generic cancellation clients](https://github.com/clicklang/click/blob/master/mdtests/range_wrap.md).

```click
// Shared arithmetic on a nonempty inclusive integer interval.
theorem observed<T: IntRange>(x: T) {
    ensures IntRange::lo<T>() <= IntRange::value(x) by {
        apply(IntRange::limits<T>());
        apply(IntRange::rebuild(x));
        apply(IntRange::read<T>(IntRange::value(x)));
        apply(int_range::clip_range(IntRange::value(x), IntRange::lo<T>(), IntRange::hi<T>()));
        close();
    }
    ensures IntRange::value(x) <= IntRange::hi<T>() by {
        apply(IntRange::limits<T>());
        apply(IntRange::rebuild<T>(x));
        apply(IntRange::read<T>(IntRange::value(x)));
        apply(int_range::clip_range(IntRange::value(x), IntRange::lo<T>(), IntRange::hi<T>()));
        close();
    }
}

// Use the least nonnegative remainder even for a negative dividend.
// Both total functions return zero at a nonpositive divisor. Every
// reconstruction or cancellation theorem requires a positive divisor.
function mod_euclid(n: Integer, d: Integer) -> Integer {
    if d <= 0 { 0 } else {
        let r: Integer = truncating_remainder(n, d);
        if r < 0 { r + d } else { r }
    }
}

function div_euclid(n: Integer, d: Integer) -> Integer {
    if d <= 0 { 0 } else {
        let r: Integer = truncating_remainder(n, d);
        let q: Integer = truncating_quotient(n, d);
        if r < 0 { q - 1 } else { q }
    }
}

theorem mod_range(n: Integer, d: Integer) {
    requires d > 0;
    ensures 0 <= range::mod_euclid(n, d) and range::mod_euclid(n, d) < d by {
        have d != 0;
        have not (d <= 0);
        apply(integer::positive_divisor_remainder_lower(n, d));
        apply(integer::positive_divisor_remainder_upper(n, d));
        reveal(range::mod_euclid(n, d));
        if truncating_remainder(n, d) < 0 {
            have range::mod_euclid(n, d) == truncating_remainder(n, d) + d;
            have 0 <= truncating_remainder(n, d) + d;
            have truncating_remainder(n, d) + d < d;
            rewrite(range::mod_euclid(n, d), truncating_remainder(n, d) + d);
            close();
        } else {
            have range::mod_euclid(n, d) == truncating_remainder(n, d);
            have 0 <= truncating_remainder(n, d);
            have truncating_remainder(n, d) < d;
            rewrite(range::mod_euclid(n, d), truncating_remainder(n, d));
            close();
        }
    }
}

theorem div_reconstruct(n: Integer, d: Integer) {
    requires d > 0;
    ensures n == range::div_euclid(n, d) * d + range::mod_euclid(n, d) by {
        have d != 0;
        have not (d <= 0);
        apply(integer::truncation_identity(n, d));
        reveal(range::div_euclid(n, d));
        reveal(range::mod_euclid(n, d));
        if truncating_remainder(n, d) < 0 {
            have range::div_euclid(n, d) == truncating_quotient(n, d) - 1;
            have range::mod_euclid(n, d) == truncating_remainder(n, d) + d;
            have range::div_euclid(n, d) + 1 == truncating_quotient(n, d);
            apply(integer::multiply_add(range::div_euclid(n, d), 1, d));
            have 1 * d == d;
            have truncating_quotient(n, d) * d == range::div_euclid(n, d) * d + d;
            close();
        } else {
            have range::div_euclid(n, d) == truncating_quotient(n, d);
            have range::mod_euclid(n, d) == truncating_remainder(n, d);
            close();
        }
    }
}

// The first reduction may cross either endpoint many times. Its quotient
// cancels the second quotient because the original x already lies in [0,d).
theorem residue_cancel(x: Integer, y: Integer, d: Integer) {
    let a: Integer = x + y;
    let b: Integer = range::mod_euclid(a, d) - y;
    let q: Integer = range::div_euclid(a, d);
    let t: Integer = range::div_euclid(b, d);
    let r: Integer = range::mod_euclid(b, d);
    requires 0 <= x;
    requires x < d;
    ensures r == x by {
        have 0 < d;
        have 1 <= d;
        have d != 0;
        apply(range::mod_range(b, d));
        have 0 <= r;
        have r <= d - 1;
        apply(range::div_reconstruct(a, d));
        apply(range::div_reconstruct(b, d));
        have a == q * d + range::mod_euclid(a, d);
        have b == t * d + r;
        have x == q * d + b;
        have x == q * d + (t * d + r);
        apply(integer::multiply_add(q, t, d));
        have x == (q + t) * d + r;
        apply(integer::nonnegative_remainder_from_reconstruction(x, d, q + t, r));
        have x <= d - 1;
        have 0 * d == 0;
        have x == 0 * d + x;
        apply(integer::nonnegative_remainder_from_reconstruction(x, d, 0, x));
        close();
    }
}

theorem shift_range(l: Integer, h: Integer, n: Integer) {
    let d: Integer = h - l + 1;
    requires l <= h;
    ensures l <= l + range::mod_euclid(n, d) and l + range::mod_euclid(n, d) <= h by {
        have 0 < d;
        apply(range::mod_range(n, d));
        have 0 <= range::mod_euclid(n, d);
        have range::mod_euclid(n, d) < d;
        have l <= l + range::mod_euclid(n, d);
        have l + range::mod_euclid(n, d) <= h;
        close();
    }
}

theorem shift_cancel(x: Integer, y: Integer, l: Integer, h: Integer) {
    let d: Integer = h - l + 1;
    let a: Integer = x - l + y;
    let v: Integer = l + range::mod_euclid(a, d);
    requires l <= x;
    requires x <= h;
    ensures l + range::mod_euclid(v - l + (-y), d) == x by {
        have 0 <= x - l;
        have x - l < d;
        apply(range::residue_cancel(x - l, y, d));
        have v - l + (-y) == range::mod_euclid(a, d) - y;
        rewrite(v - l + (-y), range::mod_euclid(a, d) - y);
        have range::mod_euclid(range::mod_euclid(a, d) - y, d) == x - l;
        close();
    }
}

theorem exact_clamp<T: IntRange>(n: Integer) {
    let l: Integer = IntRange::lo<T>();
    let h: Integer = IntRange::hi<T>();
    requires l <= n;
    requires n <= h;
    ensures IntRange::value(IntRange::clamp<T>(n)) == n by {
        apply(IntRange::read<T>(n));
        apply(int_range::clip_inside(n, l, h));
        close();
    }
}

theorem injective<T: IntRange>(x: T, y: T) {
    requires IntRange::value(x) == IntRange::value(y);
    ensures x == y by {
        apply(IntRange::rebuild(x));
        apply(IntRange::rebuild(y));
        close();
    }
}

function checked_add<T: IntRange>(x: T, y: T) -> Option<T> {
    let s: Integer = IntRange::value(x) + IntRange::value(y);
    if s < IntRange::lo<T>() { Option<T>::None } else {
        if s > IntRange::hi<T>() { Option<T>::None } else {
            Option<T>::Some(IntRange::clamp<T>(s))
        }
    }
}

function saturating_add<T: IntRange>(x: T, y: T) -> T {
    IntRange::clamp<T>(IntRange::value(x) + IntRange::value(y))
}

theorem exact_add<T: IntRange>(x: T, y: T) {
    let s: Integer = IntRange::value(x) + IntRange::value(y);
    requires IntRange::lo<T>() <= s;
    requires s <= IntRange::hi<T>();
    ensures range::checked_add(x, y) == Option<T>::Some(range::saturating_add(x, y)) by {
        reveal(range::checked_add(x, y));
        reveal(range::saturating_add(x, y));
        have not (s < IntRange::lo<T>());
        have not (s > IntRange::hi<T>());
        have (if s > IntRange::hi<T>() { Option<T>::None } else {
            Option<T>::Some(IntRange::clamp<T>(s))
        }) == Option<T>::Some(IntRange::clamp<T>(s));
        have range::checked_add(x, y) == Option<T>::Some(IntRange::clamp<T>(s));
        have range::saturating_add(x, y) == IntRange::clamp<T>(s);
        close();
    }
    ensures IntRange::value(range::saturating_add(x, y)) == s by {
        reveal(range::saturating_add(x, y));
        apply(range::exact_clamp<T>(s));
        close();
    }
}

theorem saturating_read<T: IntRange>(x: T, y: T) {
    let s: Integer = IntRange::value(x) + IntRange::value(y);
    ensures IntRange::value(range::saturating_add(x, y)) == int_range::clip(s, IntRange::lo<T>(), IntRange::hi<T>()) by {
        reveal(range::saturating_add(x, y));
        apply(IntRange::read<T>(s));
        close();
    }
}

theorem outside<T: IntRange>(x: T, y: T) {
    let s: Integer = IntRange::value(x) + IntRange::value(y);
    requires s < IntRange::lo<T>() or IntRange::hi<T>() < s;
    ensures range::checked_add(x, y) == Option<T>::None by {
        reveal(range::checked_add(x, y));
        if s < IntRange::lo<T>() {
            close();
        } else {
            have s > IntRange::hi<T>();
            have (if s > IntRange::hi<T>() { Option<T>::None } else {
                Option<T>::Some(IntRange::clamp<T>(s))
            }) == Option<T>::None;
            close();
        }
    }
}

function rotate<T: IntRange>(x: T, delta: Integer) -> T {
    let l: Integer = IntRange::lo<T>();
    let d: Integer = IntRange::hi<T>() - l + 1;
    IntRange::clamp<T>(l + range::mod_euclid(IntRange::value(x) - l + delta, d))
}

function wrapping_add<T: IntRange>(x: T, y: T) -> T {
    range::rotate(x, IntRange::value(y))
}

function wrapping_sub<T: IntRange>(x: T, y: T) -> T {
    range::rotate(x, -IntRange::value(y))
}

theorem rotate_read<T: IntRange>(x: T, delta: Integer) {
    let l: Integer = IntRange::lo<T>();
    let h: Integer = IntRange::hi<T>();
    let d: Integer = h - l + 1;
    let n: Integer = IntRange::value(x) - l + delta;
    let v: Integer = l + range::mod_euclid(n, d);
    ensures IntRange::value(range::rotate(x, delta)) == v by {
        apply(IntRange::limits<T>());
        apply(range::shift_range(l, h, n));
        have l <= v;
        have v <= h;
        apply(range::exact_clamp<T>(v));
        reveal(range::rotate(x, delta));
        close();
    }
}

theorem add_sub_cancel<T: IntRange>(x: T, y: T) {
    let a: Integer = IntRange::value(x);
    let b: Integer = IntRange::value(y);
    let l: Integer = IntRange::lo<T>();
    let h: Integer = IntRange::hi<T>();
    let d: Integer = h - l + 1;
    let v: Integer = l + range::mod_euclid(a - l + b, d);
    let z: T = range::wrapping_add(x, y);
    ensures range::wrapping_sub(z, y) == x by {
        apply(range::observed(x));
        apply(range::shift_cancel(a, b, l, h));
        reveal(range::wrapping_add(x, y));
        apply(range::rotate_read(x, b));
        have IntRange::value(z) == v;
        reveal(range::wrapping_sub(z, y));
        apply(range::rotate_read(z, -b));
        have IntRange::value(range::wrapping_sub(z, y)) == l + range::mod_euclid(v - l + (-b), d);
        have IntRange::value(range::wrapping_sub(z, y)) == a;
        apply(range::injective(range::wrapping_sub(z, y), x));
        close();
    }
}
```


## `click::integer`

Source: `library/integer.click`, `import click::integer;`. Generic unsigned wrapping operations and arithmetic proofs, width-specific order, definedness and `to_integer` lemmas, round trips through the `to_*` conversions, and `Integer` truncating-division laws. [Trust](../../concepts/trust.md#the-click-library) says which theorems are kernel standard theorems.

See also [additional integer laws](#additional-integer-laws) for order,
arithmetic, address and pointer lemmas.

### Reading order theorem names

Read `lt_of_le_of_ne` as “prove `a < b` from `a <= b` and `a != b`.”
Each `of` introduces a premise. A width prefix selects the machine
version, as in `int32_lt_of_le_of_ne`. In mixed chains the order matters.
`int32_lt_of_lt_of_le` takes the strict comparison first and
`int32_lt_of_le_of_lt` takes it second.

| Given | To prove | Apply |
| --- | --- | --- |
| `a < b` | `a + 1 <= b` | `integer::add_one_le_of_lt` |
| `a + 1 <= b` | `a < b` | `integer::lt_of_add_one_le` |
| `x <= y` | `to_integer(x) <= to_integer(y)` | `integer::int32_to_integer_le` |
| `to_integer(x) <= to_integer(y)` | `x <= y` | `integer::int32_le_of_to_integer_le` |

Here `a` and `b` are mathematical integers and `x` and `y` are `int32`.

### Foundational integer order axioms

These trusted laws expose addition of inequalities, nonnegative scaling, and
integer rounding to ordinary `apply(...)` proofs. They state
mathematical Integer laws; machine operations still need their definedness and
observation bridges. The scaling law is
[`integer::multiply_order_nonnegative`](#integermultiply_order_nonnegative).

### `integer::add_le`

```click
axiom add_le(a: Integer, b: Integer, c: Integer, d: Integer) {
    requires a <= b;
    requires c <= d;
    ensures a + c <= b + d;
}
```

**Meaning:** Adds two inequalities. Both input bounds must be explicitly available.

**Kind:** trusted axiom.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md).

### `integer::le_antisymmetric`

```click
axiom le_antisymmetric(a: Integer, b: Integer) {
    requires a <= b;
    requires b <= a;
    ensures a == b;
}
```

**Meaning:** Opposite non-strict Integer bounds imply equality.

**Kind:** trusted axiom.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md).

### `integer::add_one_le_of_lt`

```click
axiom add_one_le_of_lt(a: Integer, b: Integer) {
    requires a < b;
    ensures a + 1 <= b;
}
```

**Kind:** axiom. Integer discreteness turns a strict bound into its successor bound.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md).

### `integer::lt_of_add_one_le`

```click
theorem lt_of_add_one_le(a: Integer, b: Integer) {
    requires a + 1 <= b;
    ensures a < b by {
        if a < b {
            close();
        } else {
            have b <= a by { close(); }
            have a + 1 + b <= b + a by {
                apply(integer::add_le(a + 1, b, b, a));
                close();
            }
            have not (a + 1 + b <= b + a) by close();
            close();
        }
    }
}
```

**Kind:** proved theorem. The successor bound implies strict order.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md).

### `integer::lt_of_le_of_ne`

```click
theorem lt_of_le_of_ne(a: Integer, b: Integer) {
    requires a <= b;
    requires a != b;
    ensures a < b by {
        if a < b {
            close();
        } else {
            have b <= a by { close(); }
            have a == b by {
                apply(integer::le_antisymmetric(a, b));
            }
            close();
        }
    }
}
```

**Kind:** proved theorem. A non-strict bound and disequality imply strict order.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md).

### `integer::le_substitute`

```click
theorem le_substitute(a: Integer, b: Integer, c: Integer, d: Integer) {
    requires a <= b;
    requires c == a;
    requires d == b;
    ensures c <= d by { rewrite(c, a); rewrite(d, b); close(); }
}
```

**Kind:** proved theorem. These congruence and substitution laws keep affine
composition explicit, including applications whose concrete equality guards
evaluate to `true`.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md).

### `integer::equal_substitute`

```click
theorem equal_substitute(a: Integer, b: Integer, c: Integer, d: Integer) {
    requires a == b;
    requires c == a;
    requires d == b;
    ensures c == d by { rewrite(c, a); rewrite(d, b); close(); }
}
```

**Kind:** proved theorem. These congruence and substitution laws keep affine
composition explicit, including applications whose concrete equality guards
evaluate to `true`.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md).

### `integer::le_difference`

```click
theorem le_difference(a:Integer,b:Integer,value:Integer) {
 requires a<=b;
 requires value==a-b;
 ensures value<=0 by {
  have a + -b <= b + -b by {
   apply(click::integer::add_le(a,b,-b,-b));
   close();
  }
  have value == a + -b by { rewrite(value,a-b); close(); }
  have 0 == b + -b by close();
  apply(click::integer::le_substitute(a + -b,b + -b,value,0));
  close();
 }
}
```

**Kind:** proved theorem.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md).

### `integer::difference_le`

```click
theorem difference_le(a:Integer,b:Integer,value:Integer) {
 requires value<=0;
 requires value==a-b;
 ensures a<=b by {
  have value + b <= 0 + b by {
   apply(click::integer::add_le(value,0,b,b));
   close();
  }
  have a == value + b by { rewrite(value,a-b); close(); }
  have b == 0 + b by close();
  apply(click::integer::le_substitute(value+b,0+b,a,b));
  close();
 }
}
```

**Kind:** proved theorem.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md).

### `integer::le_rearrange`

```click
theorem le_rearrange(a: Integer, b: Integer, c: Integer, d: Integer) {
 requires a <= b;
 requires a - b == c - d;
 ensures c <= d by {
  have a - b <= 0 by {
   apply(click::integer::le_difference(a, b, a - b));
   close();
  }
  apply(click::integer::difference_le(c, d, a - b));
  close();
 }
}
```

**Kind:** proved theorem. An order whose difference is the same Integer as
another order's difference. A signed arithmetic certificate sums its premises
in written order and uses this law once to state the sum as the goal.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md).

### `integer::equal_difference`

```click
theorem equal_difference(a: Integer, b: Integer) {
    requires a == b;
    ensures a - b == 0 by { rewrite(a, b); close(); }
}
```

**Kind:** proved theorem. These congruence and substitution laws keep affine
composition explicit, including applications whose concrete equality guards
evaluate to `true`.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md).

### `integer::equal_add`

```click
theorem equal_add(a: Integer, b: Integer, c: Integer, d: Integer) {
    requires a == b;
    requires c == d;
    ensures a + c == b + d by { rewrite(a, b); rewrite(c, d); close(); }
}
```

**Kind:** proved theorem. These congruence and substitution laws keep affine
composition explicit, including applications whose concrete equality guards
evaluate to `true`.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md).

### `integer::equal_multiply`

```click
theorem equal_multiply(a: Integer, b: Integer, factor: Integer) {
    requires a == b;
    ensures a * factor == b * factor by { rewrite(a, b); close(); }
}
```

**Kind:** proved theorem. These congruence and substitution laws keep affine
composition explicit, including applications whose concrete equality guards
evaluate to `true`.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md).

### `integer::le_of_eq`

```click
theorem le_of_eq(a: Integer, b: Integer) {
    requires a == b;
    ensures a <= b by { rewrite(a, b); close(); }
}
```

**Kind:** proved theorem. These congruence and substitution laws keep affine
composition explicit, including applications whose concrete equality guards
evaluate to `true`.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md).

### `integer::ge_of_eq`

```click
theorem ge_of_eq(a: Integer, b: Integer) {
    requires a == b;
    ensures b <= a by { rewrite(a, b); close(); }
}
```

**Kind:** proved theorem. The reverse direction of `le_of_eq`. A signed
arithmetic certificate uses it to read an equality premise as the bound
`b <= a` without first moving it to difference form.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md).

### `integer::round_down_le`

```click
axiom round_down_le(value: Integer, bound: Integer, divisor: Integer, remainder: Integer) {
    requires 0 < divisor;
    requires remainder < divisor;
    requires value * divisor <= bound * divisor + remainder;
    ensures value <= bound;
}
```

**Meaning:** Rounds an upper bound down to an integer. A positive divisor and a remainder strictly below it are required; the remainder may be negative.

**Kind:** trusted axiom.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md).

### Order, definedness and conversion lemmas

### `integer::int32_add_defined_of_integer_bounds`

```click
theorem int32_add_defined_of_integer_bounds(left: int32, right: int32) {
    requires to_integer(left) + to_integer(right) >= -2147483648;
    requires to_integer(left) + to_integer(right) <= 2147483647;
    ensures defined(left + right) by {
        close();
    }
}
```

Bounds on the mathematical sum establish that signed C addition does not overflow.
Both bounds are required, including when the final program result is in range.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md).

### `integer::uint32_add_to_integer`

```click
theorem uint32_add_to_integer(left: uint32, right: uint32) {
    requires to_integer(left) + to_integer(right) <= 4294967295;
    ensures to_integer(left + right) == to_integer(left) + to_integer(right) by {
        have to_integer(left) + to_integer(right) < integer::modulus<uint32>() by {
            deduce(to_integer(left) + to_integer(right) <= 4294967295);
        }
        apply(integer::add_to_integer(left, right));
        close();
    }
}
```

Unsigned machine addition agrees with mathematical addition when the mathematical sum fits `uint32`. Unsigned definedness alone allows wrapping and cannot establish this equality.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md).

### `integer::uint32_subtract_to_integer`

```click
theorem uint32_subtract_to_integer(left: uint32, right: uint32) {
    requires right <= left;
    ensures to_integer(left - right) == to_integer(left) - to_integer(right) by {
        apply(integer::subtract_to_integer(left, right));
        close();
    }
}
```

Unsigned subtraction agrees with Integer subtraction under the native unsigned no-underflow guard. The rule covers the full `uint32` range. Native definedness alone permits wrapping, so it cannot replace the guard.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md).

### `integer::uint32_divide_to_integer`

```click
theorem uint32_divide_to_integer(left: uint32, right: uint32) {
    requires right != 0u32;
    requires to_integer(right) != 0;
    ensures to_integer(left / right) == truncating_quotient(to_integer(left), to_integer(right)) by {
        apply(integer::divide_to_integer(left, right));
    }
}
```

Applies `integer::divide_to_integer` at `uint32` and retains both original domain conditions.

[stdlib_every_symbol.md](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) checks this theorem.

### `integer::uint32_remainder_to_integer`

```click
theorem uint32_remainder_to_integer(left: uint32, right: uint32) {
    requires right != 0u32;
    requires to_integer(right) != 0;
    ensures to_integer(left % right) == truncating_remainder(to_integer(left), to_integer(right)) by {
        apply(integer::remainder_to_integer(left, right));
    }
}
```

Applies `integer::remainder_to_integer` at `uint32` and retains both original domain conditions.

[stdlib_every_symbol.md](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) checks this theorem.

### `integer::uint32_multiply_to_integer`

```click
theorem uint32_multiply_to_integer(left: uint32, right: uint32) {
    requires right == 0u32 or left <= 4294967295u32 / right;
    ensures to_integer(left * right) == to_integer(left) * to_integer(right) by {
        have (to_integer(left) * to_integer(right)) <= 4294967295 by {
            if right == 0u32 {
                have to_integer(right) == 0 by close();
                have (to_integer(left) * to_integer(right)) == 0 by {
                    rewrite(to_integer(right), 0);
                    close();
                }
                apply(integer::le_substitute(0, 4294967295, (to_integer(left) * to_integer(right)), 4294967295));
                close();
            } else {
                have 0 <= to_integer(right) by close();
                have to_integer(right) != 0 by close();
                have to_integer(left) <= to_integer(4294967295u32 / right) by {
                    cases {
                        right == 0u32 => { close(); }
                        to_integer(left) <= to_integer(4294967295u32 / right) => { close(); }
                    }
                }
                have to_integer(4294967295u32 / right) == truncating_quotient(4294967295, to_integer(right)) by {
                    apply(integer::uint32_divide_to_integer(4294967295u32, right));
                    close();
                }
                have to_integer(left) <= truncating_quotient(4294967295, to_integer(right)) by {
                    rewrite(truncating_quotient(4294967295, to_integer(right)), to_integer(4294967295u32 / right));
                    close();
                }
                have 4294967295 == (truncating_quotient(4294967295, to_integer(right)) * to_integer(right)) + truncating_remainder(4294967295, to_integer(right)) by {
                    apply(integer::truncation_identity(4294967295, to_integer(right)));
                    close();
                }
                have 0 <= truncating_remainder(4294967295, to_integer(right)) by {
                    apply(integer::nonnegative_dividend_remainder(4294967295, to_integer(right)));
                    close();
                }
                have (truncating_quotient(4294967295, to_integer(right)) * to_integer(right)) + 0 <= (truncating_quotient(4294967295, to_integer(right)) * to_integer(right)) + truncating_remainder(4294967295, to_integer(right)) by {
                    apply(integer::add_le((truncating_quotient(4294967295, to_integer(right)) * to_integer(right)), (truncating_quotient(4294967295, to_integer(right)) * to_integer(right)), 0, truncating_remainder(4294967295, to_integer(right))));
                    close();
                }
                have (truncating_quotient(4294967295, to_integer(right)) * to_integer(right)) == (truncating_quotient(4294967295, to_integer(right)) * to_integer(right)) + 0 by close();
                have (truncating_quotient(4294967295, to_integer(right)) * to_integer(right)) <= 4294967295 by {
                    apply(integer::le_substitute((truncating_quotient(4294967295, to_integer(right)) * to_integer(right)) + 0, (truncating_quotient(4294967295, to_integer(right)) * to_integer(right)) + truncating_remainder(4294967295, to_integer(right)), (truncating_quotient(4294967295, to_integer(right)) * to_integer(right)), 4294967295));
                    close();
                }
                have (to_integer(left) * to_integer(right)) <= (truncating_quotient(4294967295, to_integer(right)) * to_integer(right)) by {
                    apply(integer::multiply_order_nonnegative(to_integer(left), truncating_quotient(4294967295, to_integer(right)), to_integer(right)));
                    close();
                }
                apply(integer::le_trans((to_integer(left) * to_integer(right)), (truncating_quotient(4294967295, to_integer(right)) * to_integer(right)), 4294967295));
                close();
            }
        }
        have to_integer(left) * to_integer(right) < integer::modulus<uint32>() by {
            deduce((to_integer(left) * to_integer(right)) <= 4294967295);
        }
        apply(integer::multiply_to_integer(left, right));
        close();
    }
}
```

Unsigned multiplication agrees with Integer multiplication under the native no-overflow guard. A zero right operand satisfies the guard without division; other operands must fit the unsigned quotient ceiling. Native unsigned definedness alone permits wrapping.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md).

### `integer::uint32_mul_guard_of_integer_bound`

```click
theorem uint32_mul_guard_of_integer_bound(left: uint32, right: uint32) {
    requires to_integer(left) * to_integer(right) <= 4294967295;
    ensures right == 0u32 or left <= 4294967295u32 / right by {
        if right != 0u32 {
            have to_integer(right) != 0 by close();
            have 0 <= to_integer(right) by close();
            have 0 < to_integer(right) by {
                apply(integer::lt_of_le_of_ne(0, to_integer(right)));
            }
            apply(integer::add_one_le_of_lt(0, to_integer(right)));
            have 1 <= to_integer(right) by close();
            apply(integer::positive_divisor_quotient_lower(4294967295, to_integer(right), to_integer(left)));
            apply(integer::uint32_divide_to_integer(4294967295u32, right));
            have to_integer(left) <= to_integer(4294967295u32 / right) by {
                rewrite(to_integer(4294967295u32 / right), truncating_quotient(4294967295, to_integer(right)));
                close();
            }
            have left <= 4294967295u32 / right by close();
            close();
        } else {
            have right == 0u32 by close();
            close();
        }
    }
}
```

A mathematical product bound establishes the native checked-multiplication guard used by Rust. The zero right operand needs no division. Combine this rule with `integer::uint32_multiply_to_integer` to prove an exact product from Integer bounds; bounding the already wrapped machine product is insufficient.

**Verified use:** [`mdtests/integer_uint32_product_bound_guard.md`](https://github.com/clicklang/click/blob/master/mdtests/integer_uint32_product_bound_guard.md).

### `integer::uint64_add_to_integer`

```click
theorem uint64_add_to_integer(left: uint64, right: uint64) {
    requires to_integer(left) + to_integer(right) <= 18446744073709551615;
    ensures to_integer(left + right) == to_integer(left) + to_integer(right) by {
        have to_integer(left) + to_integer(right) < integer::modulus<uint64>() by {
            deduce(to_integer(left) + to_integer(right) <= 18446744073709551615);
        }
        apply(integer::add_to_integer(left, right));
        close();
    }
}
```

Unsigned addition agrees with Integer addition when the sum fits uint64. Native unsigned definedness alone permits wrapping.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md).

### `integer::int32_le_add_one_of_le_of_lt`

```click
theorem int32_le_add_one_of_le_of_lt(value: int32, lower: int32, upper: int32) {
    requires lower <= value;
    requires value < upper;

    ensures to_integer(lower) <= to_integer(value + 1) by {
        have -2147483648 <= to_integer(value) by close();
        have to_integer(value) <= to_integer(value) + 1 by close();
        have -2147483648 <= to_integer(value) + 1 by {
            apply(integer::le_trans(-2147483648, to_integer(value), to_integer(value) + 1));
            close();
        }
        have to_integer(value) + 1 <= to_integer(upper) by {
            apply(integer::add_one_le_of_lt(to_integer(value), to_integer(upper)));
            close();
        }
        have to_integer(upper) <= 2147483647 by close();
        have to_integer(value) + 1 <= 2147483647 by {
            apply(integer::le_trans(to_integer(value) + 1, to_integer(upper), 2147483647));
            close();
        }
        have defined(value + 1) by close();
        apply(integer::int32_add_to_integer(value, 1));
        apply(integer::le_trans(to_integer(lower), to_integer(value), to_integer(value) + 1));
        close();
    }
}
```

**Meaning:** Given its listed requirements, proves `to_integer(lower) <= to_integer(value + 1)`.

**Kind:** theorem. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate.

### `integer::int32_add_one_le_of_lt`

```click
theorem int32_add_one_le_of_lt(value: int32, upper: int32) {
    requires value < upper;

    ensures to_integer(value + 1) <= to_integer(upper) by {
        have -2147483648 <= to_integer(value) by close();
        have to_integer(value) <= to_integer(value) + 1 by close();
        have -2147483648 <= to_integer(value) + 1 by {
            apply(integer::le_trans(-2147483648, to_integer(value), to_integer(value) + 1));
            close();
        }
        have to_integer(value) + 1 <= to_integer(upper) by {
            apply(integer::add_one_le_of_lt(to_integer(value), to_integer(upper)));
            close();
        }
        have to_integer(upper) <= 2147483647 by close();
        have to_integer(value) + 1 <= 2147483647 by {
            apply(integer::le_trans(to_integer(value) + 1, to_integer(upper), 2147483647));
            close();
        }
        have defined(value + 1) by close();
        apply(integer::int32_add_to_integer(value, 1));
        close();
    }
}
```

**Meaning:** Given its listed requirements, proves `to_integer(value + 1) <= to_integer(upper)`.

**Kind:** theorem. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate.

### `integer::int32_lt_add_one_of_lt`

```click
theorem int32_lt_add_one_of_lt(value: int32, upper: int32) {
    requires value < upper;

    ensures to_integer(value) < to_integer(value + 1) by {
        have -2147483648 <= to_integer(value) by close();
        have to_integer(value) <= to_integer(value) + 1 by close();
        have -2147483648 <= to_integer(value) + 1 by {
            apply(integer::le_trans(-2147483648, to_integer(value), to_integer(value) + 1));
            close();
        }
        have to_integer(value) + 1 <= to_integer(upper) by {
            apply(integer::add_one_le_of_lt(to_integer(value), to_integer(upper)));
            close();
        }
        have to_integer(upper) <= 2147483647 by close();
        have to_integer(value) + 1 <= 2147483647 by {
            apply(integer::le_trans(to_integer(value) + 1, to_integer(upper), 2147483647));
            close();
        }
        have defined(value + 1) by close();
        apply(integer::int32_add_to_integer(value, 1));
        have to_integer(value) < to_integer(value) + 1 by close();
        close();
    }
}
```

**Meaning:** Given its listed requirements, proves `to_integer(value) < to_integer(value + 1)`.

**Kind:** theorem. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate.

### `integer::int32_add_one_defined_of_lt_max`

```click
theorem int32_add_one_defined_of_lt_max(value: int32) {
    requires value < 2147483647;

    ensures defined(value + 1) by {
        have -2147483648 <= to_integer(value) by close();
        have to_integer(value) <= to_integer(value) + 1 by close();
        have -2147483648 <= to_integer(value) + 1 by {
            apply(integer::le_trans(-2147483648, to_integer(value), to_integer(value) + 1));
            close();
        }
        have to_integer(value) + 1 <= 2147483647 by {
            apply(integer::add_one_le_of_lt(to_integer(value), 2147483647));
            close();
        }
        close();
    }
}
```

**Meaning:** Given its listed requirements, proves `defined(value + 1)`.

**Kind:** theorem. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate.

### `integer::uint64_add_one_le_of_lt`

```click
theorem uint64_add_one_le_of_lt(value: uint64, upper: uint64) {
    requires value < upper;
    ensures to_integer(value + 1u64) <= to_integer(upper) by {
        have to_integer(value) < to_integer(upper) by close();
        have (to_integer(value) + 1) <= to_integer(upper) by {
            apply(integer::add_one_le_of_lt(to_integer(value), to_integer(upper)));
        }
        have to_integer(upper) <= 18446744073709551615 by close();
        have (to_integer(value) + 1) <= 18446744073709551615 by {
            apply(integer::le_trans(to_integer(value) + 1, to_integer(upper), 18446744073709551615));
        }
        have (to_integer(value) + to_integer(1u64)) <= 18446744073709551615 by close();
        have to_integer(value + 1u64) == (to_integer(value) + 1) by {
            apply(integer::uint64_add_to_integer(value, 1u64));
            close();
        }
        rewrite(to_integer(value + 1u64), to_integer(value) + 1);
        close();
    }
}
```

The strict bound on the original value proves the increment fits in `uint64`
and the incremented word remains at most the upper bound.

**Verified use:** [`mdtests/back_edge_closes_an_unsigned_bound_from_the_guard.md`](https://github.com/clicklang/click/blob/master/mdtests/back_edge_closes_an_unsigned_bound_from_the_guard.md).

### `integer::uint64_multiply_to_integer`

```click
theorem uint64_multiply_to_integer(left: uint64, right: uint64) {
    requires to_integer(left) * to_integer(right) <= 18446744073709551615;
    ensures to_integer(left * right) == to_integer(left) * to_integer(right) by {
        have to_integer(left) * to_integer(right) < integer::modulus<uint64>() by {
            deduce(to_integer(left) * to_integer(right) <= 18446744073709551615);
        }
        apply(integer::multiply_to_integer(left, right));
        close();
    }
}
```

Unsigned multiplication agrees with the Integer product when it fits uint64. The explicit product bound excludes wrap.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md).

### `integer::uint64_product_bound_from_division`

```click
theorem uint64_product_bound_from_division(x: uint64, y: uint64) {
    requires y != 0u64;
    requires x <= 18446744073709551615u64 / y;
    ensures to_integer(x) * to_integer(y) <= to_integer(18446744073709551615u64) by {
        have to_integer(y) != 0;
        have 0 <= to_integer(y);
        have 0 <= to_integer(18446744073709551615u64) by close();
        apply(integer::uint64_divide_to_integer(18446744073709551615u64, y));
        have to_integer(x) <= to_integer(18446744073709551615u64 / y);
        apply(integer::multiply_order_nonnegative(to_integer(x), to_integer(18446744073709551615u64 / y), to_integer(y)));
        apply(integer::truncation_identity(to_integer(18446744073709551615u64), to_integer(y)));
        apply(integer::nonnegative_dividend_remainder(to_integer(18446744073709551615u64), to_integer(y)));
        have to_integer(18446744073709551615u64 / y) * to_integer(y) == truncating_quotient(to_integer(18446744073709551615u64), to_integer(y)) * to_integer(y) by {
            rewrite(to_integer(18446744073709551615u64 / y), truncating_quotient(to_integer(18446744073709551615u64), to_integer(y)));
            close();
        }
        deduce(
            to_integer(x) * to_integer(y) <= to_integer(18446744073709551615u64 / y) * to_integer(y),
            to_integer(18446744073709551615u64 / y) * to_integer(y) == truncating_quotient(to_integer(18446744073709551615u64), to_integer(y)) * to_integer(y),
            to_integer(18446744073709551615u64) == truncating_quotient(to_integer(18446744073709551615u64), to_integer(y)) * to_integer(y) + truncating_remainder(to_integer(18446744073709551615u64), to_integer(y)),
            0 <= truncating_remainder(to_integer(18446744073709551615u64), to_integer(y))
        );
    }
}
```

A nonzero native divisor and `x <= 18446744073709551615u64 / y` bound the
exact Integer product. Use this before `integer::uint64_multiply_to_integer` when the
program exposes a division-based overflow guard.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md).

### `integer::uint64_subtract_to_integer`

```click
theorem uint64_subtract_to_integer(left: uint64, right: uint64) {
    requires to_integer(right) <= to_integer(left);
    ensures to_integer(left - right) == to_integer(left) - to_integer(right) by {
        apply(integer::subtract_to_integer(left, right));
        close();
    }
}
```

Unsigned subtraction agrees with Integer subtraction when the subtrahend is at most the minuend, excluding underflow.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md).

### `integer::uint64_divide_to_integer`

```click
theorem uint64_divide_to_integer(left: uint64, right: uint64) {
    requires right != 0u64;
    requires to_integer(right) != 0;
    ensures to_integer(left / right) == truncating_quotient(to_integer(left), to_integer(right)) by {
        apply(integer::divide_to_integer(left, right));
    }
}
```

Applies `integer::divide_to_integer` at `uint64` and retains both original domain conditions.

[stdlib_every_symbol.md](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) checks this theorem.

### `integer::uint64_remainder_to_integer`

```click
theorem uint64_remainder_to_integer(left: uint64, right: uint64) {
    requires right != 0u64;
    requires to_integer(right) != 0;
    ensures to_integer(left % right) == truncating_remainder(to_integer(left), to_integer(right)) by {
        apply(integer::remainder_to_integer(left, right));
    }
}
```

Applies `integer::remainder_to_integer` at `uint64` and retains both original domain conditions.

[stdlib_every_symbol.md](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) checks this theorem.

### `integer::uint64_le_of_to_integer_le`

```click
theorem uint64_le_of_to_integer_le(left: uint64, right: uint64) {
    requires to_integer(left) <= to_integer(right);
    ensures left <= right by close();
}
```

Exact Integer observation order implies native uint64 non-strict order. The mathematical order premise is required.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md).

### `integer::uint32_pack_uint16_to_integer`

```click
theorem uint32_pack_uint16_to_integer(low: uint32, high: uint32) {
    requires low <= 65535u32;
    requires high <= 65535u32;
    ensures to_integer(low | (high << 16)) == to_integer(low) + 65536 * to_integer(high);
}
```

Two unsigned 16-bit fields have this exact packed Integer value when both native bounds hold.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md).

### `integer::uint32_pack_uint16_high_first_to_integer`

```click
theorem uint32_pack_uint16_high_first_to_integer(low: uint32, high: uint32) {
    requires low <= 65535u32;
    requires high <= 65535u32;
    ensures to_integer((high << 16) | low) == to_integer(low) + 65536 * to_integer(high);
}
```

Two unsigned 16-bit fields have this exact packed Integer value with the shifted high field written first. Both native bounds are required.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md).

### `integer::uint32_unpack_uint16_low`

```click
theorem uint32_unpack_uint16_low(low: uint32, high: uint32) {
    requires low <= 65535u32;
    requires high <= 65535u32;
    ensures (((high << 16) | low) & 65535u32) == low;
}
```

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md).

### `integer::uint32_unpack_uint16_high`

```click
theorem uint32_unpack_uint16_high(low: uint32, high: uint32) {
    requires low <= 65535u32;
    requires high <= 65535u32;
    ensures ((((high << 16) | low) >> 16) & 65535u32) == high;
}
```

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md).

These exact word identities require both fields to fit in 16 bits. The high
word uses a logical right shift, so the identity also holds when the packed
word's top bit is set. Their bounds are checked premises of the kernel rules.

### `integer::uint64_pack_uint16_to_integer`

```click
theorem uint64_pack_uint16_to_integer(low: uint64, high: uint64) {
    requires low <= 65535u64;
    requires high <= 65535u64;
    ensures to_integer(low | (high << 16)) == to_integer(low) + 65536 * to_integer(high);
}
```

Two unsigned 16-bit fields have this exact packed Integer value when both native bounds hold.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md).

### `integer::uint64_unpack_uint16_low`

```click
theorem uint64_unpack_uint16_low(low: uint64, high: uint64) {
    requires low <= 65535u64;
    requires high <= 65535u64;
    ensures ((low | (high << 16)) & 65535u64) == low;
}
```

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md).

### `integer::uint64_unpack_uint16_high`

```click
theorem uint64_unpack_uint16_high(low: uint64, high: uint64) {
    requires low <= 65535u64;
    requires high <= 65535u64;
    ensures (((low | (high << 16)) >> 16) & 65535u64) == high;
}
```

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md).

The kernel issues these exact LP64 word identities only with both 16-bit field
bounds. They retain all packed bits, including bit 31; the high field uses a
logical right shift.

### `integer::uint64_not_ge_of_lt`

```click
theorem uint64_not_ge_of_lt(left: uint64, right: uint64) {
    requires left < right;
    ensures not (left >= right) by close();
}
```

A strict unsigned order excludes the opposite greater-or-equal branch.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md).

### `integer::uint32_to_integer_le`

```click
theorem uint32_to_integer_le(left: uint32, right: uint32) {
    requires left <= right;
    ensures to_integer(left) <= to_integer(right) by close();
}
```

Preserves native unsigned order in exact Integer observations, including values above the sign bit. The native order premise is required.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md).

### `integer::uint32_le_of_to_integer_le`

```click
theorem uint32_le_of_to_integer_le(left: uint32, right: uint32) {
    requires to_integer(left) <= to_integer(right);
    ensures left <= right by close();
}
```

Reflects exact Integer observation order into native unsigned order. The mathematical order premise is required.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md).

### `integer::uint32_eq_of_to_integer_eq`

```click
theorem uint32_eq_of_to_integer_eq(left: uint32, right: uint32) {
    requires to_integer(left) == to_integer(right);
    ensures left == right by close();
}
```

Reflects equal exact Integer observations into native unsigned equality. Every
32-bit pattern, including those above the signed sign bit, has one unsigned
Integer value, so the observation is injective.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md).

### `integer::uint32_rem_lt_of_ne_zero`

```click
theorem uint32_rem_lt_of_ne_zero(value: uint32, divisor: uint32) {
    requires divisor != 0u32;
    ensures value % divisor < divisor by {
        have to_integer(divisor) != 0 by close();
        have 0 <= to_integer(divisor) by close();
        have 0 < to_integer(divisor) by {
            apply(integer::lt_of_le_of_ne(0, to_integer(divisor)));
        }
        apply(integer::uint32_remainder_to_integer(value, divisor));
        apply(integer::positive_divisor_remainder_upper(to_integer(value), to_integer(divisor)));
        have truncating_remainder(to_integer(value), to_integer(divisor)) + 1 <= (to_integer(divisor) - 1) + 1 by {
            apply(integer::add_le(truncating_remainder(to_integer(value), to_integer(divisor)), to_integer(divisor) - 1, 1, 1));
        }
        have truncating_remainder(to_integer(value), to_integer(divisor)) + 1 <= to_integer(divisor) by {
            have to_integer(divisor) == (to_integer(divisor) - 1) + 1 by close();
            apply(integer::le_substitute(truncating_remainder(to_integer(value), to_integer(divisor)) + 1, (to_integer(divisor) - 1) + 1, truncating_remainder(to_integer(value), to_integer(divisor)) + 1, to_integer(divisor)));
        }
        have to_integer(value % divisor) + 1 == truncating_remainder(to_integer(value), to_integer(divisor)) + 1 by {
            apply(integer::equal_add(to_integer(value % divisor), truncating_remainder(to_integer(value), to_integer(divisor)), 1, 1));
        }
        have to_integer(value % divisor) + 1 <= to_integer(divisor) by {
            apply(integer::le_substitute(truncating_remainder(to_integer(value), to_integer(divisor)) + 1, to_integer(divisor), to_integer(value % divisor) + 1, to_integer(divisor)));
        }
        apply(integer::lt_of_add_one_le(to_integer(value % divisor), to_integer(divisor)));
    }
}
```

The unsigned remainder is below its divisor for any dividend. The nonzero divisor premise is essential.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md).

### `integer::uint32_to_integer_bounds`

```click
theorem uint32_to_integer_bounds(value: uint32) {
    ensures 0 <= to_integer(value) by {
        have 0u32 <= value;
        apply(integer::uint32_to_integer_le(0u32, value));
    }
    ensures to_integer(value) <= 4294967295 by {
        have value <= 4294967295u32;
        apply(integer::uint32_to_integer_le(value, 4294967295u32));
    }
}
```

Proves the full unsigned observation range from native order. This theorem does not distribute observations over wrapping operations.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md).

### `integer::int32_add_to_integer`

```click
theorem int32_add_to_integer(left: int32, right: int32) {
    requires defined(left + right);
    ensures to_integer(left + right) == to_integer(left) + to_integer(right) by {
        have -2147483648 <= to_integer(left) + to_integer(right) by {
            close();
        }
        have to_integer(left) + to_integer(right) <= 2147483647 by {
            close();
        }
        have to_integer(left + right) == to_integer(left) + to_integer(right) by {
            close();
        }
        close();
    }
}
```

A defined signed C addition has the same value as mathematical Integer addition.
The definedness premise excludes overflow; the equality is not unconditional.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md).

### `integer::int64_subtract_to_integer`

```click
theorem int64_subtract_to_integer(left: int64, right: int64) {
    requires defined(left - right);
    ensures to_integer(left - right) == to_integer(left) - to_integer(right) by {
        have -9223372036854775808 <= to_integer(left) - to_integer(right) by {
            close();
        }
        have to_integer(left) - to_integer(right) <= 9223372036854775807 by {
            close();
        }
        have to_integer(left - right) == to_integer(left) - to_integer(right) by {
            close();
        }
        close();
    }
}
```

A defined signed 64-bit operation has its exact mathematical Integer value.
The native definedness premise excludes overflow; this law does not establish
that premise or infer any operand range.

**Verified use:** [`mdtests/int64_integer_operation_bridges.md`](https://github.com/clicklang/click/blob/master/mdtests/int64_integer_operation_bridges.md).

### `integer::int32_subtract_to_integer`

```click
theorem int32_subtract_to_integer(left: int32, right: int32) {
    requires defined(left - right);
    ensures to_integer(left - right) == to_integer(left) - to_integer(right) by {
        have -2147483648 <= to_integer(left) - to_integer(right) by {
            close();
        }
        have to_integer(left) - to_integer(right) <= 2147483647 by {
            close();
        }
        have to_integer(left - right) == to_integer(left) - to_integer(right) by {
            close();
        }
        close();
    }
}
```

A defined signed C subtraction has the same value as mathematical Integer subtraction.
The definedness premise excludes overflow; the equality is not unconditional.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md).

### `integer::int32_to_integer_le`

```click
theorem int32_to_integer_le(left: int32, right: int32) {
    requires left <= right;
    ensures to_integer(left) <= to_integer(right) by close();
}
```

A signed C order fact transfers to the exact mathematical observations of the
two operands. The C order premise is required; the bridge does not assume an
order between unrelated machine values.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md).

### `integer::int32_le_of_to_integer_le`

```click
theorem int32_le_of_to_integer_le(left: int32, right: int32) {
    requires to_integer(left) <= to_integer(right);
    ensures left <= right by close();
}
```

A proved non-strict order between exact signed observations establishes the native order. The named requirement is necessary; no ambient machine range or overflow fact is inferred.

**Verified use:** [`mdtests/signed_integer_order_bridges.md`](https://github.com/clicklang/click/blob/master/mdtests/signed_integer_order_bridges.md).

### `integer::int64_le_of_to_integer_le`

```click
theorem int64_le_of_to_integer_le(left: int64, right: int64) {
    requires to_integer(left) <= to_integer(right);
    ensures left <= right by close();
}
```

A proved non-strict order between exact signed observations establishes the native order. The named requirement is necessary; no ambient machine range or overflow fact is inferred.

**Verified use:** [`mdtests/signed_integer_order_bridges.md`](https://github.com/clicklang/click/blob/master/mdtests/signed_integer_order_bridges.md).

### `integer::uint32_difference_decreases_after_increment`

```click
theorem uint32_difference_decreases_after_increment(value: uint32, bound: uint32) {
    requires value < bound;
    ensures to_integer((0u32 - value) + (bound - 1u32)) < to_integer((0u32 - value) + bound) by {
        apply(integer::difference_decreases_after_increment(value, bound));
    }
}
```

The `uint32` specialization of `integer::difference_decreases_after_increment`.

[stdlib_every_symbol.md](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) checks this theorem.

### `integer::int32_eq_of_le_of_not_lt`

```click
theorem int32_eq_of_le_of_not_lt(left: int32, right: int32) {
    requires left <= right;
    requires not (left < right);

    ensures left == right by {
        have to_integer(right) <= to_integer(left) by close();
        apply(integer::le_antisymmetric(to_integer(left), to_integer(right)));
        close();
    }
}
```

**Meaning:** Given its listed requirements, proves `left == right`.

**Kind:** theorem. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate.

### `integer::int32_lt_of_le_of_ne`

```click
theorem int32_lt_of_le_of_ne(left: int32, right: int32) {
    requires left <= right;
    requires left != right;

    ensures left < right by {
        have to_integer(left) != to_integer(right) by close();
        apply(integer::lt_of_le_of_ne(to_integer(left), to_integer(right)));
        close();
    }
}
```

**Meaning:** Given its listed requirements, proves `left < right`.

**Kind:** theorem. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate.

### Unsigned wrapping arithmetic

With `import click::integer;`, the functions `integer::wrapping_add`,
`integer::wrapping_sub` and `integer::wrapping_mul` take two words of
the same unsigned type. Each result wraps modulo `integer::modulus<T>()`.
All five unsigned formats support these functions. For example,
`integer::wrapping_add<uint8>(255, 1)` returns zero.

A comparison such as `result == x + y` uses an exact sum. Use
`result == (x + y : T)` or `result == integer::wrapping_add(x, y)`
for the modular sum at `T`. The original 32-bit and 64-bit functions
remain available and each still opens with one `reveal`. See
`mdtests/uintn_library.md` and `mdtests/uintn_legacy.md`.

### `integer::bits`

```click
function bits<T: uintn>() -> Integer;
```

The number of bits of `T`. It lies between 8 and 128 inclusive.

[uintn_conversion.md](https://github.com/clicklang/click/blob/master/mdtests/uintn_conversion.md) checks this function.

### `integer::modulus`

```click
function modulus<T: uintn>() -> Integer;
```

The mathematical integer 2 raised to the bit count of `T`. As an `Integer` it can denote 2^128.

[uintn_conversion.md](https://github.com/clicklang/click/blob/master/mdtests/uintn_conversion.md) checks this function.

### `integer::max`

```click
function max<T: uintn>() -> Integer;
```

The largest value representable in `T`, returned as a mathematical integer one less than the modulus.

[uintn_conversion.md](https://github.com/clicklang/click/blob/master/mdtests/uintn_conversion.md) checks this function.

### `integer::from_integer`

```click
function from_integer<T: uintn>(n: Integer) -> T;
```

The unique word whose observation is `n`. Its domain requires `0 <= n` and `n < integer::modulus<T>()`.

[uintn_conversion.md](https://github.com/clicklang/click/blob/master/mdtests/uintn_conversion.md) checks this function.

### `integer::wrapping_from`

```click
function wrapping_from<T: uintn>(n: Integer) -> T;
```

The unsigned representative of `n` modulo `integer::modulus<T>()`. This takes every integer. In particular `-1` yields the maximum.

[uintn_conversion.md](https://github.com/clicklang/click/blob/master/mdtests/uintn_conversion.md) checks this function.

### `integer::wrapping_add`

```click
function wrapping_add<T: uintn>(left: T, right: T) -> T {
    left + right
}
```

The sum in `T`, reduced modulo `integer::modulus<T>()`. The two operands must have one unsigned type.

[uintn_library.md](https://github.com/clicklang/click/blob/master/mdtests/uintn_library.md) checks this function.

### `integer::wrapping_sub`

```click
function wrapping_sub<T: uintn>(left: T, right: T) -> T {
    left - right
}
```

The difference in `T`. A borrow adds the modulus to the mathematical difference.

[uintn_library.md](https://github.com/clicklang/click/blob/master/mdtests/uintn_library.md) checks this function.

### `integer::wrapping_mul`

```click
function wrapping_mul<T: uintn>(left: T, right: T) -> T {
    left * right
}
```

The product in `T`, reduced modulo the modulus. A nonzero factor may still have a zero product with another nonzero word.

[uintn_library.md](https://github.com/clicklang/click/blob/master/mdtests/uintn_library.md) checks this function.

### `integer::uint32_wrapping_add`

```click
function uint32_wrapping_add(left: uint32, right: uint32) -> uint32 {
    left + right
}
```

**Meaning:** The C uint32 sum `left + right`, reduced modulo 2^32.

**Kind:** function. Parameter types and the result type are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate.

### `integer::uint32_wrapping_sub`

```click
function uint32_wrapping_sub(left: uint32, right: uint32) -> uint32 {
    left - right
}
```

**Meaning:** The C uint32 difference `left - right`, reduced modulo 2^32.

**Kind:** function. Parameter types and the result type are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate.

### `integer::uint32_wrapping_mul`

```click
function uint32_wrapping_mul(left: uint32, right: uint32) -> uint32 {
    left * right
}
```

**Meaning:** The C uint32 product `left * right`, reduced modulo 2^32.

**Kind:** function. Parameter types and the result type are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate.

### `integer::uint64_wrapping_add`

```click
function uint64_wrapping_add(left: uint64, right: uint64) -> uint64 {
    left + right
}
```

**Meaning:** The C uint64 sum `left + right`, reduced modulo 2^64.

**Kind:** function. Parameter types and the result type are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate.

### `integer::uint64_wrapping_sub`

```click
function uint64_wrapping_sub(left: uint64, right: uint64) -> uint64 {
    left - right
}
```

**Meaning:** The C uint64 difference `left - right`, reduced modulo 2^64.

**Kind:** function. Parameter types and the result type are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate.

### `integer::uint64_wrapping_mul`

```click
function uint64_wrapping_mul(left: uint64, right: uint64) -> uint64 {
    left * right
}
```

**Meaning:** The C uint64 product `left * right`, reduced modulo 2^64.

**Kind:** function. Parameter types and the result type are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate.

### Integer round trips

### `integer::to_int8_round_trip`

```click
theorem to_int8_round_trip(z: Integer) {
    requires z >= -128;
    requires z <= 127;
    ensures to_integer(to_int8(z)) == z by {
        have -128 <= z by {
            close();
        }
        have z <= 127 by {
            close();
        }
        close();
    }
}
```

An Integer within the exact `int8` range retains its value after conversion
to that machine type and back. Both bounds are required. The proof is the
`integer_cast_identity` certificate that the omitted proof plans and
`click expand` writes; it is no kernel standard theorem.


### `integer::to_int16_round_trip`

```click
theorem to_int16_round_trip(z: Integer) {
    requires z >= -32768;
    requires z <= 32767;
    ensures to_integer(to_int16(z)) == z by {
        have -32768 <= z by {
            close();
        }
        have z <= 32767 by {
            close();
        }
        close();
    }
}
```

An Integer within the exact `int16` range retains its value after conversion
to that machine type and back. Both bounds are required. The proof is the
`integer_cast_identity` certificate that the omitted proof plans and
`click expand` writes; it is no kernel standard theorem.

### `integer::to_int32_round_trip`

```click
theorem to_int32_round_trip(z: Integer) {
    requires z >= -2147483648;
    requires z <= 2147483647;
    ensures to_integer(to_int32(z)) == z by {
        have -2147483648 <= z by {
            close();
        }
        have z <= 2147483647 by {
            close();
        }
        close();
    }
}
```

An Integer within the exact `int32` range retains its value after conversion
to that machine type and back. Both bounds are required. The proof is the
`integer_cast_identity` certificate that the omitted proof plans and
`click expand` writes; it is no kernel standard theorem.

### `integer::to_uint8_round_trip`

```click
theorem to_uint8_round_trip(z: Integer) {
    requires z >= 0;
    requires z <= 255;
    ensures to_integer(to_uint8(z)) == z by {
        have 0 <= z by {
            close();
        }
        have z <= 255 by {
            close();
        }
        close();
    }
}
```

An Integer within the exact `uint8` range retains its value after conversion
to that machine type and back. Both bounds are required. The proof is the
`integer_cast_identity` certificate that the omitted proof plans and
`click expand` writes; it is no kernel standard theorem.

### `integer::to_uint16_round_trip`

```click
theorem to_uint16_round_trip(z: Integer) {
    requires z >= 0;
    requires z <= 65535;
    ensures to_integer(to_uint16(z)) == z by {
        have 0 <= z by {
            close();
        }
        have z <= 65535 by {
            close();
        }
        close();
    }
}
```

An Integer within the exact `uint16` range retains its value after conversion
to that machine type and back. Both bounds are required. The proof is the
`integer_cast_identity` certificate that the omitted proof plans and
`click expand` writes; it is no kernel standard theorem.

### `integer::to_uint32_round_trip`

```click
theorem to_uint32_round_trip(z: Integer) {
    requires z >= 0;
    requires z <= 4294967295;
    ensures to_integer(to_uint32(z)) == z by {
        have 0 <= z by {
            close();
        }
        have z <= 4294967295 by {
            close();
        }
        close();
    }
}
```

An Integer within the exact `uint32` range retains its value after conversion
to that machine type and back. Both bounds are required. The proof is the
`integer_cast_identity` certificate that the omitted proof plans and
`click expand` writes; it is no kernel standard theorem.

### `integer::to_int64_round_trip`

```click
theorem to_int64_round_trip(z: Integer) {
    requires z >= -9223372036854775808;
    requires z <= 9223372036854775807;
    ensures to_integer(to_int64(z)) == z by {
        have -9223372036854775808 <= z by {
            close();
        }
        have z <= 9223372036854775807 by {
            close();
        }
        close();
    }
}
```

An Integer within the exact `int64` range retains its value after conversion
to that machine type and back. Both bounds are required. The proof is the
`integer_cast_identity` certificate that the omitted proof plans and
`click expand` writes; it is no kernel standard theorem.

### `integer::to_uint64_round_trip`

```click
theorem to_uint64_round_trip(z: Integer) {
    requires z >= 0;
    requires z <= 18446744073709551615;
    ensures to_integer(to_uint64(z)) == z by {
        have 0 <= z by {
            close();
        }
        have z <= 18446744073709551615 by {
            close();
        }
        close();
    }
}
```

An Integer within the exact `uint64` range retains its value after conversion
to that machine type and back. Both bounds are required. The proof is the
`integer_cast_identity` certificate that the omitted proof plans and
`click expand` writes; it is no kernel standard theorem.

### Mathematical truncating division

These Integer laws use truncation toward zero, independently of native machine
widths and of the planned Euclidean `/` and `%` operators. They do not establish
native division or narrowing safety.

### `integer::truncation_identity`

```click
theorem truncation_identity(n: Integer, d: Integer) {
    requires d != 0;
    ensures n == truncating_quotient(n, d) * d + truncating_remainder(n, d);
}
```

### `integer::positive_divisor_remainder_lower`

```click
theorem positive_divisor_remainder_lower(n: Integer, d: Integer) {
    requires d != 0;
    requires 0 < d;
    ensures 1 - d <= truncating_remainder(n, d);
}
```

### `integer::positive_divisor_remainder_upper`

```click
theorem positive_divisor_remainder_upper(n: Integer, d: Integer) {
    requires d != 0;
    requires 0 < d;
    ensures truncating_remainder(n, d) <= d - 1;
}
```

### `integer::nonnegative_dividend_remainder`

```click
theorem nonnegative_dividend_remainder(n: Integer, d: Integer) {
    requires d != 0;
    requires 0 <= n;
    ensures 0 <= truncating_remainder(n, d);
}
```

### `integer::nonpositive_dividend_remainder`

```click
theorem nonpositive_dividend_remainder(n: Integer, d: Integer) {
    requires d != 0;
    requires n <= 0;
    ensures truncating_remainder(n, d) <= 0;
}
```


### `integer::multiply_add`

```click
axiom multiply_add(a: Integer, b: Integer, c: Integer) {
    ensures (a + b) * c == a * c + b * c;
}
```


### `integer::floor_from_remainder`

```click
theorem floor_from_remainder(n: Integer, d: Integer, q: Integer, r: Integer, value: Integer) {
    requires 0 < d;
    requires n == q * d + r;
    requires 1 - d <= r;
    requires r <= d - 1;
    requires r < 0 implies value == q + -1;
    requires 0 <= r implies value == q;
    ensures value * d <= n by {
        if r < 0 {
            have value == q + -1;
            apply(integer::multiply_add(q, -1, d));
            rewrite(value, q + -1);
            rewrite((q + -1) * d, q * d + -1 * d);
            deduce(n == q * d + r, 1 - d <= r);
        } else {
            have 0 <= r by { deduce(not (r < 0)); }
            have value == q;
            rewrite(value, q);
            deduce(n == q * d + r, 0 <= r);
        }
    }
    ensures n < (value + 1) * d by {
        if r < 0 {
            have value == q + -1;
            have value + 1 == q by { deduce(value == q + -1); }
            rewrite(value + 1, q);
            deduce(n == q * d + r, r < 0);
        } else {
            have 0 <= r by { deduce(not (r < 0)); }
            have value == q;
            apply(integer::multiply_add(q, 1, d));
            rewrite(value, q);
            rewrite((q + 1) * d, q * d + 1 * d);
            deduce(n == q * d + r, r <= d - 1);
        }
    }
}
```


### `integer::ceiling_from_remainder`

```click
theorem ceiling_from_remainder(n: Integer, d: Integer, q: Integer, r: Integer, value: Integer) {
    requires 0 < d;
    requires n == q * d + r;
    requires 1 - d <= r;
    requires r <= d - 1;
    requires 0 < r implies value == q + 1;
    requires r <= 0 implies value == q;
    ensures n <= value * d by {
        if 0 < r {
            have value == q + 1;
            apply(integer::multiply_add(q, 1, d));
            rewrite(value, q + 1);
            rewrite((q + 1) * d, q * d + 1 * d);
            deduce(n == q * d + r, r <= d - 1);
        } else {
            have r <= 0 by { deduce(not (0 < r)); }
            have value == q;
            rewrite(value, q);
            deduce(n == q * d + r, r <= 0);
        }
    }
    ensures (value + -1) * d < n by {
        if 0 < r {
            have value == q + 1;
            have value + -1 == q by { deduce(value == q + 1); }
            rewrite(value + -1, q);
            deduce(n == q * d + r, 0 < r);
        } else {
            have r <= 0 by { deduce(not (0 < r)); }
            have value == q;
            apply(integer::multiply_add(q, -1, d));
            rewrite(value, q);
            rewrite((q + -1) * d, q * d + -1 * d);
            deduce(n == q * d + r, 1 - d <= r);
        }
    }
}
```


### `integer::positive_divisor_quotient_lower`

```click
theorem positive_divisor_quotient_lower(n: Integer, d: Integer, bound: Integer) {
    requires d != 0;
    requires 1 <= d;
    requires (bound * d) <= n;
    ensures bound <= truncating_quotient(n, d) by {
        have 0 < d by {
            have 0 + 1 <= d by {
                close();
            }
            apply(integer::lt_of_add_one_le(0, d));
            close();
        }
        have n == (truncating_quotient(n, d) * d) + truncating_remainder(n, d) by {
            apply(integer::truncation_identity(n, d));
            close();
        }
        have n + -(truncating_remainder(n, d)) == (truncating_quotient(n, d) * d) by {
            apply(integer::sum_difference(n, (truncating_quotient(n, d) * d), truncating_remainder(n, d)));
            close();
        }
        have -(truncating_quotient(n, d) * d) == -n + truncating_remainder(n, d) by {
            apply(integer::sum_difference(n, (truncating_quotient(n, d) * d), truncating_remainder(n, d)));
            close();
        }
        have n == truncating_remainder(n, d) + (truncating_quotient(n, d) * d) by {
            apply(integer::sum_commute(n, (truncating_quotient(n, d) * d), truncating_remainder(n, d)));
            close();
        }
        have truncating_remainder(n, d) <= (d - 1) by {
            apply(integer::positive_divisor_remainder_upper(n, d));
            close();
        }
        have -(d - 1) <= -(truncating_remainder(n, d)) by {
            apply(integer::negate_order(truncating_remainder(n, d), (d - 1)));
            close();
        }
        have (bound * d) + -(d - 1) <= n + -(truncating_remainder(n, d)) by {
            apply(integer::add_le((bound * d), n, -(d - 1), -(truncating_remainder(n, d))));
            close();
        }
        have (bound * d) - (d - 1) <= (truncating_quotient(n, d) * d) by {
            have (bound * d) - (d - 1) == (bound * d) + -(d - 1) by {
                close();
            }
            have (truncating_quotient(n, d) * d) == n + -(truncating_remainder(n, d)) by {
                close();
            }
            apply(integer::le_substitute((bound * d) + -(d - 1), n + -(truncating_remainder(n, d)), (bound * d) - (d - 1), (truncating_quotient(n, d) * d)));
            close();
        }
        have -(truncating_quotient(n, d) * d) <= -((bound * d) - (d - 1)) by {
            apply(integer::negate_order((bound * d) - (d - 1), (truncating_quotient(n, d) * d)));
            close();
        }
        have -(truncating_quotient(n, d)) * d == -(truncating_quotient(n, d) * d) by {
            apply(integer::negate_multiply(truncating_quotient(n, d), d));
            close();
        }
        have -bound * d == -(bound * d) by {
            apply(integer::negate_multiply(bound, d));
            close();
        }
        have -(truncating_quotient(n, d)) * d <= -bound * d + (d - 1) by {
            have -(truncating_quotient(n, d)) * d == -(truncating_quotient(n, d) * d) by {
                rewrite(-(truncating_quotient(n, d)) * d, -(truncating_quotient(n, d) * d));
                close();
            }
            have -bound * d + (d - 1) == -((bound * d) - (d - 1)) by {
                rewrite(-bound * d, -(bound * d));
                close();
            }
            apply(integer::le_substitute(-(truncating_quotient(n, d) * d), -((bound * d) - (d - 1)), -(truncating_quotient(n, d)) * d, -bound * d + (d - 1)));
            close();
        }
        have 0 < d by {
            have 0 + 1 <= d by {
                close();
            }
            apply(integer::lt_of_add_one_le(0, d));
            close();
        }
        have (d - 1) < d by {
            close();
        }
        have -(truncating_quotient(n, d)) <= -bound by {
            apply(integer::round_down_le(-(truncating_quotient(n, d)), -bound, d, (d - 1)));
            close();
        }
        have -(-bound) <= -(-(truncating_quotient(n, d))) by {
            apply(integer::negate_order(-(truncating_quotient(n, d)), -bound));
            close();
        }
        have bound == -(-bound) by {
            close();
        }
        have truncating_quotient(n, d) == -(-(truncating_quotient(n, d))) by {
            close();
        }
        apply(integer::le_substitute(-(-bound), -(-(truncating_quotient(n, d))), bound, truncating_quotient(n, d)));
        close();
    }
}
```


### `integer::positive_divisor_quotient_upper`

```click
theorem positive_divisor_quotient_upper(n: Integer, d: Integer, bound: Integer) {
    requires d != 0;
    requires 1 <= d;
    requires n <= (bound * d);
    ensures truncating_quotient(n, d) <= bound by {
        have 0 < d by {
            have 0 + 1 <= d by {
                close();
            }
            apply(integer::lt_of_add_one_le(0, d));
            close();
        }
        have n == (truncating_quotient(n, d) * d) + truncating_remainder(n, d) by {
            apply(integer::truncation_identity(n, d));
            close();
        }
        have n + -(truncating_remainder(n, d)) == (truncating_quotient(n, d) * d) by {
            apply(integer::sum_difference(n, (truncating_quotient(n, d) * d), truncating_remainder(n, d)));
            close();
        }
        have -(truncating_quotient(n, d) * d) == -n + truncating_remainder(n, d) by {
            apply(integer::sum_difference(n, (truncating_quotient(n, d) * d), truncating_remainder(n, d)));
            close();
        }
        have n == truncating_remainder(n, d) + (truncating_quotient(n, d) * d) by {
            apply(integer::sum_commute(n, (truncating_quotient(n, d) * d), truncating_remainder(n, d)));
            close();
        }
        have 1 - d <= truncating_remainder(n, d) by {
            apply(integer::positive_divisor_remainder_lower(n, d));
            close();
        }
        have -(truncating_remainder(n, d)) <= (d - 1) by {
            have -(truncating_remainder(n, d)) <= -(1 - d) by {
                apply(integer::negate_order(1 - d, truncating_remainder(n, d)));
                close();
            }
            have -(truncating_remainder(n, d)) == -(truncating_remainder(n, d)) by {
                close();
            }
            have (d - 1) == -(1 - d) by {
                close();
            }
            apply(integer::le_substitute(-(truncating_remainder(n, d)), -(1 - d), -(truncating_remainder(n, d)), (d - 1)));
            close();
        }
        have n + -(truncating_remainder(n, d)) <= (bound * d) + (d - 1) by {
            apply(integer::add_le(n, (bound * d), -(truncating_remainder(n, d)), (d - 1)));
            close();
        }
        have (truncating_quotient(n, d) * d) <= (bound * d) + (d - 1) by {
            have (truncating_quotient(n, d) * d) == n + -(truncating_remainder(n, d)) by {
                close();
            }
            have (bound * d) + (d - 1) == (bound * d) + (d - 1) by {
                close();
            }
            apply(integer::le_substitute(n + -(truncating_remainder(n, d)), (bound * d) + (d - 1), (truncating_quotient(n, d) * d), (bound * d) + (d - 1)));
            close();
        }
        have 0 < d by {
            have 0 + 1 <= d by {
                close();
            }
            apply(integer::lt_of_add_one_le(0, d));
            close();
        }
        have (d - 1) < d by {
            close();
        }
        apply(integer::round_down_le(truncating_quotient(n, d), bound, d, (d - 1)));
        close();
    }
}
```


### `integer::positive_divisor_quotient_strict_lower`

```click
theorem positive_divisor_quotient_strict_lower(n: Integer, d: Integer, bound: Integer) {
    requires d != 0;
    requires 1 <= d;
    requires bound < 0;
    requires bound * d < n;
    ensures bound < truncating_quotient(n, d) by {
        have bound * d <= n by { deduce(bound * d < n); }
        apply(integer::positive_divisor_quotient_lower(n, d, bound));
        if bound < truncating_quotient(n, d) {
            close();
        } else {
            have truncating_quotient(n, d) == bound by { deduce(
                bound <= truncating_quotient(n, d), not (bound < truncating_quotient(n, d))
            ); }
            if n <= 0 {
                have 0 < d by { deduce(1 <= d); }
                apply(integer::nonpositive_dividend_remainder(n, d));
                apply(integer::truncation_identity(n, d));
                have n == bound * d + truncating_remainder(n, d) by {
                    rewrite(bound, truncating_quotient(n, d));
                    close();
                }
                have not (bound * d < n) by { deduce(
                    n == bound * d + truncating_remainder(n, d), truncating_remainder(n, d) <= 0
                ); }
                close();
            } else {
                have 0 <= n by { deduce(not (n <= 0)); }
                have 0 * d <= n by { deduce(0 <= n); }
                apply(integer::positive_divisor_quotient_lower(n, d, 0));
                have not (bound < 0) by { deduce(
                    0 <= truncating_quotient(n, d), truncating_quotient(n, d) == bound
                ); }
                close();
            }
        }
    }
}
```

### `integer::positive_divisor_quotient_strict_upper`

```click
theorem positive_divisor_quotient_strict_upper(n: Integer, d: Integer, bound: Integer) {
    requires d != 0;
    requires 1 <= d;
    requires 0 < bound;
    requires n < bound * d;
    ensures truncating_quotient(n, d) < bound by {
        have n <= bound * d by { deduce(n < bound * d); }
        apply(integer::positive_divisor_quotient_upper(n, d, bound));
        if truncating_quotient(n, d) < bound {
            close();
        } else {
            have truncating_quotient(n, d) == bound by { deduce(
                truncating_quotient(n, d) <= bound, not (truncating_quotient(n, d) < bound)
            ); }
            if 0 <= n {
                have 0 < d by { deduce(1 <= d); }
                apply(integer::nonnegative_dividend_remainder(n, d));
                apply(integer::truncation_identity(n, d));
                have n == bound * d + truncating_remainder(n, d) by {
                    rewrite(bound, truncating_quotient(n, d));
                    close();
                }
                have not (n < bound * d) by { deduce(
                    n == bound * d + truncating_remainder(n, d), 0 <= truncating_remainder(n, d)
                ); }
                close();
            } else {
                have n <= 0 by { deduce(not (0 <= n)); }
                have n <= 0 * d by { deduce(n <= 0); }
                apply(integer::positive_divisor_quotient_upper(n, d, 0));
                have not (0 < bound) by { deduce(
                    truncating_quotient(n, d) <= 0, truncating_quotient(n, d) == bound
                ); }
                close();
            }
        }
    }
}
```

### `integer::lower_correction_bound`

```click
theorem lower_correction_bound(n: Integer, d: Integer, q: Integer, r: Integer, lower: Integer) {
    requires lower <= q;
    requires lower * d <= n;
    requires n == q * d + r;
    requires r < 0;
    ensures lower + 1 <= q by {
        if lower + 1 <= q {
            close();
        } else {
            have q == lower by { deduce(lower <= q, not (lower + 1 <= q)); }
            have n == lower * d + r by {
                rewrite(lower, q);
                close();
            }
            have not (r < 0) by { deduce(lower * d <= n, n == lower * d + r); }
            close();
        }
    }
}
```


### `integer::upper_correction_bound`

```click
theorem upper_correction_bound(n: Integer, d: Integer, q: Integer, r: Integer, upper: Integer) {
    requires q <= upper;
    requires n <= upper * d;
    requires n == q * d + r;
    requires 0 < r;
    ensures q <= upper + -1 by {
        if q <= upper + -1 {
            close();
        } else {
            have q == upper by { deduce(q <= upper, not (q <= upper + -1)); }
            have n == upper * d + r by {
                rewrite(upper, q);
                close();
            }
            have not (0 < r) by { deduce(n <= upper * d, n == upper * d + r); }
            close();
        }
    }
}
```

### `integer::multiply_order_nonnegative`

```click
axiom multiply_order_nonnegative(a: Integer, b: Integer, factor: Integer) {
    requires a <= b;
    requires 0 <= factor;
    ensures a * factor <= b * factor;
}
```

### `integer::multiply_order_nonpositive`

```click
theorem multiply_order_nonpositive(a: Integer, b: Integer, factor: Integer) {
    requires a <= b;
    requires factor <= 0;
    ensures b * factor <= a * factor by {
        have 0 <= -factor by {
            have factor + -factor <= 0 + -factor by {
                apply(integer::add_le(factor, 0, -factor, -factor));
                close();
            }
            have 0 == factor + -factor by { close(); }
            have -factor == 0 + -factor by { close(); }
            rewrite(0, factor + -factor);
            rewrite(-factor, 0 + -factor);
            close();
        }
        have a * -factor <= b * -factor by {
            apply(integer::multiply_order_nonnegative(a, b, -factor));
            close();
        }
        have -(b * -factor) <= -(a * -factor) by {
            apply(integer::negate_order(a * -factor, b * -factor));
            close();
        }
        have b * -factor == -(b * factor) by { apply(integer::multiply_negate(b, factor)); close(); }
        have a * -factor == -(a * factor) by { apply(integer::multiply_negate(a, factor)); close(); }
        have b * factor == -(-(b * factor)) by { close(); }
        have a * factor == -(-(a * factor)) by { close(); }
        rewrite(b * factor, -(-(b * factor)));
        rewrite(a * factor, -(-(a * factor)));
        rewrite(-(b * factor), b * -factor);
        rewrite(-(a * factor), a * -factor);
        close();
    }
}
```

### `integer::multiply_commutative`

```click
axiom multiply_commutative(a: Integer, b: Integer) {
    ensures a * b == b * a;
}
```

### `integer::multiply_negate`

```click
axiom multiply_negate(a: Integer, b: Integer) {
    ensures a * -b == -(a * b);
}
```

### `integer::negate_order`

```click
theorem negate_order(a: Integer, b: Integer) {
    requires a <= b;
    ensures -b <= -a by {
        have a + (-a + -b) <= b + (-a + -b) by {
            apply(integer::add_le(a, b, -a + -b, -a + -b));
            close();
        }
        have -b == a + (-a + -b) by { close(); }
        have -a == b + (-a + -b) by { close(); }
        rewrite(-b, a + (-a + -b));
        rewrite(-a, b + (-a + -b));
        close();
    }
}
```

### `integer::le_trans`

```click
theorem le_trans(a: Integer, b: Integer, c: Integer) {
    requires a <= b;
    requires b <= c;
    ensures a <= c by {
        have a + b <= b + c by {
            apply(integer::add_le(a, b, b, c));
            close();
        }
        have (a + b) + -b <= (b + c) + -b by {
            apply(integer::add_le(a + b, b + c, -b, -b));
            close();
        }
        have a == (a + b) + -b by { close(); }
        have c == (b + c) + -b by { close(); }
        rewrite(a, (a + b) + -b);
        rewrite(c, (b + c) + -b);
        close();
    }
}
```

### `integer::product_lower_bound`

```click
theorem product_lower_bound(x: Integer, y: Integer, lo_x: Integer, hi_x: Integer, lo_y: Integer, hi_y: Integer, bound: Integer) {
    requires lo_x <= x;
    requires x <= hi_x;
    requires lo_y <= y;
    requires y <= hi_y;
    requires bound <= lo_x * lo_y;
    requires bound <= lo_x * hi_y;
    requires bound <= hi_x * lo_y;
    requires bound <= hi_x * hi_y;
    ensures bound <= x * y by {
        have x * y == y * x by { apply(integer::multiply_commutative(x, y)); close(); }
        if 0 <= x {
            have lo_y * x <= y * x by {
                apply(integer::multiply_order_nonnegative(lo_y, y, x));
                close();
            }
            if 0 <= lo_y {
                have lo_x * lo_y <= x * lo_y by {
                    apply(integer::multiply_order_nonnegative(lo_x, x, lo_y));
                    close();
                }
                have x * lo_y == lo_y * x by { apply(integer::multiply_commutative(x, lo_y)); close(); }
                have bound <= lo_y * x by {
                    rewrite(lo_y * x, x * lo_y);
                    apply(integer::le_trans(bound, lo_x * lo_y, x * lo_y));
                    close();
                }
                rewrite(x * y, y * x);
                apply(integer::le_trans(bound, lo_y * x, y * x));
                close();
            } else {
                have lo_y < 0 by { close(); }
                have lo_y <= 0 by {
                    apply(integer::le_of_lt(lo_y, 0));
                    close();
                }
                have hi_x * lo_y <= x * lo_y by {
                    apply(integer::multiply_order_nonpositive(x, hi_x, lo_y));
                    close();
                }
                have x * lo_y == lo_y * x by { apply(integer::multiply_commutative(x, lo_y)); close(); }
                have bound <= lo_y * x by {
                    rewrite(lo_y * x, x * lo_y);
                    apply(integer::le_trans(bound, hi_x * lo_y, x * lo_y));
                    close();
                }
                rewrite(x * y, y * x);
                apply(integer::le_trans(bound, lo_y * x, y * x));
                close();
            }
        } else {
            have x < 0 by { close(); }
                have x <= 0 by {
                    apply(integer::le_of_lt(x, 0));
                    close();
                }
            have hi_y * x <= y * x by {
                apply(integer::multiply_order_nonpositive(y, hi_y, x));
                close();
            }
            if 0 <= hi_y {
                have lo_x * hi_y <= x * hi_y by {
                    apply(integer::multiply_order_nonnegative(lo_x, x, hi_y));
                    close();
                }
                have x * hi_y == hi_y * x by { apply(integer::multiply_commutative(x, hi_y)); close(); }
                have bound <= hi_y * x by {
                    rewrite(hi_y * x, x * hi_y);
                    apply(integer::le_trans(bound, lo_x * hi_y, x * hi_y));
                    close();
                }
                rewrite(x * y, y * x);
                apply(integer::le_trans(bound, hi_y * x, y * x));
                close();
            } else {
                have hi_y < 0 by { close(); }
                have hi_y <= 0 by {
                    apply(integer::le_of_lt(hi_y, 0));
                    close();
                }
                have hi_x * hi_y <= x * hi_y by {
                    apply(integer::multiply_order_nonpositive(x, hi_x, hi_y));
                    close();
                }
                have x * hi_y == hi_y * x by { apply(integer::multiply_commutative(x, hi_y)); close(); }
                have bound <= hi_y * x by {
                    rewrite(hi_y * x, x * hi_y);
                    apply(integer::le_trans(bound, hi_x * hi_y, x * hi_y));
                    close();
                }
                rewrite(x * y, y * x);
                apply(integer::le_trans(bound, hi_y * x, y * x));
                close();
            }
        }
    }
}
```

### `integer::product_upper_bound`

```click
theorem product_upper_bound(x: Integer, y: Integer, lo_x: Integer, hi_x: Integer, lo_y: Integer, hi_y: Integer, bound: Integer) {
    requires lo_x <= x;
    requires x <= hi_x;
    requires lo_y <= y;
    requires y <= hi_y;
    requires lo_x * lo_y <= bound;
    requires lo_x * hi_y <= bound;
    requires hi_x * lo_y <= bound;
    requires hi_x * hi_y <= bound;
    ensures x * y <= bound by {
        have x * y == y * x by { apply(integer::multiply_commutative(x, y)); close(); }
        if 0 <= x {
            have y * x <= hi_y * x by {
                apply(integer::multiply_order_nonnegative(y, hi_y, x));
                close();
            }
            if 0 <= hi_y {
                have x * hi_y <= hi_x * hi_y by {
                    apply(integer::multiply_order_nonnegative(x, hi_x, hi_y));
                    close();
                }
                have x * hi_y == hi_y * x by { apply(integer::multiply_commutative(x, hi_y)); close(); }
                have hi_y * x <= bound by {
                    rewrite(hi_y * x, x * hi_y);
                    apply(integer::le_trans(x * hi_y, hi_x * hi_y, bound));
                    close();
                }
                rewrite(x * y, y * x);
                apply(integer::le_trans(y * x, hi_y * x, bound));
                close();
            } else {
                have hi_y < 0 by { close(); }
                have hi_y <= 0 by {
                    apply(integer::le_of_lt(hi_y, 0));
                    close();
                }
                have x * hi_y <= lo_x * hi_y by {
                    apply(integer::multiply_order_nonpositive(lo_x, x, hi_y));
                    close();
                }
                have x * hi_y == hi_y * x by { apply(integer::multiply_commutative(x, hi_y)); close(); }
                have hi_y * x <= bound by {
                    rewrite(hi_y * x, x * hi_y);
                    apply(integer::le_trans(x * hi_y, lo_x * hi_y, bound));
                    close();
                }
                rewrite(x * y, y * x);
                apply(integer::le_trans(y * x, hi_y * x, bound));
                close();
            }
        } else {
            have x < 0 by { close(); }
                have x <= 0 by {
                    apply(integer::le_of_lt(x, 0));
                    close();
                }
            have y * x <= lo_y * x by {
                apply(integer::multiply_order_nonpositive(lo_y, y, x));
                close();
            }
            if 0 <= lo_y {
                have x * lo_y <= hi_x * lo_y by {
                    apply(integer::multiply_order_nonnegative(x, hi_x, lo_y));
                    close();
                }
                have x * lo_y == lo_y * x by { apply(integer::multiply_commutative(x, lo_y)); close(); }
                have lo_y * x <= bound by {
                    rewrite(lo_y * x, x * lo_y);
                    apply(integer::le_trans(x * lo_y, hi_x * lo_y, bound));
                    close();
                }
                rewrite(x * y, y * x);
                apply(integer::le_trans(y * x, lo_y * x, bound));
                close();
            } else {
                have lo_y < 0 by { close(); }
                have lo_y <= 0 by {
                    apply(integer::le_of_lt(lo_y, 0));
                    close();
                }
                have x * lo_y <= lo_x * lo_y by {
                    apply(integer::multiply_order_nonpositive(lo_x, x, lo_y));
                    close();
                }
                have x * lo_y == lo_y * x by { apply(integer::multiply_commutative(x, lo_y)); close(); }
                have lo_y * x <= bound by {
                    rewrite(lo_y * x, x * lo_y);
                    apply(integer::le_trans(x * lo_y, lo_x * lo_y, bound));
                    close();
                }
                rewrite(x * y, y * x);
                apply(integer::le_trans(y * x, lo_y * x, bound));
                close();
            }
        }
    }
}
```

### `integer::int32_nonneg_of_pos`

```click
theorem int32_nonneg_of_pos(value: int32) {
    requires 0 < value;

    ensures 0 <= value by {
        apply(integer::le_of_lt(0, to_integer(value)));
        close();
    }
}
```

**Meaning:** Given its listed requirements, proves `0 <= value`.

**Kind:** theorem. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate.

### `integer::add_right_order`

```click
theorem add_right_order(a: Integer, b: Integer, c: Integer) {
    requires a <= b;
    ensures a + c <= b + c by {
        apply(integer::add_le(a, b, c, c));
        close();
    }
}
```

### `integer::int32_le_of_lt`

```click
theorem int32_le_of_lt(first: int32, last: int32) {
    requires first < last;
    ensures first <= last by {
        apply(integer::le_of_lt(to_integer(first), to_integer(last)));
        close();
    }
}
```

### `integer::int32_lt_of_lt_of_le`

```click
theorem int32_lt_of_lt_of_le(first: int32, middle: int32, last: int32) {
    requires first < middle;
    requires middle <= last;
    ensures first < last by {
        have to_integer(first) + 1 <= to_integer(middle) by {
            apply(integer::add_one_le_of_lt(to_integer(first), to_integer(middle)));
            close();
        }
        have to_integer(first) + 1 <= to_integer(last) by {
            apply(integer::le_trans(to_integer(first) + 1, to_integer(middle), to_integer(last)));
            close();
        }
        apply(integer::lt_of_add_one_le(to_integer(first), to_integer(last)));
        close();
    }
}
```

### `integer::int32_lt_of_le_of_lt`

```click
theorem int32_lt_of_le_of_lt(first: int32, middle: int32, last: int32) {
    requires first <= middle;
    requires middle < last;

    ensures first < last by {
        have (to_integer(first) + 1) <= (to_integer(middle) + 1) by {
            apply(integer::add_right_order(to_integer(first), to_integer(middle), 1));
            close();
        }
        have (to_integer(middle) + 1) <= to_integer(last) by {
            apply(integer::add_one_le_of_lt(to_integer(middle), to_integer(last)));
            close();
        }
        have (to_integer(first) + 1) <= to_integer(last) by {
            apply(integer::le_trans(to_integer(first) + 1, to_integer(middle) + 1, to_integer(last)));
            close();
        }
        apply(integer::lt_of_add_one_le(to_integer(first), to_integer(last)));
        close();
    }
}
```

**Meaning:** Given its listed requirements, proves `first < last`.

**Kind:** theorem. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate.

### `integer::int32_le_trans`

```click
theorem int32_le_trans(first: int32, middle: int32, last: int32) {
    requires first <= middle;
    requires middle <= last;

    ensures first <= last by {
        apply(integer::le_trans(to_integer(first), to_integer(middle), to_integer(last)));
        close();
    }
}
```

**Meaning:** Given its listed requirements, proves `first <= last`.

**Kind:** theorem. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate.

### `integer::uint64_lt_of_lt_of_le`

```click
theorem uint64_lt_of_lt_of_le(first: uint64, middle: uint64, last: uint64) {
    requires first < middle;
    requires middle <= last;

    ensures first < last by {
        have (to_integer(first) + 1) <= to_integer(middle) by {
            apply(integer::add_one_le_of_lt(to_integer(first), to_integer(middle)));
        }
        have (to_integer(first) + 1) <= to_integer(last) by {
            apply(integer::le_trans(to_integer(first) + 1, to_integer(middle), to_integer(last)));
        }
        apply(integer::lt_of_add_one_le(to_integer(first), to_integer(last)));
        close();
    }
}
```

Transitivity of unsigned 64-bit order: `first < middle` and `middle <= last` give `first < last`.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md).

### `integer::uint64_le_trans`

```click
theorem uint64_le_trans(first: uint64, middle: uint64, last: uint64) {
    requires first <= middle;
    requires middle <= last;

    ensures first <= last by {
        apply(integer::le_trans(to_integer(first), to_integer(middle), to_integer(last)));
        close();
    }
}
```

Transitivity of unsigned 64-bit order: `first <= middle` and `middle <= last` give `first <= last`.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md).

### `integer::subtract_right_order`

```click
theorem subtract_right_order(a: Integer, b: Integer, c: Integer) {
    requires a <= b;
    ensures a - c <= b - c by {
        have a + -c <= b + -c by {
            apply(integer::add_right_order(a, b, -c));
            close();
        }
        have a - c == a + -c by {
            close();
        }
        have b - c == b + -c by {
            close();
        }
        apply(integer::le_substitute(a + -c, b + -c, a - c, b - c));
        close();
    }
}
```

### `integer::le_sub_one_of_lt`

```click
theorem le_sub_one_of_lt(a: Integer, b: Integer) {
    requires a < b;
    ensures a <= b - 1 by {
        have a + 1 <= b by {
            apply(integer::add_one_le_of_lt(a, b));
        }
        have (a + 1) - 1 <= b - 1 by {
            apply(integer::subtract_right_order(a + 1, b, 1));
        }
        have a == (a + 1) - 1 by { close(); }
        rewrite(a, (a + 1) - 1);
        close();
    }
}
```

### `integer::subtract_left_order`

```click
theorem subtract_left_order(a: Integer, b: Integer, c: Integer) {
    requires a <= b;
    ensures c - b <= c - a by {
        have -b <= -a by {
            apply(integer::negate_order(a, b));
            close();
        }
        have -b + c <= -a + c by {
            apply(integer::add_right_order(-b, -a, c));
            close();
        }
        have c - b == -b + c by {
            close();
        }
        have c - a == -a + c by {
            close();
        }
        apply(integer::le_substitute(-b + c, -a + c, c - b, c - a));
        close();
    }
}
```

### `integer::int32_sub_one_nonneg_of_pos`

```click
theorem int32_sub_one_nonneg_of_pos(value: int32) {
    requires 0 < value;

    ensures 0 <= to_integer(value - 1) by {
        have 0 <= to_integer(value) - 1 by {
            apply(integer::le_sub_one_of_lt(0, to_integer(value)));
        }
        have -2147483648 <= to_integer(value) - 1 by {
            apply(integer::le_trans(-2147483648, 0, to_integer(value) - 1));
        }
        have to_integer(value) - 1 <= to_integer(value) by close();
        have to_integer(value) <= 2147483647 by close();
        have to_integer(value) - 1 <= 2147483647 by {
            apply(integer::le_trans(to_integer(value) - 1, to_integer(value), 2147483647));
        }
        have defined(value - 1) by close();
        apply(integer::int32_subtract_to_integer(value, 1));
        close();
    }
}
```

**Meaning:** Given its listed requirements, proves `0 <= to_integer(value - 1)`.

**Kind:** theorem. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate.

### `integer::int32_sub_one_lt_of_pos`

```click
theorem int32_sub_one_lt_of_pos(value: int32) {
    requires 0 < value;

    ensures to_integer(value - 1) < to_integer(value) by {
        have 0 <= to_integer(value) - 1 by {
            apply(integer::le_sub_one_of_lt(0, to_integer(value)));
        }
        have -2147483648 <= to_integer(value) - 1 by {
            apply(integer::le_trans(-2147483648, 0, to_integer(value) - 1));
        }
        have to_integer(value) - 1 <= to_integer(value) by close();
        have to_integer(value) <= 2147483647 by close();
        have to_integer(value) - 1 <= 2147483647 by {
            apply(integer::le_trans(to_integer(value) - 1, to_integer(value), 2147483647));
        }
        have defined(value - 1) by close();
        apply(integer::int32_subtract_to_integer(value, 1));
        have to_integer(value) - 1 < to_integer(value) by close();
        close();
    }
}
```

**Meaning:** Given its listed requirements, proves `to_integer(value - 1) < to_integer(value)`.

**Kind:** theorem. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate.

### `integer::int32_sub_one_le_of_nonneg_of_le`

```click
theorem int32_sub_one_le_of_nonneg_of_le(value: int32, bound: int32) {
    requires 0 <= value;
    requires value <= bound;

    ensures to_integer(value - 1) <= to_integer(bound) by {
        have 0 - 1 <= to_integer(value) - 1 by {
            apply(integer::subtract_right_order(0, to_integer(value), 1));
            close();
        }
        have -2147483648 <= to_integer(value) - 1 by {
            apply(integer::le_trans(-2147483648, 0 - 1, to_integer(value) - 1));
            close();
        }
        have to_integer(value) - 1 <= to_integer(value) by close();
        have to_integer(value) <= 2147483647 by close();
        have to_integer(value) - 1 <= 2147483647 by {
            apply(integer::le_trans(to_integer(value) - 1, to_integer(value), 2147483647));
            close();
        }
        have defined(value - 1) by close();
        apply(integer::int32_subtract_to_integer(value, 1));
        apply(integer::le_trans(to_integer(value) - 1, to_integer(value), to_integer(bound)));
        close();
    }
}
```

**Meaning:** Given its listed requirements, proves `to_integer(value - 1) <= to_integer(bound)`.

**Kind:** theorem. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate.

### `integer::int32_sub_defined_of_nonneg_of_le`

```click
theorem int32_sub_defined_of_nonneg_of_le(value: int32, amount: int32) {
    requires 0 <= amount;
    requires amount <= value;

    ensures defined(value - amount) by {
        have to_integer(amount) - to_integer(amount) <= to_integer(value) - to_integer(amount) by {
            apply(integer::subtract_right_order(to_integer(amount), to_integer(value), to_integer(amount)));
        }
        have 0 <= to_integer(value) - to_integer(amount) by {
            have 0 == to_integer(amount) - to_integer(amount) by close();
            rewrite(0, to_integer(amount) - to_integer(amount));
            close();
        }
        have -2147483648 <= to_integer(value) - to_integer(amount) by {
            apply(integer::le_trans(-2147483648, 0, to_integer(value) - to_integer(amount)));
        }
        have to_integer(value) - to_integer(amount) <= to_integer(value) - 0 by {
            apply(integer::subtract_left_order(0, to_integer(amount), to_integer(value)));
        }
        have to_integer(value) - 0 <= 2147483647 by {
            have to_integer(value) - 0 == to_integer(value) by close();
            rewrite(to_integer(value) - 0, to_integer(value));
            close();
        }
        have to_integer(value) - to_integer(amount) <= 2147483647 by {
            apply(integer::le_trans(to_integer(value) - to_integer(amount), to_integer(value) - 0, 2147483647));
        }
        close();
    }
}
```

**Meaning:** Given its listed requirements, proves `defined(value - amount)`.

**Kind:** theorem. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate.

### `integer::int32_add_defined_of_nonneg_of_le_max_sub`

```click
theorem int32_add_defined_of_nonneg_of_le_max_sub(value: int32, amount: int32) {
    requires 0 <= amount;
    requires to_integer(value) <= to_integer(2147483647 - amount);

    ensures defined(value + amount) by {
        have to_integer(amount) <= 2147483647 by close();
        have amount <= 2147483647 by close();
        have defined(2147483647 - amount) by {
            apply(integer::int32_sub_defined_of_nonneg_of_le(2147483647, amount));
        }
        apply(integer::int32_subtract_to_integer(2147483647, amount));
        have to_integer(value) <= 2147483647 - to_integer(amount) by {
            rewrite(2147483647 - to_integer(amount), to_integer(2147483647 - amount));
            close();
        }
        have to_integer(value) + to_integer(amount) <= (2147483647 - to_integer(amount)) + to_integer(amount) by {
            apply(integer::add_right_order(to_integer(value), 2147483647 - to_integer(amount), to_integer(amount)));
        }
        have to_integer(value) + to_integer(amount) <= 2147483647 by {
            have 2147483647 == (2147483647 - to_integer(amount)) + to_integer(amount) by close();
            rewrite(2147483647, (2147483647 - to_integer(amount)) + to_integer(amount));
            close();
        }
        have -2147483648 <= to_integer(value) by close();
        have -2147483648 + 0 <= to_integer(value) + to_integer(amount) by {
            apply(integer::add_le(-2147483648, to_integer(value), 0, to_integer(amount)));
        }
        have -2147483648 <= to_integer(value) + to_integer(amount) by {
            have -2147483648 == -2147483648 + 0 by close();
            rewrite(-2147483648, -2147483648 + 0);
            close();
        }
        close();
    }
}
```

**Meaning:** Given its listed requirements, proves `defined(value + amount)`.

**Kind:** theorem. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate.

### `integer::uint32_sub_one_lt_of_pos`

```click
theorem uint32_sub_one_lt_of_pos(value: uint32) {
    requires 0u32 < value;

    ensures to_integer(value - 1u32) < to_integer(value) by {
        have to_integer(0u32) < to_integer(value) by close();
        apply(integer::add_one_le_of_lt(0, to_integer(value)));
        have to_integer(1u32) <= to_integer(value) by close();
        have 1u32 <= value by close();
        apply(integer::uint32_subtract_to_integer(value, 1u32));
        have to_integer(value) - 1 < to_integer(value) by close();
        rewrite(to_integer(value - 1u32), to_integer(value) - to_integer(1u32));
        close();
    }
}
```

**Meaning:** Given its listed requirements, proves `to_integer(value - 1u32) < to_integer(value)`.

**Kind:** theorem. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate.

### `integer::uint32_add_one_le_of_lt`

```click
theorem uint32_add_one_le_of_lt(value: uint32, upper: uint32) {
    requires value < upper;

    ensures to_integer(value + 1u32) <= to_integer(upper) by {
        have to_integer(value) + 1 <= to_integer(upper) by {
            apply(integer::add_one_le_of_lt(to_integer(value), to_integer(upper)));
        }
        have to_integer(upper) <= 4294967295 by close();
        have to_integer(value) + 1 <= 4294967295 by {
            apply(integer::le_trans(to_integer(value) + 1, to_integer(upper), 4294967295));
        }
        have to_integer(value) + to_integer(1u32) <= 4294967295 by close();
        apply(integer::uint32_add_to_integer(value, 1u32));
        rewrite(to_integer(value + 1u32), to_integer(value) + to_integer(1u32));
        close();
    }
}
```

**Meaning:** Given its listed requirements, proves `to_integer(value + 1u32) <= to_integer(upper)`.

**Kind:** theorem. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate.

### `integer::uint32_sub_pos_of_lt`

```click
theorem uint32_sub_pos_of_lt(value: uint32, upper: uint32) {
    requires value < upper;

    ensures 0 < to_integer(upper - value) by {
        have to_integer(value) + 1 <= to_integer(upper) by {
            apply(integer::add_one_le_of_lt(to_integer(value), to_integer(upper)));
        }
        have (to_integer(value) + 1) - to_integer(value) <= to_integer(upper) - to_integer(value) by {
            apply(integer::subtract_right_order(to_integer(value) + 1, to_integer(upper), to_integer(value)));
        }
        have 0 + 1 <= to_integer(upper) - to_integer(value) by {
            have 0 + 1 == (to_integer(value) + 1) - to_integer(value) by close();
            rewrite(0 + 1, (to_integer(value) + 1) - to_integer(value));
            close();
        }
        apply(integer::lt_of_add_one_le(0, to_integer(upper) - to_integer(value)));
        have to_integer(value) <= to_integer(upper) by {
            apply(integer::le_of_lt(to_integer(value), to_integer(upper)));
        }
        have value <= upper by close();
        apply(integer::uint32_subtract_to_integer(upper, value));
        rewrite(to_integer(upper - value), to_integer(upper) - to_integer(value));
        close();
    }
}
```

**Meaning:** Given its listed requirements, proves `0 < to_integer(upper - value)`.

**Kind:** theorem. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate.

### `integer::subtract_le`

```click
theorem subtract_le(a: Integer, b: Integer, c: Integer, d: Integer) {
    requires a <= b;
    requires d <= c;
    ensures a - c <= b - d by {
        have a - c <= b - c by {
            apply(integer::subtract_right_order(a, b, c));
        }
        have b - c <= b - d by {
            apply(integer::subtract_left_order(d, c, b));
        }
        apply(integer::le_trans(a - c, b - c, b - d));
    }
}
```

### `integer::negate_multiply`

```click
theorem negate_multiply(a: Integer, b: Integer) {
    ensures -a * b == -(a * b) by {
        have b * -a == -(b * a) by {
            apply(integer::multiply_negate(b, a));
            close();
        }
        have -a * b == b * -a by {
            apply(integer::multiply_commutative(-a, b));
            close();
        }
        have a * b == b * a by {
            apply(integer::multiply_commutative(a, b));
            close();
        }
        rewrite(-a * b, b * -a);
        rewrite(a * b, b * a);
        close();
    }
}
```

### `integer::equal_negate`

```click
theorem equal_negate(a: Integer, b: Integer) {
    requires a == b;
    ensures -a == -b by {
        rewrite(a, b);
        close();
    }
}
```

### `integer::sum_commute`

```click
theorem sum_commute(a: Integer, b: Integer, c: Integer) {
    requires a == b + c;
    ensures a == c + b by {
        have c + b == b + c by {
            close();
        }
        rewrite(c + b, b + c);
        close();
    }
}
```

### `integer::sum_difference`

```click
theorem sum_difference(a: Integer, b: Integer, c: Integer) {
    requires a == b + c;
    ensures a + -c == b by {
        have a + -c == (b + c) + -c by {
            apply(integer::equal_add(a, b + c, -c, -c));
            close();
        }
        have b == (b + c) + -c by {
            close();
        }
        rewrite(b, (b + c) + -c);
        close();
    }
    ensures -b == -a + c by {
        have a + -c == b by {
            have a + -c == (b + c) + -c by {
                apply(integer::equal_add(a, b + c, -c, -c));
                close();
            }
            have b == (b + c) + -c by {
                close();
            }
            rewrite(b, (b + c) + -c);
            close();
        }
        have -(a + -c) == -b by {
            apply(integer::equal_negate(a + -c, b));
            close();
        }
        have -a + c == -(a + -c) by {
            close();
        }
        rewrite(-a + c, -(a + -c));
        close();
    }
}
```

### `integer::positive_divisor_quotient_upper_rounded`

```click
theorem positive_divisor_quotient_upper_rounded(n: Integer, d: Integer, bound: Integer) {
    requires d != 0;
    requires 1 <= d;
    requires 0 <= n;
    requires n <= (bound * d) + (d - 1);
    ensures truncating_quotient(n, d) <= bound by {
        have n == (truncating_quotient(n, d) * d) + truncating_remainder(n, d) by {
            apply(integer::truncation_identity(n, d));
            close();
        }
        have n + -(truncating_remainder(n, d)) == (truncating_quotient(n, d) * d) by {
            apply(integer::sum_difference(n, (truncating_quotient(n, d) * d), truncating_remainder(n, d)));
            close();
        }
        have -(truncating_quotient(n, d) * d) == -n + truncating_remainder(n, d) by {
            apply(integer::sum_difference(n, (truncating_quotient(n, d) * d), truncating_remainder(n, d)));
            close();
        }
        have n == truncating_remainder(n, d) + (truncating_quotient(n, d) * d) by {
            apply(integer::sum_commute(n, (truncating_quotient(n, d) * d), truncating_remainder(n, d)));
            close();
        }
        have 0 <= truncating_remainder(n, d) by {
            apply(integer::nonnegative_dividend_remainder(n, d));
            close();
        }
        have 0 + (truncating_quotient(n, d) * d) <= truncating_remainder(n, d) + (truncating_quotient(n, d) * d) by {
            apply(integer::add_le(0, truncating_remainder(n, d), (truncating_quotient(n, d) * d), (truncating_quotient(n, d) * d)));
            close();
        }
        have (truncating_quotient(n, d) * d) <= n by {
            have (truncating_quotient(n, d) * d) == 0 + (truncating_quotient(n, d) * d) by {
                close();
            }
            have n == truncating_remainder(n, d) + (truncating_quotient(n, d) * d) by {
                close();
            }
            apply(integer::le_substitute(0 + (truncating_quotient(n, d) * d), truncating_remainder(n, d) + (truncating_quotient(n, d) * d), (truncating_quotient(n, d) * d), n));
            close();
        }
        have (truncating_quotient(n, d) * d) <= (bound * d) + (d - 1) by {
            apply(integer::le_trans((truncating_quotient(n, d) * d), n, (bound * d) + (d - 1)));
            close();
        }
        have 0 < d by {
            have 0 + 1 <= d by {
                close();
            }
            apply(integer::lt_of_add_one_le(0, d));
            close();
        }
        have (d - 1) < d by {
            close();
        }
        apply(integer::round_down_le(truncating_quotient(n, d), bound, d, (d - 1)));
        close();
    }
}
```

### `integer::positive_divisor_quotient_lower_rounded`

```click
theorem positive_divisor_quotient_lower_rounded(n: Integer, d: Integer, bound: Integer) {
    requires d != 0;
    requires 1 <= d;
    requires n <= 0;
    requires (bound * d) - (d - 1) <= n;
    ensures bound <= truncating_quotient(n, d) by {
        have n == (truncating_quotient(n, d) * d) + truncating_remainder(n, d) by {
            apply(integer::truncation_identity(n, d));
            close();
        }
        have n + -(truncating_remainder(n, d)) == (truncating_quotient(n, d) * d) by {
            apply(integer::sum_difference(n, (truncating_quotient(n, d) * d), truncating_remainder(n, d)));
            close();
        }
        have -(truncating_quotient(n, d) * d) == -n + truncating_remainder(n, d) by {
            apply(integer::sum_difference(n, (truncating_quotient(n, d) * d), truncating_remainder(n, d)));
            close();
        }
        have n == truncating_remainder(n, d) + (truncating_quotient(n, d) * d) by {
            apply(integer::sum_commute(n, (truncating_quotient(n, d) * d), truncating_remainder(n, d)));
            close();
        }
        have truncating_remainder(n, d) <= 0 by {
            apply(integer::nonpositive_dividend_remainder(n, d));
            close();
        }
        have truncating_remainder(n, d) + (truncating_quotient(n, d) * d) <= 0 + (truncating_quotient(n, d) * d) by {
            apply(integer::add_le(truncating_remainder(n, d), 0, (truncating_quotient(n, d) * d), (truncating_quotient(n, d) * d)));
            close();
        }
        have n <= (truncating_quotient(n, d) * d) by {
            have n == truncating_remainder(n, d) + (truncating_quotient(n, d) * d) by {
                close();
            }
            have (truncating_quotient(n, d) * d) == 0 + (truncating_quotient(n, d) * d) by {
                close();
            }
            apply(integer::le_substitute(truncating_remainder(n, d) + (truncating_quotient(n, d) * d), 0 + (truncating_quotient(n, d) * d), n, (truncating_quotient(n, d) * d)));
            close();
        }
        have (bound * d) - (d - 1) <= (truncating_quotient(n, d) * d) by {
            apply(integer::le_trans((bound * d) - (d - 1), n, (truncating_quotient(n, d) * d)));
            close();
        }
        have -(truncating_quotient(n, d) * d) <= -((bound * d) - (d - 1)) by {
            apply(integer::negate_order((bound * d) - (d - 1), (truncating_quotient(n, d) * d)));
            close();
        }
        have -(truncating_quotient(n, d)) * d == -(truncating_quotient(n, d) * d) by {
            apply(integer::negate_multiply(truncating_quotient(n, d), d));
            close();
        }
        have -bound * d == -(bound * d) by {
            apply(integer::negate_multiply(bound, d));
            close();
        }
        have -(truncating_quotient(n, d)) * d <= -bound * d + (d - 1) by {
            have -(truncating_quotient(n, d)) * d == -(truncating_quotient(n, d) * d) by {
                rewrite(-(truncating_quotient(n, d)) * d, -(truncating_quotient(n, d) * d));
                close();
            }
            have -bound * d + (d - 1) == -((bound * d) - (d - 1)) by {
                rewrite(-bound * d, -(bound * d));
                close();
            }
            apply(integer::le_substitute(-(truncating_quotient(n, d) * d), -((bound * d) - (d - 1)), -(truncating_quotient(n, d)) * d, -bound * d + (d - 1)));
            close();
        }
        have 0 < d by {
            have 0 + 1 <= d by {
                close();
            }
            apply(integer::lt_of_add_one_le(0, d));
            close();
        }
        have (d - 1) < d by {
            close();
        }
        have -(truncating_quotient(n, d)) <= -bound by {
            apply(integer::round_down_le(-(truncating_quotient(n, d)), -bound, d, (d - 1)));
            close();
        }
        have -(-bound) <= -(-(truncating_quotient(n, d))) by {
            apply(integer::negate_order(-(truncating_quotient(n, d)), -bound));
            close();
        }
        have bound == -(-bound) by {
            close();
        }
        have truncating_quotient(n, d) == -(-(truncating_quotient(n, d))) by {
            close();
        }
        apply(integer::le_substitute(-(-bound), -(-(truncating_quotient(n, d))), bound, truncating_quotient(n, d)));
        close();
    }
}
```

### `integer::nonnegative_dividend_remainder_upper`

```click
theorem nonnegative_dividend_remainder_upper(n: Integer, d: Integer) {
    requires d != 0;
    requires 1 <= d;
    requires 0 <= n;
    ensures truncating_remainder(n, d) <= n by {
        have 0 < d by {
            have 0 + 1 <= d by {
                close();
            }
            apply(integer::lt_of_add_one_le(0, d));
            close();
        }
        have 0 <= d by {
            apply(integer::le_of_lt(0, d));
            close();
        }
        have n == (truncating_quotient(n, d) * d) + truncating_remainder(n, d) by {
            apply(integer::truncation_identity(n, d));
            close();
        }
        have n + -(truncating_remainder(n, d)) == (truncating_quotient(n, d) * d) by {
            apply(integer::sum_difference(n, (truncating_quotient(n, d) * d), truncating_remainder(n, d)));
            close();
        }
        have -(truncating_quotient(n, d) * d) == -n + truncating_remainder(n, d) by {
            apply(integer::sum_difference(n, (truncating_quotient(n, d) * d), truncating_remainder(n, d)));
            close();
        }
        have n == truncating_remainder(n, d) + (truncating_quotient(n, d) * d) by {
            apply(integer::sum_commute(n, (truncating_quotient(n, d) * d), truncating_remainder(n, d)));
            close();
        }
        have 0 * d == 0 by {
            close();
        }
        have 0 * d <= n by {
            rewrite(0 * d, 0);
            close();
        }
        have 0 <= truncating_quotient(n, d) by {
            apply(integer::positive_divisor_quotient_lower(n, d, 0));
            close();
        }
        have 0 * d <= (truncating_quotient(n, d) * d) by {
            apply(integer::multiply_order_nonnegative(0, truncating_quotient(n, d), d));
            close();
        }
        have 0 <= (truncating_quotient(n, d) * d) by {
            rewrite(0, 0 * d);
            close();
        }
        have 0 + truncating_remainder(n, d) <= (truncating_quotient(n, d) * d) + truncating_remainder(n, d) by {
            apply(integer::add_le(0, (truncating_quotient(n, d) * d), truncating_remainder(n, d), truncating_remainder(n, d)));
            close();
        }
        have truncating_remainder(n, d) == 0 + truncating_remainder(n, d) by {
            close();
        }
        have n == (truncating_quotient(n, d) * d) + truncating_remainder(n, d) by {
            close();
        }
        apply(integer::le_substitute(0 + truncating_remainder(n, d), (truncating_quotient(n, d) * d) + truncating_remainder(n, d), truncating_remainder(n, d), n));
        close();
    }
}
```

### `integer::nonpositive_dividend_remainder_lower`

```click
theorem nonpositive_dividend_remainder_lower(n: Integer, d: Integer) {
    requires d != 0;
    requires 1 <= d;
    requires n <= 0;
    ensures n <= truncating_remainder(n, d) by {
        have 0 < d by {
            have 0 + 1 <= d by {
                close();
            }
            apply(integer::lt_of_add_one_le(0, d));
            close();
        }
        have 0 <= d by {
            apply(integer::le_of_lt(0, d));
            close();
        }
        have n == (truncating_quotient(n, d) * d) + truncating_remainder(n, d) by {
            apply(integer::truncation_identity(n, d));
            close();
        }
        have n + -(truncating_remainder(n, d)) == (truncating_quotient(n, d) * d) by {
            apply(integer::sum_difference(n, (truncating_quotient(n, d) * d), truncating_remainder(n, d)));
            close();
        }
        have -(truncating_quotient(n, d) * d) == -n + truncating_remainder(n, d) by {
            apply(integer::sum_difference(n, (truncating_quotient(n, d) * d), truncating_remainder(n, d)));
            close();
        }
        have n == truncating_remainder(n, d) + (truncating_quotient(n, d) * d) by {
            apply(integer::sum_commute(n, (truncating_quotient(n, d) * d), truncating_remainder(n, d)));
            close();
        }
        have 0 * d == 0 by {
            close();
        }
        have n <= 0 * d by {
            rewrite(0 * d, 0);
            close();
        }
        have truncating_quotient(n, d) <= 0 by {
            apply(integer::positive_divisor_quotient_upper(n, d, 0));
            close();
        }
        have (truncating_quotient(n, d) * d) <= 0 * d by {
            apply(integer::multiply_order_nonnegative(truncating_quotient(n, d), 0, d));
            close();
        }
        have (truncating_quotient(n, d) * d) <= 0 by {
            rewrite(0, 0 * d);
            close();
        }
        have (truncating_quotient(n, d) * d) + truncating_remainder(n, d) <= 0 + truncating_remainder(n, d) by {
            apply(integer::add_le((truncating_quotient(n, d) * d), 0, truncating_remainder(n, d), truncating_remainder(n, d)));
            close();
        }
        have n == (truncating_quotient(n, d) * d) + truncating_remainder(n, d) by {
            close();
        }
        have truncating_remainder(n, d) == 0 + truncating_remainder(n, d) by {
            close();
        }
        apply(integer::le_substitute((truncating_quotient(n, d) * d) + truncating_remainder(n, d), 0 + truncating_remainder(n, d), n, truncating_remainder(n, d)));
        close();
    }
}
```

### `integer::quotient_upper_interval_nonnegative`

```click
theorem quotient_upper_interval_nonnegative(n: Integer, d: Integer, numerator_bound: Integer, endpoint: Integer, bound: Integer) {
    requires d != 0;
    requires 1 <= d;
    requires 0 <= bound;
    requires endpoint <= d;
    requires n <= numerator_bound;
    requires numerator_bound <= bound * endpoint + (endpoint - 1);
    ensures truncating_quotient(n, d) <= bound by {
        have bound * endpoint <= bound * d by {
            have endpoint * bound <= d * bound by {
                apply(integer::multiply_order_nonnegative(endpoint, d, bound));
                close();
            }
            have bound * endpoint == endpoint * bound by {
                apply(integer::multiply_commutative(bound, endpoint));
                close();
            }
            have bound * d == d * bound by {
                apply(integer::multiply_commutative(bound, d));
                close();
            }
            have bound * endpoint == endpoint * bound by {
                rewrite(bound * endpoint, endpoint * bound);
                close();
            }
            have bound * d == d * bound by {
                rewrite(bound * d, d * bound);
                close();
            }
            apply(integer::le_substitute(endpoint * bound, d * bound, bound * endpoint, bound * d));
            close();
        }
        have endpoint - 1 <= d - 1 by {
            apply(integer::subtract_right_order(endpoint, d, 1));
            close();
        }
        have bound * endpoint + (endpoint - 1) <= bound * d + (d - 1) by {
            apply(integer::add_le(bound * endpoint, bound * d, endpoint - 1, d - 1));
            close();
        }
        have numerator_bound <= bound * d + (d - 1) by {
            apply(integer::le_trans(numerator_bound, bound * endpoint + (endpoint - 1), bound * d + (d - 1)));
            close();
        }
        have n <= bound * d + (d - 1) by {
            apply(integer::le_trans(n, numerator_bound, bound * d + (d - 1)));
            close();
        }
        if n <= 0 {
            have 0 * d == 0 by {
                close();
            }
            have n <= 0 * d by {
                rewrite(0 * d, 0);
                close();
            }
            have truncating_quotient(n, d) <= 0 by {
                apply(integer::positive_divisor_quotient_upper(n, d, 0));
                close();
            }
            apply(integer::le_trans(truncating_quotient(n, d), 0, bound));
            close();
        } else {
            have 0 < n by {
                close();
            }
            have 0 <= n by {
                apply(integer::le_of_lt(0, n));
                close();
            }
            apply(integer::positive_divisor_quotient_upper_rounded(n, d, bound));
            close();
        }
    }
}
```

### `integer::quotient_lower_interval_nonpositive`

```click
theorem quotient_lower_interval_nonpositive(n: Integer, d: Integer, numerator_bound: Integer, endpoint: Integer, bound: Integer) {
    requires d != 0;
    requires 1 <= d;
    requires bound <= 0;
    requires endpoint <= d;
    requires numerator_bound <= n;
    requires bound * endpoint - (endpoint - 1) <= numerator_bound;
    ensures bound <= truncating_quotient(n, d) by {
        have bound * d <= bound * endpoint by {
            have d * bound <= endpoint * bound by {
                apply(integer::multiply_order_nonpositive(endpoint, d, bound));
                close();
            }
            have bound * d == d * bound by {
                apply(integer::multiply_commutative(bound, d));
                close();
            }
            have bound * endpoint == endpoint * bound by {
                apply(integer::multiply_commutative(bound, endpoint));
                close();
            }
            have bound * d == d * bound by {
                rewrite(bound * d, d * bound);
                close();
            }
            have bound * endpoint == endpoint * bound by {
                rewrite(bound * endpoint, endpoint * bound);
                close();
            }
            apply(integer::le_substitute(d * bound, endpoint * bound, bound * d, bound * endpoint));
            close();
        }
        have endpoint - 1 <= d - 1 by {
            apply(integer::subtract_right_order(endpoint, d, 1));
            close();
        }
        have -(d - 1) <= -(endpoint - 1) by {
            apply(integer::negate_order(endpoint - 1, d - 1));
            close();
        }
        have bound * d + -(d - 1) <= bound * endpoint + -(endpoint - 1) by {
            apply(integer::add_le(bound * d, bound * endpoint, -(d - 1), -(endpoint - 1)));
            close();
        }
        have bound * d - (d - 1) <= bound * endpoint - (endpoint - 1) by {
            have bound * d - (d - 1) == bound * d + -(d - 1) by {
                close();
            }
            have bound * endpoint - (endpoint - 1) == bound * endpoint + -(endpoint - 1) by {
                close();
            }
            apply(integer::le_substitute(bound * d + -(d - 1), bound * endpoint + -(endpoint - 1), bound * d - (d - 1), bound * endpoint - (endpoint - 1)));
            close();
        }
        have bound * d - (d - 1) <= numerator_bound by {
            apply(integer::le_trans(bound * d - (d - 1), bound * endpoint - (endpoint - 1), numerator_bound));
            close();
        }
        have bound * d - (d - 1) <= n by {
            apply(integer::le_trans(bound * d - (d - 1), numerator_bound, n));
            close();
        }
        if 0 <= n {
            have 0 * d == 0 by {
                close();
            }
            have 0 * d <= n by {
                rewrite(0 * d, 0);
                close();
            }
            have 0 <= truncating_quotient(n, d) by {
                apply(integer::positive_divisor_quotient_lower(n, d, 0));
                close();
            }
            apply(integer::le_trans(bound, 0, truncating_quotient(n, d)));
            close();
        } else {
            have n < 0 by {
                close();
            }
            have n <= 0 by {
                apply(integer::le_of_lt(n, 0));
                close();
            }
            apply(integer::positive_divisor_quotient_lower_rounded(n, d, bound));
            close();
        }
    }
}
```

### `integer::quotient_upper_interval_negative`

```click
theorem quotient_upper_interval_negative(n: Integer, d: Integer, numerator_bound: Integer, endpoint: Integer, bound: Integer) {
    requires d != 0;
    requires 1 <= d;
    requires bound <= 0;
    requires d <= endpoint;
    requires n <= numerator_bound;
    requires numerator_bound <= bound * endpoint;
    ensures truncating_quotient(n, d) <= bound by {
        have bound * endpoint <= bound * d by {
            have endpoint * bound <= d * bound by {
                apply(integer::multiply_order_nonpositive(d, endpoint, bound));
                close();
            }
            have bound * endpoint == endpoint * bound by {
                apply(integer::multiply_commutative(bound, endpoint));
                close();
            }
            have bound * d == d * bound by {
                apply(integer::multiply_commutative(bound, d));
                close();
            }
            have bound * endpoint == endpoint * bound by {
                rewrite(bound * endpoint, endpoint * bound);
                close();
            }
            have bound * d == d * bound by {
                rewrite(bound * d, d * bound);
                close();
            }
            apply(integer::le_substitute(endpoint * bound, d * bound, bound * endpoint, bound * d));
            close();
        }
        have n <= bound * endpoint by {
            apply(integer::le_trans(n, numerator_bound, bound * endpoint));
            close();
        }
        have n <= bound * d by {
            apply(integer::le_trans(n, bound * endpoint, bound * d));
            close();
        }
        apply(integer::positive_divisor_quotient_upper(n, d, bound));
        close();
    }
}
```

### `integer::quotient_lower_interval_positive`

```click
theorem quotient_lower_interval_positive(n: Integer, d: Integer, numerator_bound: Integer, endpoint: Integer, bound: Integer) {
    requires d != 0;
    requires 1 <= d;
    requires 0 <= bound;
    requires d <= endpoint;
    requires numerator_bound <= n;
    requires bound * endpoint <= numerator_bound;
    ensures bound <= truncating_quotient(n, d) by {
        have bound * d <= bound * endpoint by {
            have d * bound <= endpoint * bound by {
                apply(integer::multiply_order_nonnegative(d, endpoint, bound));
                close();
            }
            have bound * d == d * bound by {
                apply(integer::multiply_commutative(bound, d));
                close();
            }
            have bound * endpoint == endpoint * bound by {
                apply(integer::multiply_commutative(bound, endpoint));
                close();
            }
            have bound * d == d * bound by {
                rewrite(bound * d, d * bound);
                close();
            }
            have bound * endpoint == endpoint * bound by {
                rewrite(bound * endpoint, endpoint * bound);
                close();
            }
            apply(integer::le_substitute(d * bound, endpoint * bound, bound * d, bound * endpoint));
            close();
        }
        have bound * d <= numerator_bound by {
            apply(integer::le_trans(bound * d, bound * endpoint, numerator_bound));
            close();
        }
        have bound * d <= n by {
            apply(integer::le_trans(bound * d, numerator_bound, n));
            close();
        }
        apply(integer::positive_divisor_quotient_lower(n, d, bound));
        close();
    }
}
```

### `integer::remainder_lower_from_dividend`

```click
theorem remainder_lower_from_dividend(n: Integer, d: Integer, numerator_bound: Integer, bound: Integer) {
    requires d != 0;
    requires 1 <= d;
    requires numerator_bound <= n;
    requires bound <= numerator_bound;
    requires bound <= 0;
    ensures bound <= truncating_remainder(n, d) by {
        if n <= 0 {
            have n <= truncating_remainder(n, d) by {
                apply(integer::nonpositive_dividend_remainder_lower(n, d));
                close();
            }
            have bound <= n by {
                apply(integer::le_trans(bound, numerator_bound, n));
                close();
            }
            apply(integer::le_trans(bound, n, truncating_remainder(n, d)));
            close();
        } else {
            have 0 < n by {
                close();
            }
            have 0 <= n by {
                apply(integer::le_of_lt(0, n));
                close();
            }
            have 0 <= truncating_remainder(n, d) by {
                apply(integer::nonnegative_dividend_remainder(n, d));
                close();
            }
            apply(integer::le_trans(bound, 0, truncating_remainder(n, d)));
            close();
        }
    }
}
```

### `integer::remainder_lower_from_divisor`

```click
theorem remainder_lower_from_divisor(n: Integer, d: Integer, endpoint: Integer, bound: Integer) {
    requires d != 0;
    requires 1 <= d;
    requires d <= endpoint;
    requires bound <= 1 - endpoint;
    ensures bound <= truncating_remainder(n, d) by {
        have 0 < d by {
            have 0 + 1 <= d by {
                close();
            }
            apply(integer::lt_of_add_one_le(0, d));
            close();
        }
        have 1 - d <= truncating_remainder(n, d) by {
            apply(integer::positive_divisor_remainder_lower(n, d));
            close();
        }
        have 1 - endpoint <= 1 - d by {
            apply(integer::subtract_left_order(d, endpoint, 1));
            close();
        }
        have bound <= 1 - d by {
            apply(integer::le_trans(bound, 1 - endpoint, 1 - d));
            close();
        }
        apply(integer::le_trans(bound, 1 - d, truncating_remainder(n, d)));
        close();
    }
}
```

### `integer::remainder_upper_from_dividend`

```click
theorem remainder_upper_from_dividend(n: Integer, d: Integer, numerator_bound: Integer, bound: Integer) {
    requires d != 0;
    requires 1 <= d;
    requires n <= numerator_bound;
    requires numerator_bound <= bound;
    requires 0 <= bound;
    ensures truncating_remainder(n, d) <= bound by {
        if 0 <= n {
            have truncating_remainder(n, d) <= n by {
                apply(integer::nonnegative_dividend_remainder_upper(n, d));
                close();
            }
            have n <= bound by {
                apply(integer::le_trans(n, numerator_bound, bound));
                close();
            }
            apply(integer::le_trans(truncating_remainder(n, d), n, bound));
            close();
        } else {
            have n < 0 by {
                close();
            }
            have n <= 0 by {
                apply(integer::le_of_lt(n, 0));
                close();
            }
            have truncating_remainder(n, d) <= 0 by {
                apply(integer::nonpositive_dividend_remainder(n, d));
                close();
            }
            apply(integer::le_trans(truncating_remainder(n, d), 0, bound));
            close();
        }
    }
}
```

### `integer::remainder_upper_from_divisor`

```click
theorem remainder_upper_from_divisor(n: Integer, d: Integer, endpoint: Integer, bound: Integer) {
    requires d != 0;
    requires 1 <= d;
    requires d <= endpoint;
    requires endpoint - 1 <= bound;
    ensures truncating_remainder(n, d) <= bound by {
        have 0 < d by {
            have 0 + 1 <= d by {
                close();
            }
            apply(integer::lt_of_add_one_le(0, d));
            close();
        }
        have truncating_remainder(n, d) <= d - 1 by {
            apply(integer::positive_divisor_remainder_upper(n, d));
            close();
        }
        have d - 1 <= endpoint - 1 by {
            apply(integer::subtract_right_order(d, endpoint, 1));
            close();
        }
        have truncating_remainder(n, d) <= endpoint - 1 by {
            apply(integer::le_trans(truncating_remainder(n, d), d - 1, endpoint - 1));
            close();
        }
        apply(integer::le_trans(truncating_remainder(n, d), endpoint - 1, bound));
        close();
    }
}
```

### `integer::small_remainder_interval`

```click
theorem small_remainder_interval(n: Integer, d: Integer, lo_n: Integer, hi_n: Integer, endpoint: Integer) {
    requires d != 0;
    requires 1 <= d;
    requires endpoint <= d;
    requires lo_n <= n;
    requires n <= hi_n;
    requires 1 - endpoint <= lo_n;
    requires hi_n <= endpoint - 1;
    ensures truncating_remainder(n, d) == n by {
        have 0 * endpoint - (endpoint - 1) <= lo_n by {
            have 0 * endpoint - (endpoint - 1) == 1 - endpoint by {
                close();
            }
            rewrite(0 * endpoint - (endpoint - 1), 1 - endpoint);
            close();
        }
        have hi_n <= 0 * endpoint + (endpoint - 1) by {
            have 0 * endpoint + (endpoint - 1) == endpoint - 1 by {
                close();
            }
            rewrite(0 * endpoint + (endpoint - 1), endpoint - 1);
            close();
        }
        have 0 <= truncating_quotient(n, d) by {
            apply(integer::quotient_lower_interval_nonpositive(n, d, lo_n, endpoint, 0));
            close();
        }
        have truncating_quotient(n, d) <= 0 by {
            apply(integer::quotient_upper_interval_nonnegative(n, d, hi_n, endpoint, 0));
            close();
        }
        have truncating_quotient(n, d) == 0 by {
            apply(integer::le_antisymmetric(truncating_quotient(n, d), 0));
            close();
        }
        have n == (truncating_quotient(n, d) * d) + truncating_remainder(n, d) by {
            apply(integer::truncation_identity(n, d));
            close();
        }
        have truncating_remainder(n, d) == (truncating_quotient(n, d) * d) + truncating_remainder(n, d) by {
            rewrite(truncating_quotient(n, d), 0);
            close();
        }
        have (truncating_quotient(n, d) * d) + truncating_remainder(n, d) == n by {
            close();
        }
        apply(integer::equal_substitute((truncating_quotient(n, d) * d) + truncating_remainder(n, d), n, truncating_remainder(n, d), n));
        close();
    }
}
```

### `integer::ne_zero_of_one_le`

```click
theorem ne_zero_of_one_le(d: Integer) {
    requires 1 <= d;
    let one: Integer = 1;
    ensures d != 0 by {
        if d == 0 {
            have one <= 0 by {
                apply(integer::le_substitute(one, d, one, 0));
                close();
            }
            have not (one <= 0) by close();
            close();
        } else { close(); }
    }
}
```

### `integer::ne_zero_of_le_neg_one`

```click
theorem ne_zero_of_le_neg_one(d: Integer) {
    requires d <= -1;
    let zero: Integer = 0;
    ensures d != 0 by {
        if d == 0 {
            have zero <= -1 by {
                apply(integer::le_substitute(d, -1, zero, -1));
                close();
            }
            have not (zero <= -1) by close();
            close();
        } else { close(); }
    }
}
```

### `integer::quotient_negate_divisor`

```click
theorem quotient_negate_divisor(n: Integer, d: Integer) {
    requires d != 0;
    requires -d != 0;
    ensures truncating_quotient(n, d) == -truncating_quotient(n, -d);
}
```

### `integer::remainder_negate_divisor`

```click
theorem remainder_negate_divisor(n: Integer, d: Integer) {
    requires d != 0;
    requires -d != 0;
    ensures truncating_remainder(n, d) == truncating_remainder(n, -d);
}
```

### `integer::scaled_product_bounds`

```click
theorem scaled_product_bounds(value: Integer, amount: Integer, size: Integer, lower: Integer, upper: Integer) {
    requires lower <= value;
    requires value <= upper;
    requires lower <= 0;
    requires 0 <= upper;
    requires 0 <= amount;
    requires amount <= size;
    ensures lower * size <= value * amount by {
        have lower * amount <= value * amount by {
            apply(integer::multiply_order_nonnegative(lower, value, amount));
            close();
        }
        have size * lower <= amount * lower by {
            apply(integer::multiply_order_nonpositive(amount, size, lower));
            close();
        }
        have lower * size == size * lower by { apply(integer::multiply_commutative(lower, size)); close(); }
        have lower * amount == amount * lower by { apply(integer::multiply_commutative(lower, amount)); close(); }
        have lower * size <= lower * amount by {
            rewrite(lower * size, size * lower);
            rewrite(lower * amount, amount * lower);
            close();
        }
        apply(integer::le_trans(lower * size, lower * amount, value * amount));
        close();
    }
    ensures value * amount <= upper * size by {
        have value * amount <= upper * amount by {
            apply(integer::multiply_order_nonnegative(value, upper, amount));
            close();
        }
        have amount * upper <= size * upper by {
            apply(integer::multiply_order_nonnegative(amount, size, upper));
            close();
        }
        have upper * amount == amount * upper by { apply(integer::multiply_commutative(upper, amount)); close(); }
        have upper * size == size * upper by { apply(integer::multiply_commutative(upper, size)); close(); }
        have upper * amount <= upper * size by {
            rewrite(upper * amount, amount * upper);
            rewrite(upper * size, size * upper);
            close();
        }
        apply(integer::le_trans(value * amount, upper * amount, upper * size));
        close();
    }
}
```

### `integer::int32_remainder_to_integer`

```click
theorem int32_remainder_to_integer(left: int32, right: int32) {
    requires defined(left % right);
    requires to_integer(right) != 0;
    ensures to_integer(left % right) == truncating_remainder(to_integer(left), to_integer(right));
}
```

Connects a defined signed machine remainder to mathematical truncation. Native definedness excludes both a zero divisor and `INT32_MIN % -1`; a nonzero mathematical divisor alone does not establish that the C operation is defined.

### `integer::uint32_from_le_bytes`

```click
theorem uint32_from_le_bytes(p: uint32*) {
    requires little_endian();
    views p[0..1];
    requires defined(p[0]);
    ensures p[0] ==
        (((p as (uint8 *))[0] as uint32) |
         ((p as (uint8 *))[1] as uint32) << 8u32 |
         ((p as (uint8 *))[2] as uint32) << 16u32 |
         ((p as (uint8 *))[3] as uint32) << 24u32);
}
```

Relates one readable unsigned 32-bit object to its four character representation
bytes at the same point. `little_endian()` is a built-in target fact;
C proofs receive it only from a little-endian execution environment. Pure
theorems must state it as a premise. The rule does not grant read permission,
initialize memory, or reinterpret pointer representations. Its kernel
constructor constructs five reads and a fixed packing expression without
searching memory history. Applications retain the named lemma in expansion.

Checked use: [`integer_uint32_from_le_bytes_initialization.md`](https://github.com/clicklang/click/blob/master/mdtests/integer_uint32_from_le_bytes_initialization.md).

## `click::permutation`

Source: `library/permutation.click`, `import click::permutation;`.

### `permutation::count`

```click
function count<T>(p: T*, lo: int32, hi: int32, x: T) -> int32 {
    (lo..hi).fold(0, |acc, k| {
        acc + if p[k] == x { 1 } else { 0 }
    })
}
```

**Meaning:** Returns the number of elements equal to `x` in the half-open range `lo..hi` of the array reference `p`. It is generic over the element type: `T` is inferred from `p`, an `int32[]` or `uint8[]` array ref (a pure-function `T*` parameter is an array ref), and `x` must have that same type.

**Kind:** generic function. Parameter types, requirements, and guarantees are normative in the declaration above. The bounds stay `int32`, as `bytes::count`'s do.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate. [`mdtests/stdlib_permutation_count_over_bytes.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_permutation_count_over_bytes.md) counts a `uint8` buffer, [`mdtests/stdlib_permutation_count_over_bytes_rejects_overwrite.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_permutation_count_over_bytes_rejects_overwrite.md) refuses an overwrite as a byte permutation, and [`mdtests/stdlib_permutation_count_rejects_mixed_element_types.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_permutation_count_rejects_mixed_element_types.md) refuses an `int32` value counted in a `uint8` buffer.

### `permutation::two_indicator_counts_commute`

```click
theorem two_indicator_counts_commute(a: Bool, b: Bool) {
    ensures (0 + (if a { 1 } else { 0 }) + (if b { 1 } else { 0 })) ==
            (0 + (if b { 1 } else { 0 }) + (if a { 1 } else { 0 })) by {
        if a {
            have (if a { 1 } else { 0 }) == 1 by close();
            rewrite((if a { 1 } else { 0 }), 1);
            if b {
                have (if b { 1 } else { 0 }) == 1 by close();
                rewrite((if b { 1 } else { 0 }), 1);
                close();
            } else {
                have (if b { 1 } else { 0 }) == 0 by close();
                rewrite((if b { 1 } else { 0 }), 0);
                close();
            }
        } else {
            have (if a { 1 } else { 0 }) == 0 by close();
            rewrite((if a { 1 } else { 0 }), 0);
            if b {
                have (if b { 1 } else { 0 }) == 1 by close();
                rewrite((if b { 1 } else { 0 }), 1);
                close();
            } else {
                have (if b { 1 } else { 0 }) == 0 by close();
                rewrite((if b { 1 } else { 0 }), 0);
                close();
            }
        }
    }
}
```

Interchanges the two Boolean indicators in the unfolded two-element count.
The equality keeps the fold's initial zero and uses native `int32` addition.
Both the integer and byte swap proofs apply it after unfolding the counts.
[`compare_swap2_permutation.md`](https://github.com/clicklang/click/blob/master/mdtests/compare_swap2_permutation.md)
[`stdlib_permutation_count_over_bytes.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_permutation_count_over_bytes.md)

### `permutation::permutation`

```click
predicate permutation(a: int32[], b: int32[], lo: int32, hi: int32) {
    forall (x: int32) {
        permutation::count(a, lo, hi, x) == permutation::count(b, lo, hi, x)
    }
}
```

**Meaning:** States that `a` and `b` contain every `int32` value the same number of times in `lo..hi`. Unfolding exposes equality of two `count` calls under a universal quantifier.

**Limit:** the predicate is stated over `int32[]` only. A generic form would quantify over its element type, `forall (x: T)`, and a quantifier's type must be a concrete C, `Integer` or algebraic type; the parser refuses a type parameter there. A permutation over another element type is a file predicate over the generic `permutation::count`, as `byte_permutation` in [`mdtests/stdlib_permutation_count_over_bytes.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_permutation_count_over_bytes.md) is.

**Kind:** predicate. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate. Use `reveal(permutation::permutation(args))` when a proof needs the predicate body.

## `click::utf8`

Source: `library/utf8.click`, `import click::utf8;`.

Use these predicates on readable, initialized bytes. Lengths and offsets
count bytes, including embedded zeros. All ranges are half-open. The
encoding follows [RFC 3629, section 4](https://www.rfc-editor.org/rfc/rfc3629#section-4).
Each non-ASCII byte must belong to a complete encoding within the range.
A lead byte determines the width and cannot occur inside another encoding,
so the witnesses agree wherever they overlap.

### `utf8::continuation`

```click
predicate continuation(b: uint8) {
    128u8 <= b and b <= 191u8
}
```

Recognizes a byte between 0x80 and 0xBF inclusive.

**Verified use:** `mdtests/utf8_ranges.md`.

### `utf8::multibyte`

```click
predicate multibyte(data: uint8[], a: uint64, b: uint64) {
    a < b and
    ((b - a == 2u64 and 194u8 <= data[a] and data[a] <= 223u8) or
     (b - a == 3u64 and 224u8 <= data[a] and data[a] <= 239u8) or
     (b - a == 4u64 and 240u8 <= data[a] and data[a] <= 244u8)) and
    (data[a] == 224u8 implies 160u8 <= data[a + 1u64]) and
    (data[a] == 237u8 implies data[a + 1u64] <= 159u8) and
    (data[a] == 240u8 implies 144u8 <= data[a + 1u64]) and
    (data[a] == 244u8 implies data[a + 1u64] <= 143u8) and
    forall (j: uint64) { a < j and j < b implies utf8::continuation(data[j]) }
}
```

Recognizes one two-, three- or four-byte scalar. Restrictions on the second byte after E0, ED, F0 and F4 exclude overlong forms, surrogates and values above U+10FFFF.

**Verified use:** `mdtests/utf8_ranges.md`.

### `utf8::valid_range`

```click
predicate valid_range(data: uint8[], lo: uint64, hi: uint64) {
    lo <= hi and forall (i: uint64) {
        lo <= i and i < hi and 128u8 <= data[i] implies
        exists (a: uint64, b: uint64) {
            lo <= a and a <= i and i < b and b <= hi and utf8::multibyte(data, a, b)
        }
    }
}
```

Checks an ordered range independently of the bytes on either side.

**Verified use:** `mdtests/utf8_ranges.md`.

### `utf8::valid`

```click
predicate valid(data: uint8[], len: uint64) {
    utf8::valid_range(data, 0u64, len)
}
```

Checks the first `len` bytes.

**Verified use:** `mdtests/utf8_ranges.md`.

### `utf8::ascii`

```click
predicate ascii(data: uint8[], len: uint64) {
    forall (i: uint64) { i < len implies data[i] < 128u8 }
}
```

All bytes are below 0x80.

**Verified use:** `mdtests/utf8_ranges.md`.

### `utf8::boundary`

```click
predicate boundary(data: uint8[], len: uint64, i: uint64) {
    i <= len and (i == 0u64 or i == len or not utf8::continuation(data[i]))
}
```

For valid UTF-8, identifies code point boundaries. The endpoints always qualify and out-of-range indices always fail. This test alone does not certify validity.

**Verified use:** `mdtests/utf8_ranges.md`.

### `utf8::ascii_valid`

```click
theorem ascii_valid(data: uint8[], len: uint64) {
    requires utf8::ascii(data, len);
    ensures utf8::valid(data, len) by {
        reveal(utf8::ascii(data, len));
        reveal(utf8::valid(data, len));
        reveal(utf8::valid_range(data, 0u64, len));
        have forall (i: uint64) {
            0u64 <= i and i < len and 128u8 <= data[i] implies
            exists (a: uint64, b: uint64) {
                0u64 <= a and a <= i and i < b and b <= len and utf8::multibyte(data, a, b)
            }
        } by {
            intro(i) { intro() {
                instantiate(forall (j: uint64) { j < len implies data[j] < 128u8 }, i);
                close();
            } }
        }
        close();
    }
}
```

ASCII input is valid UTF-8.

**Verified use:** `mdtests/utf8_ranges.md`.

### `utf8::empty`

```click
theorem empty(data: uint8[]) {
    ensures utf8::valid(data, 0u64) by {
        reveal(utf8::ascii(data, 0u64));
        have utf8::ascii(data, 0u64) by { close(); }
        apply(utf8::ascii_valid(data, 0u64));
    }
}
```

The empty sequence is valid.

**Verified use:** `mdtests/utf8_ranges.md`.

### `utf8::endpoints`

```click
theorem endpoints(data: uint8[], len: uint64) {
    ensures utf8::boundary(data, len, 0u64) by {
        reveal(utf8::boundary(data, len, 0u64));
        close();
    }
    ensures utf8::boundary(data, len, len) by {
        reveal(utf8::boundary(data, len, len));
        close();
    }
}
```

Both endpoints are boundaries, including for empty input.

**Verified use:** `mdtests/utf8_ranges.md`.

### `utf8::cover`

```click
theorem cover(data: uint8[], lo: uint64, hi: uint64, i: uint64) {
    requires utf8::valid_range(data, lo, hi);
    requires lo <= i;
    requires i < hi;
    requires 128u8 <= data[i];
    ensures exists (a: uint64, b: uint64) {
        lo <= a and a <= i and i < b and b <= hi and utf8::multibyte(data, a, b)
    } by {
        reveal(utf8::valid_range(data, lo, hi));
        instantiate(forall (i: uint64) {
            lo <= i and i < hi and 128u8 <= data[i] implies
            exists (a: uint64, b: uint64) {
                lo <= a and a <= i and i < b and b <= hi and utf8::multibyte(data, a, b)
            }
        }, i);
        close();
    }
}
```

Obtain the complete encoding containing a non-ASCII byte in a valid range.

**Verified use:** `mdtests/utf8_ranges.md`.

### `utf8::single`

```click
theorem single(data: uint8[], lo: uint64, hi: uint64) {
    requires utf8::multibyte(data, lo, hi);
    ensures utf8::valid_range(data, lo, hi) by {
        reveal(utf8::valid_range(data, lo, hi));
        have forall (i: uint64) {
            lo <= i and i < hi and 128u8 <= data[i] implies
            exists (a: uint64, b: uint64) {
                lo <= a and a <= i and i < b and b <= hi and utf8::multibyte(data, a, b)
            }
        } by {
            intro(i) { intro() {
                witness(lo, hi);
                close();
            } }
        }
        reveal(utf8::multibyte(data, lo, hi));
        have lo <= hi by { close(); }
        close();
    }
}
```

One multibyte encoding forms a valid range.

**Verified use:** `mdtests/utf8_ranges.md`.

### `utf8::interior`

```click
theorem interior(data: uint8[], a: uint64, b: uint64, i: uint64) {
    requires utf8::multibyte(data, a, b);
    requires a < i;
    requires i < b;
    ensures utf8::continuation(data[i]) by {
        reveal(utf8::multibyte(data, a, b));
        instantiate(forall (j: uint64) { a < j and j < b implies utf8::continuation(data[j]) }, i);
        close();
    }
}
```

Every byte after the lead in an encoding is a continuation.

**Verified use:** `mdtests/utf8_ranges.md`.

### `utf8::ascii_boundaries`

```click
theorem ascii_boundaries(data: uint8[], len: uint64, i: uint64) {
    requires utf8::valid(data, len);
    requires i < len;
    requires data[i] < 128u8;
    ensures utf8::boundary(data, len, i) by {
        reveal(utf8::boundary(data, len, i));
        reveal(utf8::continuation(data[i]));
        if utf8::continuation(data[i]) { have 128u8 <= data[i]; close(); } else { close(); }
    }
    ensures utf8::boundary(data, len, i + 1u64) by {
        reveal(utf8::boundary(data, len, i + 1u64));
        apply(click::integer::uint64_add_one_le_of_lt(i, len));
        apply(click::integer::add_one_le_of_lt(to_integer(i), to_integer(len)));
        apply(click::integer::le_trans(to_integer(i) + 1, to_integer(len), 18446744073709551615));
        apply(click::integer::uint64_add_to_integer(i, 1u64));
        if ((i + 1u64) as uint64) < len and utf8::continuation(data[i + 1u64]) {
            reveal(utf8::valid(data, len));
            reveal(utf8::continuation(data[i + 1u64]));
            apply(utf8::cover(data, 0u64, len, i + 1u64));
            let (a, b) = obtain(exists (a: uint64, b: uint64) {
                0u64 <= a and a <= ((i + 1u64) as uint64) and
                ((i + 1u64) as uint64) < b and b <= len and utf8::multibyte(data, a, b)
            });
            reveal(utf8::multibyte(data, a, b));
            // A lead byte cannot be the ASCII byte or its continuation neighbor.
            have 194u8 <= data[a] by {
                cases {
                    b - a == 2u64 and 194u8 <= data[a] and data[a] <= 223u8 => { close(); }
                    b - a == 3u64 and 224u8 <= data[a] and data[a] <= 239u8 => {
                        apply(click::integer::le_trans(194, 224, to_integer(data[a])));
                        close();
                    }
                    b - a == 4u64 and 240u8 <= data[a] and data[a] <= 244u8 => {
                        apply(click::integer::le_trans(194, 240, to_integer(data[a])));
                        close();
                    }
                }
            }
            have data[i + 1u64] <= 191u8;
            have a != ((i + 1u64) as uint64) by {
                if a == ((i + 1u64) as uint64) {
                    have data[a] <= 191u8 by { rewrite(a, ((i + 1u64) as uint64)); close(); }
                    apply(click::integer::le_trans(194, to_integer(data[a]), 191));
                    close();
                } else { close(); }
            }
            have a != i by {
                if a == i {
                    have data[a] < 128u8 by { rewrite(a, i); close(); }
                    apply(click::integer::le_of_lt(to_integer(data[a]), 128));
                    apply(click::integer::le_trans(194, to_integer(data[a]), 128));
                    close();
                } else { close(); }
            }
            // The multibyte sequence would have to start before i and include i.
            apply(click::integer::lt_of_le_of_ne(to_integer(a), to_integer(i + 1u64)));
            have to_integer(a) <= to_integer(i) by {
                have to_integer(a) < to_integer(i) + 1 by {
                    rewrite(to_integer(i) + 1, to_integer(i + 1u64));
                    close();
                }
                apply(click::integer::le_sub_one_of_lt(to_integer(a), to_integer(i) + 1));
                have (to_integer(i) + 1) - 1 == to_integer(i) by { close(); }
                close();
            }
            apply(click::integer::lt_of_le_of_ne(to_integer(a), to_integer(i)));
            have i < b by {
                apply(click::integer::le_of_lt(to_integer(i + 1u64), to_integer(b)));
                apply(click::integer::lt_of_add_one_le(to_integer(i), to_integer(b)));
            }
            apply(utf8::interior(data, a, b, i));
            reveal(utf8::continuation(data[i]));
            close();
        } else {
            if ((i + 1u64) as uint64) == len { close(); } else {
                apply(click::integer::lt_of_le_of_ne(to_integer(i + 1u64), to_integer(len)));
                have not utf8::continuation(data[i + 1u64]);
                close();
            }
        }
    }
}
```

An ASCII byte in valid UTF-8 has a character boundary on each side.
A byte scan can therefore split around an ASCII delimiter even when the
surrounding text contains multibyte characters.

**Verified use:** `mdtests/utf8_ranges.md`.

### `utf8::slice`

```click
theorem slice(data: uint8[], len: uint64, lo: uint64, hi: uint64) {
    requires utf8::valid(data, len);
    requires lo <= hi;
    requires utf8::boundary(data, len, lo);
    requires utf8::boundary(data, len, hi);
    ensures utf8::valid_range(data, lo, hi) by {
        reveal(utf8::valid(data, len));
        reveal(utf8::boundary(data, len, lo));
        reveal(utf8::boundary(data, len, hi));
        reveal(utf8::valid_range(data, lo, hi));
        have forall (i: uint64) {
            lo <= i and i < hi and 128u8 <= data[i] implies
            exists (a: uint64, b: uint64) {
                lo <= a and a <= i and i < b and b <= hi and utf8::multibyte(data, a, b)
            }
        } by {
            intro(i) { intro() {
                have i < len by { close(); }
                apply(utf8::cover(data, 0u64, len, i));
                let (a, b) = obtain(exists (a: uint64, b: uint64) {
                    0u64 <= a and a <= i and i < b and b <= len and utf8::multibyte(data, a, b)
                });
                have lo <= a by {
                    if a < lo {
                        cases {
                            lo == 0u64 => { rewrite(lo, 0u64); close(); }
                            lo == len => {
                                have i < lo by { rewrite(lo, len); close(); }
                                close();
                            }
                            not utf8::continuation(data[lo]) => {
                                apply(utf8::interior(data, a, b, lo));
                                close();
                            }
                        }
                    } else { close(); }
                }
                have b <= hi by {
                    if hi < b {
                        cases {
                            hi == 0u64 => {
                                have hi <= i by { rewrite(hi, 0u64); close(); }
                                close();
                            }
                            hi == len => { rewrite(hi, len); close(); }
                            not utf8::continuation(data[hi]) => {
                                apply(utf8::interior(data, a, b, hi));
                                close();
                            }
                        }
                    } else { close(); }
                }
                witness(a, b);
                close();
            } }
        }
        close();
    }
}
```

Any slice between ordered boundaries of a valid input is valid. Apply twice at a split to obtain both halves.

**Verified use:** `mdtests/utf8_ranges.md`.

### `utf8::concat`

```click
theorem concat(data: uint8[], lo: uint64, mid: uint64, hi: uint64) {
    requires utf8::valid_range(data, lo, mid);
    requires utf8::valid_range(data, mid, hi);
    ensures utf8::valid_range(data, lo, hi) by {
        reveal(utf8::valid_range(data, lo, mid));
        reveal(utf8::valid_range(data, mid, hi));
        reveal(utf8::valid_range(data, lo, hi));
        have forall (i: uint64) {
            lo <= i and i < hi and 128u8 <= data[i] implies
            exists (a: uint64, b: uint64) {
                lo <= a and a <= i and i < b and b <= hi and utf8::multibyte(data, a, b)
            }
        } by {
            intro(i) { intro() {
                if i < mid {
                    apply(utf8::cover(data, lo, mid, i));
                    let (a, b) = obtain(exists (a: uint64, b: uint64) {
                        lo <= a and a <= i and i < b and b <= mid and utf8::multibyte(data, a, b)
                    });
                    witness(a, b);
                    close();
                } else {
                    apply(utf8::cover(data, mid, hi, i));
                    let (a, b) = obtain(exists (a: uint64, b: uint64) {
                        mid <= a and a <= i and i < b and b <= hi and utf8::multibyte(data, a, b)
                    });
                    witness(a, b);
                    close();
                }
            } }
        }
        close();
    }
}
```

Join adjacent valid ranges in the same buffer. The shared offset may equal either endpoint.

**Verified use:** `mdtests/utf8_ranges.md`.

## `click::bytes`

Source: `library/bytes.click`, `import click::bytes;`, or brought by `click::c::string`, in which case a sidecar without the import writes the full `click::bytes::` path.

### `bytes::count`

```click
function count(bytes: uint8[], lo: int32, hi: int32, value: uint8) -> int32 {
    (lo..hi).fold(0, |acc, k| {
        acc + if bytes[k] == value { 1 } else { 0 }
    })
}
```

**Meaning:** Returns the number of bytes equal to `value` in the half-open range `lo..hi`.

**Kind:** function. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate.

### `bytes::representation_empty`

```click
axiom representation_empty(a: uint8[], x: uint64, b: uint8[], y: uint64) {
    ensures representation(a[x..x]) == representation(b[y..y]);
}
```

All empty snapshots are equal, even at different positions in different arrays. This is a trusted law of snapshots.

**Verified use:** [A byte loop](https://github.com/clicklang/click/blob/master/mdtests/representation_loop.md) and [a pure proof](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md).

### `bytes::representation_slice`

```click
axiom representation_slice(a: uint8[], b: uint8[], lo: uint64, hi: uint64, start: uint64, end: uint64) {
    requires lo <= start;
    requires start <= end;
    requires end <= hi;
    requires representation(a[lo..hi]) == representation(b[lo..hi]);
    ensures representation(a[start..end]) == representation(b[start..end]);
}
```

Equal snapshots on an interval give equal snapshots on every subinterval of it. This is a trusted law of snapshots.

**Verified use:** [A byte loop](https://github.com/clicklang/click/blob/master/mdtests/representation_loop.md) and [a pure proof](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md).

### `bytes::representation_join`

```click
axiom representation_join(a: uint8[], b: uint8[], lo: uint64, mid: uint64, hi: uint64) {
    requires lo <= mid;
    requires mid <= hi;
    requires representation(a[lo..mid]) == representation(b[lo..mid]);
    requires representation(a[mid..hi]) == representation(b[mid..hi]);
    ensures representation(a[lo..hi]) == representation(b[lo..hi]);
}
```

Two adjacent intervals with equal representations give equality on their union. This is a trusted law of snapshots.

**Verified use:** [A byte loop](https://github.com/clicklang/click/blob/master/mdtests/representation_loop.md) and [a pure proof](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md).

### `bytes::representation_shift`

```click
axiom representation_shift(a: uint8[], k: uint64, n: uint64) {
    requires to_integer(k) <= to_integer(k + n);
    ensures representation(a + k, 0u64, n) == representation(a, k, k + n);
}
```

A range that starts at `k` is the range from 0 of the array shifted by `k`. The requirement says that `k + n` does not wrap. Writing `k <= k + n` would not: that comparison is over exact integers, so it always holds ([refused without the bound](https://github.com/clicklang/click/blob/master/mdtests/representation_shift_with_a_wrapping_end_is_refused.md)). Use it to relate a struct's bytes to those of a member after the first. This is a trusted law of snapshots.

**Verified use:** [A copied struct](https://github.com/clicklang/click/blob/master/mdtests/decode_reads_the_members_of_a_copied_struct.md) and [a copy in two parts](https://github.com/clicklang/click/blob/master/mdtests/representation_joins_a_copy_made_in_two_parts.md), of [any size](https://github.com/clicklang/click/blob/master/mdtests/representation_joins_two_parts_of_symbolic_size.md).

### `bytes::decode`

```click
function decode<T>(r: Representation) -> T;
```

The value of type `T` that a snapshot stores. The three laws below describe it for integers and for pointers to pointers. At any other type nothing constrains it.

**Verified use:** [A copied value](https://github.com/clicklang/click/blob/master/mdtests/decode_reads_a_copied_value.md) and [a copied struct](https://github.com/clicklang/click/blob/master/mdtests/decode_reads_the_members_of_a_copied_struct.md).

### `bytes::decode_signed`

```click
axiom decode_signed<T: intn>(p: T*) {
    ensures p[0] == bytes::decode<T>(representation((p as Pointer) as (uint8*), 0u64, sizeof(T)));
}
```

A read through a pointer to a signed integer decodes the bytes there. To carry a value across a copy, apply the law to the source before the copy and to the destination after it: equal snapshots decode to equal values. It gives no permission to access storage, and `close()` does not apply it. This is a trusted law of snapshots.

**Verified use:** [A copied value](https://github.com/clicklang/click/blob/master/mdtests/decode_reads_a_copied_value.md) and [a copied struct](https://github.com/clicklang/click/blob/master/mdtests/decode_reads_the_members_of_a_copied_struct.md).

### `bytes::decode_unsigned`

```click
axiom decode_unsigned<T: uintn>(p: T*) {
    ensures p[0] == bytes::decode<T>(representation((p as Pointer) as (uint8*), 0u64, sizeof(T)));
}
```

The same law for an unsigned integer.

**Verified use:** [A copied value](https://github.com/clicklang/click/blob/master/mdtests/decode_reads_a_copied_value.md) and [a copied struct](https://github.com/clicklang/click/blob/master/mdtests/decode_reads_the_members_of_a_copied_struct.md).

### `bytes::decode_pointer`

```click
axiom decode_pointer<T>(p: T**) {
    ensures p[0] == bytes::decode<T*>(representation((p as Pointer) as (uint8*), 0u64, 8u64));
}
```

The same law for a stored pointer. The decoded pointer can be [dereferenced](https://github.com/clicklang/click/blob/master/mdtests/decode_reads_a_copied_value.md) wherever the original could. `T` is a type with a size, so the law does not apply to `void **`.

**Verified use:** [A copied value](https://github.com/clicklang/click/blob/master/mdtests/decode_reads_a_copied_value.md) and [a copied struct](https://github.com/clicklang/click/blob/master/mdtests/decode_reads_the_members_of_a_copied_struct.md).

### `bytes::representation_byte`

```click
theorem representation_byte(a: uint8[], b: uint8[], lo: uint64, hi: uint64, i: uint64) {
    requires lo <= i;
    requires i < hi;
    requires representation(a[lo..hi]) == representation(b[lo..hi]);
    ensures a[i] == b[i] by {
        have i <= i + 1u64;
        have i + 1u64 <= hi;
        apply(bytes::representation_slice(a, b, lo, hi, i, i + 1u64));
        apply(bytes::representation_shift(a, i, 1u64));
        apply(bytes::representation_shift(b, i, 1u64));
        apply(bytes::decode_unsigned(a + i));
        apply(bytes::decode_unsigned(b + i));
        close();
    }
}
```

Equal snapshots hold equal bytes. A function that promises only an equal snapshot can give its callers each byte this way, and so [`bytes::equal`](#bytesequal). The converse does not hold: equal numbers do not show equal pointer origins. This is a theorem proved from the laws above.

**Verified use:** [A wrapper's callers](https://github.com/clicklang/click/blob/master/mdtests/representation_byte_gives_a_callers_bytes.md).

### `bytes::equal`

```click
predicate equal(left: uint8[], left_lo: uint64, right: uint8[], right_lo: uint64, len: uint64) {
    (0u64..len).all(|k| {
        left[left_lo + k] == right[right_lo + k]
    })
}
```

**Meaning:** States that the `len` bytes starting at `left_lo` and `right_lo` are pairwise equal. Offsets and lengths are `size_t` values.

**Kind:** predicate. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate. Use `reveal(bytes::equal(args))` when a proof needs the predicate body.

### `bytes::same_content`

```click
predicate same_content(left: uint8[], left_len: uint64, right: uint8[], right_len: uint64) {
    left_len == right_len and bytes::equal(left, 0u64, right, 0u64, left_len)
}
```

Two ranges have the same length and corresponding bytes. Zeros count as ordinary bytes. Their addresses can differ.

**Verified use:** `mdtests/byte_content_equality.md`.

### `bytes::same_content_length`

```click
theorem same_content_length(left: uint8[], n: uint64, right: uint8[], m: uint64) {
    requires bytes::same_content(left, n, right, m);
    ensures n == m by {
        reveal(bytes::same_content(left, n, right, m));
        close();
    }
}
```

Equal content gives equal lengths.

**Verified use:** `mdtests/byte_content_equality.md`.

### `bytes::same_content_byte`

```click
theorem same_content_byte(left: uint8[], n: uint64, right: uint8[], m: uint64, i: uint64) {
    requires bytes::same_content(left, n, right, m);
    requires i < n;
    ensures left[i] == right[i] by {
        reveal(bytes::same_content(left, n, right, m));
        reveal(bytes::equal(left, 0u64, right, 0u64, n));
        instantiate((0u64..n).all(|k| { left[0u64 + k] == right[0u64 + k] }), i);
        close();
    }
}
```

Equal content gives equality at each index below the length.

**Verified use:** `mdtests/byte_content_equality.md`.

### `bytes::equal_range`

```click
predicate equal_range(left: uint8[], right: uint8[], lo: uint64, hi: uint64) {
    (lo..hi).all(|k| {
        left[k] == right[k]
    })
}
```

**Meaning:** States that `left` and `right` are pairwise equal throughout the same half-open range `lo..hi`.

**Kind:** predicate. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate. Use `reveal(bytes::equal_range(args))` when a proof needs the predicate body.

### `bytes::all_equal`

```click
predicate all_equal(bytes: uint8[], lo: uint64, hi: uint64, value: uint8) {
    (lo..hi).all(|k| {
        bytes[k] == value
    })
}
```

**Meaning:** States that every byte in `lo..hi` equals `value`.

**Kind:** predicate. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate. Use `reveal(bytes::all_equal(args))` when a proof needs the predicate body.

### `bytes::decimal_value`

```click
function decimal_value(data: uint8[], end: uint64) -> Integer {
    (0u64..end).fold(0, |acc, k| {
        acc * 10 + (to_integer(data[k]) - 48)
    })
}
```

Accumulate the first `end` bytes as decimal digits in an unbounded integer.
The empty prefix has value zero. This function computes a value even for
non-digits, so check validity separately.

**Verified use:** [Rust decimal parser](https://github.com/clicklang/click/blob/master/examples/rust-parse-u32/parse.click).

### `bytes::decimal_u32_prefix`

```click
predicate decimal_u32_prefix(data: uint8[], n: uint64) {
    (forall (k: uint64) {
        k < n implies bytes::ascii_digit(data[k]) and bytes::decimal_value(data, k + 1u64) <= 4294967295
    })
}
```

Every byte is an ASCII digit and the value after each digit fits in a
32-bit unsigned integer. The empty prefix qualifies.

**Verified use:** [Rust decimal parser](https://github.com/clicklang/click/blob/master/examples/rust-parse-u32/parse.click).

### `bytes::valid_decimal_u32`

```click
predicate valid_decimal_u32(data: uint8[], n: uint64) {
    n != 0u64 and bytes::decimal_u32_prefix(data, n)
}
```

A nonempty decimal numeral that fits in a 32-bit unsigned integer.
Leading zeros are allowed. Signs, whitespace and non-ASCII digits fail.

**Verified use:** [Rust decimal parser](https://github.com/clicklang/click/blob/master/examples/rust-parse-u32/parse.click).

### `bytes::ascii_digit`

```click
predicate ascii_digit(b: uint8) {
    48u8 <= b and b <= 57u8
}
```

The byte encodes an ASCII decimal digit from `0` through `9`.

**Verified use:** `mdtests/stdlib_every_symbol.md`.

### `bytes::ascii_whitespace`

```click
predicate ascii_whitespace(b: uint8) {
    b == 9u8 or b == 10u8 or b == 12u8 or b == 13u8 or b == 32u8
}
```

The ASCII whitespace set used by Rust and the Infra standard includes tab,
line feed, form feed, carriage return and space. It excludes vertical tab.

**Verified use:** `mdtests/stdlib_every_symbol.md`.

### `bytes::starts_with`

```click
predicate starts_with(data: uint8[], len: uint64, pattern: uint8[], n: uint64) {
    n <= len and bytes::equal(data, 0u64, pattern, 0u64, n)
}
```

Tests whether the prefix of length `n` equals the pattern byte for byte.
An empty pattern matches and a pattern longer than the input fails.

**Verified use:** `mdtests/stdlib_every_symbol.md`.

### `bytes::ends_with`

```click
predicate ends_with(data: uint8[], len: uint64, pattern: uint8[], n: uint64) {
    n <= len and bytes::equal(data, len - n, pattern, 0u64, n)
}
```

Tests whether the suffix of length `n` equals the pattern byte for byte.
An empty pattern matches and a pattern longer than the input fails.

**Verified use:** `mdtests/stdlib_every_symbol.md`.

### `bytes::ascii_trim`

```click
predicate ascii_trim(data: uint8[], len: uint64, lo: uint64, hi: uint64) {
    lo <= hi and hi <= len and
    (forall (i: uint64) { i < lo implies bytes::ascii_whitespace(data[i]) }) and
    (forall (i: uint64) { hi <= i and i < len implies bytes::ascii_whitespace(data[i]) }) and
    (lo == hi or
        (not bytes::ascii_whitespace(data[lo]) and not bytes::ascii_whitespace(data[hi - 1u64])))
}
```

The retained range is `[lo, hi)`. Every discarded byte is ASCII whitespace
and a nonempty result starts and ends with a non-whitespace byte.
For all-whitespace input any empty subrange qualifies.

**Verified use:** `mdtests/ascii_trim.md`.

### `bytes::contains`

```click
predicate contains(bytes: uint8[], lo: uint64, hi: uint64, value: uint8) {
    (lo..hi).any(|k| {
        bytes[k] == value
    })
}
```

**Meaning:** States that at least one byte in `lo..hi` equals `value`.

**Kind:** predicate. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate. Use `reveal(bytes::contains(args))` when a proof needs the predicate body.

### `bytes::all_not_equal`

```click
predicate all_not_equal(bytes: uint8[], lo: uint64, hi: uint64, value: uint8) {
    (lo..hi).all(|k| {
        bytes[k] != value
    })
}
```

**Meaning:** States that every byte in `lo..hi` differs from `value`.

**Kind:** predicate. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate. Use `reveal(bytes::all_not_equal(args))` when a proof needs the predicate body.

### `bytes::comparison`

```click
predicate comparison(left: uint8[], right: uint8[], length: uint64, cmp: int32) {
    (cmp == 0 implies bytes::equal(left, 0u64, right, 0u64, length)) and
    (cmp != 0 implies not bytes::equal(left, 0u64, right, 0u64, length)) and
    forall (k: uint64) {
        k < length and bytes::equal_range(left, right, 0u64, k) implies
            (left[k] < right[k] implies cmp < 0) and
            (right[k] < left[k] implies cmp > 0)
    }
}
```

**Meaning:** Describes a signed comparison of the first `length` bytes. Zero means the ranges are equal and nonzero means they differ. At the first differing unsigned byte, a smaller left byte requires a negative result and a larger left byte requires a positive result. The magnitude is unspecified.

**Kind:** predicate. The declaration above is normative.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) applies the comparison laws. C ordering clients are checked in [`mdtests/memcmp_orders_the_first_differing_byte.md`](https://github.com/clicklang/click/blob/master/mdtests/memcmp_orders_the_first_differing_byte.md) and [`mdtests/memcmp_orders_after_equal_prefix.md`](https://github.com/clicklang/click/blob/master/mdtests/memcmp_orders_after_equal_prefix.md).

### `bytes::comparison_negative_after_prefix`

```click
theorem comparison_negative_after_prefix(left: uint8[], right: uint8[], length: uint64, first: uint64, cmp: int32) {
    requires bytes::comparison(left, right, length, cmp);
    requires first < length;
    requires bytes::equal_range(left, right, 0u64, first);
    requires left[first] < right[first];
    ensures cmp < 0 by {
        reveal(bytes::comparison(left, right, length, cmp));
        instantiate(forall (k: uint64) {
            k < length and bytes::equal_range(left, right, 0u64, k) implies
                (left[k] < right[k] implies cmp < 0) and
                (right[k] < left[k] implies cmp > 0)
        }, first);
        close();
    }
}
```

**Meaning:** An equal prefix ending at `first`, followed by a smaller left byte within the compared range, forces a negative comparison. This is a checked theorem; the author supplies the first-difference index.

**Kind:** proved theorem. The declaration above is normative.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) applies the comparison laws. C ordering clients are checked in [`mdtests/memcmp_orders_the_first_differing_byte.md`](https://github.com/clicklang/click/blob/master/mdtests/memcmp_orders_the_first_differing_byte.md) and [`mdtests/memcmp_orders_after_equal_prefix.md`](https://github.com/clicklang/click/blob/master/mdtests/memcmp_orders_after_equal_prefix.md).

### `bytes::comparison_positive_after_prefix`

```click
theorem comparison_positive_after_prefix(left: uint8[], right: uint8[], length: uint64, first: uint64, cmp: int32) {
    requires bytes::comparison(left, right, length, cmp);
    requires first < length;
    requires bytes::equal_range(left, right, 0u64, first);
    requires right[first] < left[first];
    ensures cmp > 0 by {
        reveal(bytes::comparison(left, right, length, cmp));
        instantiate(forall (k: uint64) {
            k < length and bytes::equal_range(left, right, 0u64, k) implies
                (left[k] < right[k] implies cmp < 0) and
                (right[k] < left[k] implies cmp > 0)
        }, first);
        close();
    }
}
```

**Meaning:** An equal prefix ending at `first`, followed by a larger left byte within the compared range, forces a positive comparison. This is a checked theorem.

**Kind:** proved theorem. The declaration above is normative.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) applies the comparison laws. C ordering clients are checked in [`mdtests/memcmp_orders_the_first_differing_byte.md`](https://github.com/clicklang/click/blob/master/mdtests/memcmp_orders_the_first_differing_byte.md) and [`mdtests/memcmp_orders_after_equal_prefix.md`](https://github.com/clicklang/click/blob/master/mdtests/memcmp_orders_after_equal_prefix.md).

### `bytes::comparison_zero_when_equal`

```click
theorem comparison_zero_when_equal(left: uint8[], right: uint8[], length: uint64, cmp: int32) {
    requires bytes::comparison(left, right, length, cmp);
    requires bytes::equal(left, 0u64, right, 0u64, length);
    ensures cmp == 0 by {
        reveal(bytes::comparison(left, right, length, cmp));
        close();
    }
}
```

**Meaning:** Equal compared ranges force a zero result. This is a checked consequence of `bytes::comparison`, including the empty-range case.

**Kind:** proved theorem. The declaration above is normative.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) applies the comparison laws. C ordering clients are checked in [`mdtests/memcmp_orders_the_first_differing_byte.md`](https://github.com/clicklang/click/blob/master/mdtests/memcmp_orders_the_first_differing_byte.md) and [`mdtests/memcmp_orders_after_equal_prefix.md`](https://github.com/clicklang/click/blob/master/mdtests/memcmp_orders_after_equal_prefix.md).

## `click::c::stdarg`

Source: `library/c/stdarg.click`. A contract that declares `...args` brings
it in.

### `CArgType`

```click
spec enum CArgType {
    Int,
    UInt,
    Long,
    ULong,
    LongLong,
    ULongLong,
    CharPtr,
    ConstCharPtr,
    IntPtr,
    ConstIntPtr,
}
```

The promoted type at a C call, retaining the integer rank and pointee
qualification. The [promotion table](../language/c.md#variadic-calls)
gives the corresponding Click payload type.

**Verified use** in [variable argument promotions](https://github.com/clicklang/click/blob/master/mdtests/variable_arguments_are_promoted.md).

### `VarArg`

```click
spec enum VarArg {
    Arg(CArgType, any),
}
```

One variable argument of a C call after the default argument promotions. A
variadic function's `extern` contract receives a call's variable arguments
as its last parameter, `...args`, a `List<VarArg>` with the first argument
first. Match `Arg(kind, payload)` and check both the descriptor and the
[package](../language/index.md#packages). Reading a pointed-to object
needs a separate view or ownership in the contract. See
[variadic calls](../language/c.md#variadic-calls).

**Verified use:** [`mdtests/a_variadic_contract_reads_its_variable_arguments.md`](https://github.com/clicklang/click/blob/master/mdtests/a_variadic_contract_reads_its_variable_arguments.md).

### `stdarg::payload_matches`

```click
function payload_matches(arg: VarArg) -> Bool {
    match arg {
        VarArg::Arg(kind, payload) => match kind {
            CArgType::Int => tag(payload) == type(int32),
            CArgType::UInt => tag(payload) == type(uint32),
            CArgType::Long => tag(payload) == type(int64),
            CArgType::ULong => tag(payload) == type(uint64),
            CArgType::LongLong => tag(payload) == type(int64),
            CArgType::ULongLong => tag(payload) == type(uint64),
            CArgType::CharPtr => tag(payload) == type(uint8*),
            CArgType::ConstCharPtr => tag(payload) == type(uint8*),
            CArgType::IntPtr => tag(payload) == type(int32*),
            CArgType::ConstIntPtr => tag(payload) == type(int32*),
        },
    }
}
```

Checks the tag against the descriptor. Distinguishing two C ranks that share one logical payload type still requires checking the descriptor.

**Verified use** in [malformed arguments](https://github.com/clicklang/click/blob/master/mdtests/variadic_malformed_pairs.md).

### `stdarg::well_typed`

```click
function well_typed(args: List<VarArg>) -> Bool decreases args {
    match args {
        List::Nil => true,
        List::Cons(arg, rest) =>
            if stdarg::payload_matches(arg) { stdarg::well_typed(rest) } else { false },
    }
}
```

Checks the descriptor and payload of every argument. The stream contracts require this as well as [format acceptance](#stdioformat_accepts). This says nothing about access to memory.

**Verified use** in [malformed arguments](https://github.com/clicklang/click/blob/master/mdtests/variadic_malformed_pairs.md).

## `click::c::stdio`

Source: `library/c/stdio.click`. The sidecar can import the module or
select names such as `import click::c::stdio::{stream, write_requests};`.

### `snprintf` output plan

`PrintField` records literal, numeric, and borrowed string pieces. The pure
functions parse a format into fields, count the complete output, and locate
one output byte. `PrintByte::Copy` retains an address; the `snprintf`
postcondition performs the byte read in the caller's memory state.

#### `PrintField`

```click
spec enum PrintField {
    Invalid,
    Byte(uint8),
    Unsigned(uint32, uint64, uint64),
    Number(VarArg, uint64, uint64),
    String(uint8*, uint64),
}
```

#### `string_arg`

```click
function string_arg(args: List<VarArg>, i: int32) -> uint8* decreases args {
    match args {
        List::Nil => 0,
        List::Cons(arg, rest) => match arg {
            VarArg::Arg(kind, payload) =>
                if kind == CArgType::CharPtr or kind == CArgType::ConstCharPtr {
                    match payload {
                        pack<uint8*>(p) => if i == 0 { p } else { stdio::string_arg(rest, i - 1) },
                        _ => stdio::string_arg(rest, i),
                    }
                } else {
                    stdio::string_arg(rest, i)
                },
        },
    }
}
```

#### `string_size`

```click
function string_size(lengths: List<uint64>, i: int32) -> uint64 decreases i {
    match lengths {
        List::Nil => 0u64,
        List::Cons(n, rest) => if i > 0 { stdio::string_size(rest, i - 1) } else { n },
    }
}
```

#### `invalid_format`

```click
function invalid_format() -> List<PrintField> {
    List::Cons(PrintField::Invalid, List<PrintField>::Nil)
}
```

#### `conversion`

Use `stdio::conversion(s, k, longs, arg, width, zero)` for a single
numeric or character field. The first three arguments replace the old
byte argument. They identify the format, its final conversion byte and
the number of preceding `l` modifiers. The decimal case shares the stream
contract's final `format_accepts` transition and checks the argument's
package tag. The buffer parser handles `%%` and `%s` separately.

```click
function conversion(s: uint8[], k: uint64, longs: uint64, arg: VarArg, width: uint64, zero: uint64)
    -> PrintField
{
    if stdarg::payload_matches(arg) {
        if s[k] == 99u8 {
            if longs == 0u64 and width == 0u64 and zero == 0u64 {
                match arg {
                    VarArg::Arg(_, payload) => match payload {
                        pack<int32>(v) => PrintField::Byte(v as uint8),
                        _ => PrintField::Invalid,
                    },
                }
            } else { PrintField::Invalid }
        } else {
            if s[k] == 37u8 {
                PrintField::Invalid
            } else {
                if stdio::format_accepts(s, k, 1, List::Cons(arg, List<VarArg>::Nil),
                        FormatState::Directive(zero, 0u64, longs)) {
                    match arg {
                        VarArg::Arg(_, payload) => match payload {
                            pack<uint32>(v) => PrintField::Unsigned(v, width, zero),
                            _ => PrintField::Number(arg, width, zero),
                        },
                    }
                } else { PrintField::Invalid }
            }
        }
    } else { PrintField::Invalid }
}
```

#### `buffer_fields`

```click
function buffer_fields(s: uint8[], k: uint64, remaining: int32, args: List<VarArg>,
        lengths: List<uint64>, count: int32, directive: Bool, width: uint64, zero: uint64)
    -> List<PrintField> decreases remaining
{
    if remaining <= 0 {
        if directive or count != 0 { stdio::invalid_format() } else {
            match args {
                List::Nil => match lengths {
                    List::Nil => List<PrintField>::Nil,
                    List::Cons(_, unused) => stdio::invalid_format(),
                },
                List::Cons(_, unused) => stdio::invalid_format(),
            }
        }
    } else {
        if not directive {
            if s[k] == 37u8 {
                stdio::buffer_fields(s, k + 1u64, remaining - 1, args, lengths, count, true, 0u64, 0u64)
            } else {
                List::Cons(PrintField::Byte(s[k]),
                    stdio::buffer_fields(s, k + 1u64, remaining - 1, args, lengths, count, false, 0u64, 0u64))
            }
        } else {
            if s[k] >= 48u8 and s[k] <= 57u8 {
                if width > 4096u64 { stdio::invalid_format() } else {
                    stdio::buffer_fields(s, k + 1u64, remaining - 1, args, lengths, count, true,
                        width * 10u64 + (s[k] - 48u8) as uint64,
                        if width == 0u64 and s[k] == 48u8 { 1u64 } else { zero })
                }
            } else {
                if width > 4096u64 { stdio::invalid_format() } else {
                    if s[k] == 37u8 and width == 0u64 and zero == 0u64 {
                        List::Cons(PrintField::Byte(37u8),
                            stdio::buffer_fields(s, k + 1u64, remaining - 1, args, lengths, count, false, 0u64, 0u64))
                    } else {
                        match args {
                            List::Nil => stdio::invalid_format(),
                            List::Cons(arg, rest) =>
                                if s[k] == 115u8 and width == 0u64 and zero == 0u64 and count > 0 {
                                    match lengths {
                                        List::Nil => stdio::invalid_format(),
                                        List::Cons(n, tail) => List::Cons(
                                            match arg {
                                                VarArg::Arg(kind, payload) =>
                                                    if kind == CArgType::CharPtr or kind == CArgType::ConstCharPtr {
                                                        match payload {
                                                            pack<uint8*>(p) => if n <= 2147483647u64 { PrintField::String(p, n) } else { PrintField::Invalid },
                                                            _ => PrintField::Invalid,
                                                        }
                                                    } else { PrintField::Invalid },
                                            },
                                            stdio::buffer_fields(s, k + 1u64, remaining - 1, rest, tail, count - 1, false, 0u64, 0u64)),
                                    }
                                } else {
                                    if s[k] == 108u8 {
                                        if remaining < 2 { stdio::invalid_format() } else {
                                            if s[k + 1u64] == 108u8 {
                                                if remaining < 3 { stdio::invalid_format() } else {
                                                    List::Cons(stdio::conversion(s, k + 2u64, 2u64, arg, width, zero),
                                                        stdio::buffer_fields(s, k + 3u64, remaining - 3, rest, lengths, count, false, 0u64, 0u64))
                                                }
                                            } else {
                                                List::Cons(stdio::conversion(s, k + 1u64, 1u64, arg, width, zero),
                                                    stdio::buffer_fields(s, k + 2u64, remaining - 2, rest, lengths, count, false, 0u64, 0u64))
                                            }
                                        }
                                    } else {
                                        List::Cons(stdio::conversion(s, k, 0u64, arg, width, zero),
                                            stdio::buffer_fields(s, k + 1u64, remaining - 1, rest, lengths, count, false, 0u64, 0u64))
                                    }
                                },
                        }
                    }
                }
            }
        }
    }
}
```

#### `print_length`

```click
function print_length(f: PrintField) -> uint64 {
    match f {
        PrintField::Invalid => 2147483648u64,
        PrintField::Byte(_) => 1u64,
        PrintField::Unsigned(v, width, _) => if width == 0u64 { stdio::decimal_length(v as uint64) } else { stdio::field_length(false, v as uint64, width) },
        PrintField::Number(arg, width, _) => stdio::field_length(stdio::argument_negative(arg), stdio::argument_magnitude(arg), width),
        PrintField::String(_, n) => n,
    }
}
```

#### `output_size`

```click
function output_size(fields: List<PrintField>) -> uint64 decreases fields {
    match fields {
        List::Nil => 0u64,
        List::Cons(f, rest) => stdio::print_length(f) + stdio::output_size(rest),
    }
}
```

#### `PrintByte`

```click
spec enum PrintByte {
    Rendered(uint8),
    Copy(uint8*, uint64),
}
```

#### `output_byte`

```click
function output_byte(fields: List<PrintField>, k: uint64) -> PrintByte decreases fields {
    match fields {
        List::Nil => PrintByte::Rendered(0u8),
        List::Cons(f, rest) =>
            if k < stdio::print_length(f) {
                match f {
                    PrintField::Invalid => PrintByte::Rendered(0u8),
                    PrintField::Byte(b) => PrintByte::Rendered(b),
                    PrintField::String(p, _) => PrintByte::Copy(p, k),
                    PrintField::Unsigned(v, width, zero) => PrintByte::Rendered(
                        stdio::field_char(false, v as uint64, width, zero, k)),
                    PrintField::Number(arg, width, zero) => PrintByte::Rendered(
                        stdio::field_char(stdio::argument_negative(arg), stdio::argument_magnitude(arg), width, zero, k)),
                }
            } else {
                stdio::output_byte(rest, k - stdio::print_length(f))
            },
    }
}
```

### `WriteAttempt` and `stream`

```click
spec enum WriteAttempt {
    Attempt(List<uint8>, int32),
}

abstract resource stream(file: void*) {
    field write_history: List<WriteAttempt>;
}
```

A write attempt records its requested bytes and the return value from the
write. For the modeled `printf` and `fprintf` calls, a nonnegative result
means the stream accepted the entire request. A negative result signals an
error and may accompany partial output. The latest attempt is at the head of
the history. [Hosted startup](../language/c.md#hosted-standard-output)
supplies the standard output stream with an empty history.

### `stdio::write_requests`

```click
function write_requests(history: List<WriteAttempt>) -> List<List<uint8>>
    decreases history
{
    match history {
        List::Nil => List<List<uint8>>::Nil,
        List::Cons(attempt, tail) => match attempt {
            WriteAttempt::Attempt(bytes, _) =>
                List<List<uint8>>::Cons(bytes, stdio::write_requests(tail)),
        },
    }
}
```

Returns the requested byte lists in history order, regardless of their
outcomes. Verified in [`printf_and_fprintf_share_the_streams_write_history.md`](https://github.com/clicklang/click/blob/master/mdtests/printf_and_fprintf_share_the_streams_write_history.md).

### Formatted output

`click::c::stdio` states the characters `printf` and `fprintf` write (C11 7.21.6.1) for a format of ordinary characters, `%%`, and the integer conversions `%d`, `%i` and `%u`. Each function over a format reads `remaining` bytes of `s` at `k`, the variable arguments not yet converted, first one first, and the `FormatState` at `k`. Each recurses on an `int32` measure, and `close()` evaluates them over a string literal one level at a time. Verified in [`printf_writes_integer_conversions.md`](https://github.com/clicklang/click/blob/master/mdtests/printf_writes_integer_conversions.md), [`printf_states_the_characters_of_a_conversion.md`](https://github.com/clicklang/click/blob/master/mdtests/printf_states_the_characters_of_a_conversion.md) and [`printf_and_fprintf_share_the_streams_write_history.md`](https://github.com/clicklang/click/blob/master/mdtests/printf_and_fprintf_share_the_streams_write_history.md).

### `FormatState`

```click
spec enum FormatState {
    Text,
    // The `0` flag (`1u64` when present), the number of field-width digits
    // read, and the number of `l` length modifiers. The width is read from
    // its digits at the conversion, `field_width`, so a step of the format
    // does no arithmetic on its bytes.
    Directive(uint64, uint64, uint64),
}
```

**Meaning:** The state of a format at a byte: in ordinary text, or inside a conversion specification after its `%`, with the `0` flag (`1u64` when present), the number of field-width digits read, and the number of `l` length modifiers.

**Verified use:** [`mdtests/printf_writes_integer_conversions.md`](https://github.com/clicklang/click/blob/master/mdtests/printf_writes_integer_conversions.md).

### `stdio::field_width`

```click
function field_width(s: uint8[], j: uint64, digits: int32) -> uint64
    decreases digits
{
    if digits <= 0 {
        0u64
    } else {
        stdio::field_width(s, j, digits - 1) * 10u64 + (s[j + digits as uint64 - 1u64] - 48u8) as uint64
    }
}
```

**Meaning:** The field width written by the `digits` decimal digits of `s` at `j`. A conversion reads its width from its digits only when it is converted, so a step of the format does no arithmetic on its bytes.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate. Use `reveal(stdio::field_width(args))` when a proof needs the function body.

### `stdio::argument_negative`

```click
function argument_negative(arg: VarArg) -> Bool {
    match arg {
        VarArg::Arg(_, payload) => match payload {
            pack<int32>(value) => value < 0,
            pack<int64>(value) => value < 0i64,
            _ => false,
        },
    }
}
```

**Meaning:** Whether a variable argument's value is negative.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate. Use `reveal(stdio::argument_negative(args))` when a proof needs the function body.

### `stdio::argument_magnitude`

```click
function argument_magnitude(arg: VarArg) -> uint64 {
    match arg {
        VarArg::Arg(_, payload) => match payload {
            pack<int32>(value) => stdio::magnitude(value),
            pack<uint32>(value) => value as uint64,
            pack<int64>(value) =>
                if value < 0i64 { 18446744073709551615u64 - value as uint64 + 1u64 } else { value as uint64 },
            pack<uint64>(value) => value,
            _ => 0u64,
        },
    }
}
```

**Meaning:** The magnitude of a variable argument's value, exact even for the least value of its type.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate. Use `reveal(stdio::argument_magnitude(args))` when a proof needs the function body.

### `stdio::number_length`

```click
function number_length(negative: Bool, v: uint64) -> uint64 {
    if negative { 1u64 + stdio::decimal_length(v) } else { stdio::decimal_length(v) }
}
```

**Meaning:** The characters an integer conversion writes for a value with sign `negative` and magnitude `v` without padding: a `'-'` for a negative value, then the digits.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate. Use `reveal(stdio::number_length(args))` when a proof needs the function body.

### `stdio::field_length`

```click
function field_length(negative: Bool, v: uint64, width: uint64) -> uint64 {
    if stdio::number_length(negative, v) < width { width } else { stdio::number_length(negative, v) }
}
```

**Meaning:** The characters an integer conversion writes in a field of `width`: the width, or the number's characters when they are wider.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate. Use `reveal(stdio::field_length(args))` when a proof needs the function body.

### `stdio::field_char`

```click
function field_char(negative: Bool, v: uint64, width: uint64, zero: uint64, k: uint64) -> uint8 {
    if zero == 1u64 {
        if negative {
            if k == 0u64 {
                45u8
            } else {
                if k < 1u64 + (stdio::field_length(negative, v, width) - stdio::number_length(negative, v)) {
                    48u8
                } else {
                    stdio::decimal_digit(v, k - (stdio::field_length(negative, v, width) - stdio::decimal_length(v)))
                }
            }
        } else {
            stdio::padded_digit(v, width, 48u8, k)
        }
    } else {
        if k < stdio::field_length(negative, v, width) - stdio::number_length(negative, v) {
            32u8
        } else {
            if negative {
                if k == stdio::field_length(negative, v, width) - stdio::number_length(negative, v) {
                    45u8
                } else {
                    stdio::decimal_digit(v, k - (stdio::field_length(negative, v, width) - stdio::decimal_length(v)))
                }
            } else {
                stdio::padded_digit(v, width, 32u8, k)
            }
        }
    }
}
```

**Meaning:** The `k`th character of that field. A field wider than the number is filled on the left with spaces, or, with the `0` flag (`zero == 1u64`), with `'0'`s after the sign.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate. Use `reveal(stdio::field_char(args))` when a proof needs the function body.

### `stdio::field_output`

```click
function field_output(negative: Bool, v: uint64, width: uint64, zero: uint64, k: uint64, remaining: int32) -> List<uint8>
    decreases remaining
{
    if remaining <= 0 {
        List<uint8>::Nil
    } else {
        List<uint8>::Cons(stdio::field_char(negative, v, width, zero, k),
            stdio::field_output(negative, v, width, zero, k + 1u64, remaining - 1))
    }
}
```

**Meaning:** The characters of a field from its `k`th, `remaining` of them.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate. Use `reveal(stdio::field_output(args))` when a proof needs the function body.

### `stdio::argument_output`

```click
function argument_output(arg: VarArg, width: uint64, zero: uint64) -> List<uint8> {
    stdio::field_output(stdio::argument_negative(arg), stdio::argument_magnitude(arg), width, zero, 0u64,
        stdio::field_length(stdio::argument_negative(arg), stdio::argument_magnitude(arg), width) as int32)
}
```

**Meaning:** The characters a `%d`, `%i` or `%u` conversion writes for `arg` in a field of `width`, with the `0` flag when `zero == 1u64`.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate. Use `reveal(stdio::argument_output(args))` when a proof needs the function body.

### `stdio::argument_length`

```click
function argument_length(arg: VarArg, width: uint64) -> int32 {
    stdio::field_length(stdio::argument_negative(arg), stdio::argument_magnitude(arg), width) as int32
}
```

**Meaning:** The number of characters `argument_output` writes.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate. Use `reveal(stdio::argument_length(args))` when a proof needs the function body.

### `stdio::format_accepts`

```click
function format_accepts(s: uint8[], k: uint64, remaining: int32, args: List<VarArg>, state: FormatState) -> Bool
    decreases remaining
{
    if remaining <= 0 {
        match state {
            FormatState::Text => true,
            FormatState::Directive(zero, digits, longs) => false,
        }
    } else {
        match state {
            FormatState::Text =>
                if s[k] == 37u8 {
                    stdio::format_accepts(s, k + 1u64, remaining - 1, args, FormatState::Directive(0u64, 0u64, 0u64))
                } else {
                    stdio::format_accepts(s, k + 1u64, remaining - 1, args, FormatState::Text)
                },
            FormatState::Directive(zero, digits, longs) =>
                if s[k] == 37u8 {
                    if zero == 0u64 and digits == 0u64 and longs == 0u64 {
                        stdio::format_accepts(s, k + 1u64, remaining - 1, args, FormatState::Text)
                    } else {
                        false
                    }
                } else {
                    if s[k] == 48u8 and digits == 0u64 {
                        if longs == 0u64 {
                            stdio::format_accepts(s, k + 1u64, remaining - 1, args, FormatState::Directive(1u64, digits, longs))
                        } else {
                            false
                        }
                    } else {
                        if s[k] >= 48u8 and s[k] <= 57u8 {
                            if longs == 0u64 and digits < 4u64 {
                                stdio::format_accepts(s, k + 1u64, remaining - 1, args, FormatState::Directive(zero, digits + 1u64, longs))
                            } else {
                                false
                            }
                        } else {
                            if s[k] == 108u8 {
                                if longs < 2u64 {
                                    stdio::format_accepts(s, k + 1u64, remaining - 1, args, FormatState::Directive(zero, digits, longs + 1u64))
                                } else {
                                    false
                                }
                            } else {
                                match args {
                                    List::Nil => false,
                                    List::Cons(arg, rest) => match arg {
                                        VarArg::Arg(kind, _) => match kind {
                                            CArgType::Int =>
                                                if longs == 0u64 {
                                                    if s[k] == 100u8 or s[k] == 105u8 {
                                                        stdio::format_accepts(s, k + 1u64, remaining - 1, rest, FormatState::Text)
                                                    } else { false }
                                                } else { false },
                                            CArgType::UInt =>
                                                if longs == 0u64 and s[k] == 117u8 {
                                                    stdio::format_accepts(s, k + 1u64, remaining - 1, rest, FormatState::Text)
                                                } else { false },
                                            CArgType::Long =>
                                                if longs == 1u64 {
                                                    if s[k] == 100u8 or s[k] == 105u8 {
                                                        stdio::format_accepts(s, k + 1u64, remaining - 1, rest, FormatState::Text)
                                                    } else { false }
                                                } else { false },
                                            CArgType::ULong =>
                                                if longs == 1u64 and s[k] == 117u8 {
                                                    stdio::format_accepts(s, k + 1u64, remaining - 1, rest, FormatState::Text)
                                                } else { false },
                                            CArgType::LongLong =>
                                                if longs == 2u64 {
                                                    if s[k] == 100u8 or s[k] == 105u8 {
                                                        stdio::format_accepts(s, k + 1u64, remaining - 1, rest, FormatState::Text)
                                                    } else { false }
                                                } else { false },
                                            CArgType::ULongLong =>
                                                if longs == 2u64 and s[k] == 117u8 {
                                                    stdio::format_accepts(s, k + 1u64, remaining - 1, rest, FormatState::Text)
                                                } else { false },
                                            CArgType::CharPtr => false,
                                            CArgType::ConstCharPtr => false,
                                            CArgType::IntPtr => false,
                                            CArgType::ConstIntPtr => false,
                                        },
                                    },
                                }
                            }
                        }
                    }
                },
        }
    }
}
```

**Meaning:** Whether the `remaining` bytes of the format `s` at `k`, in `state`, are ordinary characters, `%%`, and `%d`, `%i` and `%u` conversions, each with an optional `0` flag, a field width of at most four digits, and an `l` or `ll` length modifier, and whether the C descriptors of `args` match the conversions. `%d` and `%i` read an `int`, or with `l` or `ll` a 64-bit `long` or `long long`; `%u` reads the unsigned type of the same rank. Arguments after those the format converts are ignored (C11 7.21.6.1p2). Both stream contracts require it from `0u64` in `FormatState::Text` together with [`stdarg::well_typed`](#stdargwell_typed).

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate. Use `reveal(stdio::format_accepts(args))` when a proof needs the function body.

### `stdio::format_output`

```click
function format_output(s: uint8[], k: uint64, remaining: int32, args: List<VarArg>, state: FormatState) -> List<uint8>
    decreases remaining
{
    if remaining <= 0 {
        List<uint8>::Nil
    } else {
        match state {
            FormatState::Text =>
                if s[k] == 37u8 {
                    stdio::format_output(s, k + 1u64, remaining - 1, args, FormatState::Directive(0u64, 0u64, 0u64))
                } else {
                    List<uint8>::Cons(s[k], stdio::format_output(s, k + 1u64, remaining - 1, args, FormatState::Text))
                },
            FormatState::Directive(zero, digits, longs) =>
                if s[k] == 37u8 {
                    List<uint8>::Cons(37u8, stdio::format_output(s, k + 1u64, remaining - 1, args, FormatState::Text))
                } else {
                    if s[k] == 48u8 and digits == 0u64 {
                        stdio::format_output(s, k + 1u64, remaining - 1, args, FormatState::Directive(1u64, digits, longs))
                    } else {
                        if s[k] >= 48u8 and s[k] <= 57u8 {
                            stdio::format_output(s, k + 1u64, remaining - 1, args, FormatState::Directive(zero, digits + 1u64, longs))
                        } else {
                            if s[k] == 108u8 {
                                stdio::format_output(s, k + 1u64, remaining - 1, args, FormatState::Directive(zero, digits, longs + 1u64))
                            } else {
                                match args {
                                    List::Nil => List<uint8>::Nil,
                                    List::Cons(arg, rest) => list::append(
                                        stdio::argument_output(arg, stdio::field_width(s, k - longs - digits, digits as int32), zero),
                                        stdio::format_output(s, k + 1u64, remaining - 1, rest, FormatState::Text)),
                                }
                            }
                        }
                    }
                },
        }
    }
}
```

**Meaning:** The characters the format writes, for a format `format_accepts` accepts: each ordinary character, one `%` for `%%`, and `argument_output` for each conversion.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate. Use `reveal(stdio::format_output(args))` when a proof needs the function body.

### `stdio::format_length`

```click
function format_length(s: uint8[], k: uint64, remaining: int32, args: List<VarArg>, state: FormatState, count: int32) -> int32
    decreases remaining
{
    if remaining <= 0 {
        count
    } else {
        match state {
            FormatState::Text =>
                if s[k] == 37u8 {
                    stdio::format_length(s, k + 1u64, remaining - 1, args, FormatState::Directive(0u64, 0u64, 0u64), count)
                } else {
                    stdio::format_length(s, k + 1u64, remaining - 1, args, FormatState::Text, count + 1)
                },
            FormatState::Directive(zero, digits, longs) =>
                if s[k] == 37u8 {
                    stdio::format_length(s, k + 1u64, remaining - 1, args, FormatState::Text, count + 1)
                } else {
                    if s[k] == 48u8 and digits == 0u64 {
                        stdio::format_length(s, k + 1u64, remaining - 1, args, FormatState::Directive(1u64, digits, longs), count)
                    } else {
                        if s[k] >= 48u8 and s[k] <= 57u8 {
                            stdio::format_length(s, k + 1u64, remaining - 1, args, FormatState::Directive(zero, digits + 1u64, longs), count)
                        } else {
                            if s[k] == 108u8 {
                                stdio::format_length(s, k + 1u64, remaining - 1, args, FormatState::Directive(zero, digits, longs + 1u64), count)
                            } else {
                                match args {
                                    List::Nil => count,
                                    List::Cons(arg, rest) => stdio::format_length(s, k + 1u64, remaining - 1, rest,
                                        FormatState::Text,
                                        count + stdio::argument_length(arg, stdio::field_width(s, k - longs - digits, digits as int32))),
                                }
                            }
                        }
                    }
                },
        }
    }
}
```

**Meaning:** `count` plus the number of characters `format_output` writes. The count is carried along, so evaluating it adds to a known value at each step.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate. Use `reveal(stdio::format_length(args))` when a proof needs the function body.

### Decimal formatting

`click::c::stdio` states the characters C's `printf` family writes for an
integer. The `snprintf` contract uses these functions for numeric fields
([formatted output](../language/c.md#formatted-output)). For the 32-bit values
`%u` and `%d` convert, `stdio::decimal_length_eq_2` proves a value has
two digits, while `stdio::pow10_2` evaluates 10 to the power of two.

### `stdio::pow10`

```click
function pow10(e: uint64) -> uint64 {
    (if e == 0u64 { 1u64 } else { 0u64 }) + (if e == 1u64 { 10u64 } else { 0u64 }) + (if e == 2u64 { 100u64 } else { 0u64 }) + (if e == 3u64 { 1000u64 } else { 0u64 }) + (if e == 4u64 { 10000u64 } else { 0u64 }) + (if e == 5u64 { 100000u64 } else { 0u64 }) + (if e == 6u64 { 1000000u64 } else { 0u64 }) + (if e == 7u64 { 10000000u64 } else { 0u64 }) + (if e == 8u64 { 100000000u64 } else { 0u64 }) + (if e == 9u64 { 1000000000u64 } else { 0u64 }) + (if e == 10u64 { 10000000000u64 } else { 0u64 }) + (if e == 11u64 { 100000000000u64 } else { 0u64 }) + (if e == 12u64 { 1000000000000u64 } else { 0u64 }) + (if e == 13u64 { 10000000000000u64 } else { 0u64 }) + (if e == 14u64 { 100000000000000u64 } else { 0u64 }) + (if e == 15u64 { 1000000000000000u64 } else { 0u64 }) + (if e == 16u64 { 10000000000000000u64 } else { 0u64 }) + (if e == 17u64 { 100000000000000000u64 } else { 0u64 }) + (if e == 18u64 { 1000000000000000000u64 } else { 0u64 }) + (if e == 19u64 { 10000000000000000000u64 } else { 0u64 })
}
```

**Meaning:** `10` to the power `e` for `e < 20`, the exponents a 64-bit value's digits use.

**Kind:** function. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate. Use `reveal(stdio::pow10(args))` when a proof needs the function body.

### `stdio::decimal_length`

```click
function decimal_length(v: uint64) -> uint64 {
    1u64 + (if v < 10u64 { 0u64 } else { 1u64 }) + (if v < 100u64 { 0u64 } else { 1u64 }) + (if v < 1000u64 { 0u64 } else { 1u64 }) + (if v < 10000u64 { 0u64 } else { 1u64 }) + (if v < 100000u64 { 0u64 } else { 1u64 }) + (if v < 1000000u64 { 0u64 } else { 1u64 }) + (if v < 10000000u64 { 0u64 } else { 1u64 }) + (if v < 100000000u64 { 0u64 } else { 1u64 }) + (if v < 1000000000u64 { 0u64 } else { 1u64 }) + (if v < 10000000000u64 { 0u64 } else { 1u64 }) + (if v < 100000000000u64 { 0u64 } else { 1u64 }) + (if v < 1000000000000u64 { 0u64 } else { 1u64 }) + (if v < 10000000000000u64 { 0u64 } else { 1u64 }) + (if v < 100000000000000u64 { 0u64 } else { 1u64 }) + (if v < 1000000000000000u64 { 0u64 } else { 1u64 }) + (if v < 10000000000000000u64 { 0u64 } else { 1u64 }) + (if v < 100000000000000000u64 { 0u64 } else { 1u64 }) + (if v < 1000000000000000000u64 { 0u64 } else { 1u64 }) + (if v < 10000000000000000000u64 { 0u64 } else { 1u64 })
}
```

**Meaning:** The number of decimal digits `printf` writes for `v`: one for `v < 10`, so zero has one digit.

**Kind:** function. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate. Use `reveal(stdio::decimal_length(args))` when a proof needs the function body.

### `stdio::decimal_digit`

```click
function decimal_digit(v: uint64, k: uint64) -> uint8 {
    if k < stdio::decimal_length(v) {
        (48u64 + v / stdio::pow10(stdio::decimal_length(v) - 1u64 - k) % 10u64) as uint8
    } else {
        48u8
    }
}
```

**Meaning:** The ASCII character of `v`'s `k`th decimal digit, counting from the most significant. Past the last digit, at `k >= stdio::decimal_length(v)`, it is `'0'` (`48u8`), so the function is total. Unfolding it owes nothing: specification `/` and `%` are total, so the digit's division by `stdio::pow10(...)` needs no nonzero premise.

**Kind:** function. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate. Use `reveal(stdio::decimal_digit(args))` when a proof needs the function body.

### `stdio::padded_length`

```click
function padded_length(v: uint64, width: uint64) -> uint64 {
    if stdio::decimal_length(v) < width { width } else { stdio::decimal_length(v) }
}
```

**Meaning:** The characters `%Nu` writes for `v` in a field of width `N`: the field width, or `v`'s digits when they are wider.

**Kind:** function. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate. Use `reveal(stdio::padded_length(args))` when a proof needs the function body.

### `stdio::padded_digit`

```click
function padded_digit(v: uint64, width: uint64, pad: uint8, k: uint64) -> uint8 {
    if to_integer(k) < to_integer(stdio::padded_length(v, width) - stdio::decimal_length(v)) {
        pad
    } else {
        stdio::decimal_digit(v, k - (stdio::padded_length(v, width) - stdio::decimal_length(v)))
    }
}
```

**Meaning:** The `k`th character of `v` in a field of `width`: `pad` (`'0'` for a `0` flag, `' '` otherwise) before the digits.

**Kind:** function. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate. Use `reveal(stdio::padded_digit(args))` when a proof needs the function body.

### `stdio::magnitude`

```click
function magnitude(v: int32) -> uint64 {
    if v < 0 { (0i64 - v as int64) as uint64 } else { v as uint64 }
}
```

**Meaning:** The magnitude of an `int`, exact even for `INT_MIN`.

**Kind:** function. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate. Use `reveal(stdio::magnitude(args))` when a proof needs the function body.

### `stdio::signed_length`

```click
function signed_length(v: int32) -> uint64 {
    if v < 0 { 1u64 + stdio::decimal_length(stdio::magnitude(v)) } else { stdio::decimal_length(stdio::magnitude(v)) }
}
```

**Meaning:** The number of characters `%d` writes for `v`: its digits, after a `-` when it is negative.

**Kind:** function. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate. Use `reveal(stdio::signed_length(args))` when a proof needs the function body.

### `stdio::signed_digit`

```click
function signed_digit(v: int32, k: uint64) -> uint8 {
    if v < 0 {
        if k == 0u64 { 45u8 } else { stdio::decimal_digit(stdio::magnitude(v), k - 1u64) }
    } else {
        stdio::decimal_digit(stdio::magnitude(v), k)
    }
}
```

**Meaning:** The `k`th character `%d` writes for `v`: a `-` first when it is negative, then the digits of its magnitude.

**Kind:** function. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate. Use `reveal(stdio::signed_digit(args))` when a proof needs the function body.

### `stdio::pow10_0`

```click
theorem pow10_0() {
    ensures stdio::pow10(0u64) == 1u64 by {
        reveal(stdio::pow10(0u64));
        close();
    }
}
```

**Meaning:** Evaluates `stdio::pow10` at `0`.

**Kind:** theorem. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate.

### `stdio::pow10_1`

```click
theorem pow10_1() {
    ensures stdio::pow10(1u64) == 10u64 by {
        reveal(stdio::pow10(1u64));
        close();
    }
}
```

**Meaning:** Evaluates `stdio::pow10` at `1`.

**Kind:** theorem. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate.

### `stdio::pow10_2`

```click
theorem pow10_2() {
    ensures stdio::pow10(2u64) == 100u64 by {
        reveal(stdio::pow10(2u64));
        close();
    }
}
```

**Meaning:** Evaluates `stdio::pow10` at `2`.

**Kind:** theorem. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate.

### `stdio::pow10_3`

```click
theorem pow10_3() {
    ensures stdio::pow10(3u64) == 1000u64 by {
        reveal(stdio::pow10(3u64));
        close();
    }
}
```

**Meaning:** Evaluates `stdio::pow10` at `3`.

**Kind:** theorem. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate.

### `stdio::pow10_4`

```click
theorem pow10_4() {
    ensures stdio::pow10(4u64) == 10000u64 by {
        reveal(stdio::pow10(4u64));
        close();
    }
}
```

**Meaning:** Evaluates `stdio::pow10` at `4`.

**Kind:** theorem. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate.

### `stdio::pow10_5`

```click
theorem pow10_5() {
    ensures stdio::pow10(5u64) == 100000u64 by {
        reveal(stdio::pow10(5u64));
        close();
    }
}
```

**Meaning:** Evaluates `stdio::pow10` at `5`.

**Kind:** theorem. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate.

### `stdio::pow10_6`

```click
theorem pow10_6() {
    ensures stdio::pow10(6u64) == 1000000u64 by {
        reveal(stdio::pow10(6u64));
        close();
    }
}
```

**Meaning:** Evaluates `stdio::pow10` at `6`.

**Kind:** theorem. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate.

### `stdio::pow10_7`

```click
theorem pow10_7() {
    ensures stdio::pow10(7u64) == 10000000u64 by {
        reveal(stdio::pow10(7u64));
        close();
    }
}
```

**Meaning:** Evaluates `stdio::pow10` at `7`.

**Kind:** theorem. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate.

### `stdio::pow10_8`

```click
theorem pow10_8() {
    ensures stdio::pow10(8u64) == 100000000u64 by {
        reveal(stdio::pow10(8u64));
        close();
    }
}
```

**Meaning:** Evaluates `stdio::pow10` at `8`.

**Kind:** theorem. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate.

### `stdio::pow10_9`

```click
theorem pow10_9() {
    ensures stdio::pow10(9u64) == 1000000000u64 by {
        reveal(stdio::pow10(9u64));
        close();
    }
}
```

**Meaning:** Evaluates `stdio::pow10` at `9`.

**Kind:** theorem. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate.

### `stdio::pow10_nonzero`

```click
theorem pow10_nonzero(e: uint64) {
    requires e < 20u64;
    ensures stdio::pow10(e) != 0u64 by {
        if e == 19u64 {
            rewrite(e, 19u64);
            reveal(stdio::pow10(19u64));
            close();
        } else {
            have to_integer(e) <= 20 - 1 by { apply(integer::le_sub_one_of_lt(to_integer(e), 20)); }
            have e < 19u64 by { apply(integer::lt_of_le_of_ne(to_integer(e), 19)); }
            if e == 18u64 {
                rewrite(e, 18u64);
                reveal(stdio::pow10(18u64));
                close();
            } else {
                have to_integer(e) <= 19 - 1 by { apply(integer::le_sub_one_of_lt(to_integer(e), 19)); }
                have e < 18u64 by { apply(integer::lt_of_le_of_ne(to_integer(e), 18)); }
                if e == 17u64 {
                    rewrite(e, 17u64);
                    reveal(stdio::pow10(17u64));
                    close();
                } else {
                    have to_integer(e) <= 18 - 1 by { apply(integer::le_sub_one_of_lt(to_integer(e), 18)); }
                    have e < 17u64 by { apply(integer::lt_of_le_of_ne(to_integer(e), 17)); }
                    if e == 16u64 {
                        rewrite(e, 16u64);
                        reveal(stdio::pow10(16u64));
                        close();
                    } else {
                        have to_integer(e) <= 17 - 1 by { apply(integer::le_sub_one_of_lt(to_integer(e), 17)); }
                        have e < 16u64 by { apply(integer::lt_of_le_of_ne(to_integer(e), 16)); }
                        if e == 15u64 {
                            rewrite(e, 15u64);
                            reveal(stdio::pow10(15u64));
                            close();
                        } else {
                            have to_integer(e) <= 16 - 1 by { apply(integer::le_sub_one_of_lt(to_integer(e), 16)); }
                            have e < 15u64 by { apply(integer::lt_of_le_of_ne(to_integer(e), 15)); }
                            if e == 14u64 {
                                rewrite(e, 14u64);
                                reveal(stdio::pow10(14u64));
                                close();
                            } else {
                                have to_integer(e) <= 15 - 1 by { apply(integer::le_sub_one_of_lt(to_integer(e), 15)); }
                                have e < 14u64 by { apply(integer::lt_of_le_of_ne(to_integer(e), 14)); }
                                if e == 13u64 {
                                    rewrite(e, 13u64);
                                    reveal(stdio::pow10(13u64));
                                    close();
                                } else {
                                    have to_integer(e) <= 14 - 1 by { apply(integer::le_sub_one_of_lt(to_integer(e), 14)); }
                                    have e < 13u64 by { apply(integer::lt_of_le_of_ne(to_integer(e), 13)); }
                                    if e == 12u64 {
                                        rewrite(e, 12u64);
                                        reveal(stdio::pow10(12u64));
                                        close();
                                    } else {
                                        have to_integer(e) <= 13 - 1 by { apply(integer::le_sub_one_of_lt(to_integer(e), 13)); }
                                        have e < 12u64 by { apply(integer::lt_of_le_of_ne(to_integer(e), 12)); }
                                        if e == 11u64 {
                                            rewrite(e, 11u64);
                                            reveal(stdio::pow10(11u64));
                                            close();
                                        } else {
                                            have to_integer(e) <= 12 - 1 by { apply(integer::le_sub_one_of_lt(to_integer(e), 12)); }
                                            have e < 11u64 by { apply(integer::lt_of_le_of_ne(to_integer(e), 11)); }
                                            if e == 10u64 {
                                                rewrite(e, 10u64);
                                                reveal(stdio::pow10(10u64));
                                                close();
                                            } else {
                                                have to_integer(e) <= 11 - 1 by { apply(integer::le_sub_one_of_lt(to_integer(e), 11)); }
                                                have e < 10u64 by { apply(integer::lt_of_le_of_ne(to_integer(e), 10)); }
                                                if e == 9u64 {
                                                    rewrite(e, 9u64);
                                                    apply(stdio::pow10_9());
                                                    rewrite(stdio::pow10(9u64), 1000000000u64);
                                                    close();
                                                } else {
                                                    have to_integer(e) <= 10 - 1 by { apply(integer::le_sub_one_of_lt(to_integer(e), 10)); }
                                                    have e < 9u64 by { apply(integer::lt_of_le_of_ne(to_integer(e), 9)); }
                                                    if e == 8u64 {
                                                        rewrite(e, 8u64);
                                                        apply(stdio::pow10_8());
                                                        rewrite(stdio::pow10(8u64), 100000000u64);
                                                        close();
                                                    } else {
                                                        have to_integer(e) <= 9 - 1 by { apply(integer::le_sub_one_of_lt(to_integer(e), 9)); }
                                                        have e < 8u64 by { apply(integer::lt_of_le_of_ne(to_integer(e), 8)); }
                                                        if e == 7u64 {
                                                            rewrite(e, 7u64);
                                                            apply(stdio::pow10_7());
                                                            rewrite(stdio::pow10(7u64), 10000000u64);
                                                            close();
                                                        } else {
                                                            have to_integer(e) <= 8 - 1 by { apply(integer::le_sub_one_of_lt(to_integer(e), 8)); }
                                                            have e < 7u64 by { apply(integer::lt_of_le_of_ne(to_integer(e), 7)); }
                                                            if e == 6u64 {
                                                                rewrite(e, 6u64);
                                                                apply(stdio::pow10_6());
                                                                rewrite(stdio::pow10(6u64), 1000000u64);
                                                                close();
                                                            } else {
                                                                have to_integer(e) <= 7 - 1 by { apply(integer::le_sub_one_of_lt(to_integer(e), 7)); }
                                                                have e < 6u64 by { apply(integer::lt_of_le_of_ne(to_integer(e), 6)); }
                                                                if e == 5u64 {
                                                                    rewrite(e, 5u64);
                                                                    apply(stdio::pow10_5());
                                                                    rewrite(stdio::pow10(5u64), 100000u64);
                                                                    close();
                                                                } else {
                                                                    have to_integer(e) <= 6 - 1 by { apply(integer::le_sub_one_of_lt(to_integer(e), 6)); }
                                                                    have e < 5u64 by { apply(integer::lt_of_le_of_ne(to_integer(e), 5)); }
                                                                    if e == 4u64 {
                                                                        rewrite(e, 4u64);
                                                                        apply(stdio::pow10_4());
                                                                        rewrite(stdio::pow10(4u64), 10000u64);
                                                                        close();
                                                                    } else {
                                                                        have to_integer(e) <= 5 - 1 by { apply(integer::le_sub_one_of_lt(to_integer(e), 5)); }
                                                                        have e < 4u64 by { apply(integer::lt_of_le_of_ne(to_integer(e), 4)); }
                                                                        if e == 3u64 {
                                                                            rewrite(e, 3u64);
                                                                            apply(stdio::pow10_3());
                                                                            rewrite(stdio::pow10(3u64), 1000u64);
                                                                            close();
                                                                        } else {
                                                                            have to_integer(e) <= 4 - 1 by { apply(integer::le_sub_one_of_lt(to_integer(e), 4)); }
                                                                            have e < 3u64 by { apply(integer::lt_of_le_of_ne(to_integer(e), 3)); }
                                                                            if e == 2u64 {
                                                                                rewrite(e, 2u64);
                                                                                apply(stdio::pow10_2());
                                                                                rewrite(stdio::pow10(2u64), 100u64);
                                                                                close();
                                                                            } else {
                                                                                have to_integer(e) <= 3 - 1 by { apply(integer::le_sub_one_of_lt(to_integer(e), 3)); }
                                                                                have e < 2u64 by { apply(integer::lt_of_le_of_ne(to_integer(e), 2)); }
                                                                                if e == 1u64 {
                                                                                    rewrite(e, 1u64);
                                                                                    apply(stdio::pow10_1());
                                                                                    rewrite(stdio::pow10(1u64), 10u64);
                                                                                    close();
                                                                                } else {
                                                                                    have to_integer(e) <= 2 - 1 by { apply(integer::le_sub_one_of_lt(to_integer(e), 2)); }
                                                                                    have e < 1u64 by { apply(integer::lt_of_le_of_ne(to_integer(e), 1)); }
                                                                                    have e <= 0u64 by { deduce(e < 1u64); }
                                                                                    have 0u64 <= e by { close(); }
                                                                                    have e == 0u64 by { deduce(0u64 <= e, e <= 0u64); }
                                                                                    rewrite(e, 0u64);
                                                                                    apply(stdio::pow10_0());
                                                                                    rewrite(stdio::pow10(0u64), 1u64);
                                                                                    close();
                                                                                }
                                                                            }
                                                                        }
                                                                    }
                                                                }
                                                            }
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}
```

**Meaning:** Every exponent below 20, the exponents of a 64-bit value's digits, has a nonzero power of ten.

**Kind:** theorem. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate.

### `stdio::decimal_length_eq_1`

```click
theorem decimal_length_eq_1(v: uint64) {
    requires v < 10u64;
    ensures stdio::decimal_length(v) == 1u64 by {
        apply(integer::uint64_lt_of_lt_of_le(v, 10u64, 100u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 10u64, 1000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 10u64, 10000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 10u64, 100000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 10u64, 1000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 10u64, 10000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 10u64, 100000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 10u64, 1000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 10u64, 10000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 10u64, 100000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 10u64, 1000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 10u64, 10000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 10u64, 100000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 10u64, 1000000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 10u64, 10000000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 10u64, 100000000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 10u64, 1000000000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 10u64, 10000000000000000000u64));

        have (if v < 10u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 100u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 1000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 10000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 100000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 1000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 10000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 100000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 1000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 10000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 100000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 1000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 10000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 100000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 1000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 10000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 100000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 1000000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 10000000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        reveal(stdio::decimal_length(v));
        close();
    }
}
```

**Meaning:** A value with 1 decimal digit has `stdio::decimal_length` 1.

**Kind:** theorem. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate.

### `stdio::decimal_length_eq_2`

```click
theorem decimal_length_eq_2(v: uint64) {
    requires 10u64 <= v;
    requires v < 100u64;
    ensures stdio::decimal_length(v) == 2u64 by {
        have not (v < 10u64) by { close(); }
        apply(integer::uint64_lt_of_lt_of_le(v, 100u64, 1000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 100u64, 10000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 100u64, 100000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 100u64, 1000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 100u64, 10000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 100u64, 100000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 100u64, 1000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 100u64, 10000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 100u64, 100000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 100u64, 1000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 100u64, 10000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 100u64, 100000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 100u64, 1000000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 100u64, 10000000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 100u64, 100000000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 100u64, 1000000000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 100u64, 10000000000000000000u64));

        have (if v < 10u64 { 0u64 } else { 1u64 }) == 1u64 by { close(); }
        have (if v < 100u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 1000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 10000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 100000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 1000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 10000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 100000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 1000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 10000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 100000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 1000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 10000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 100000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 1000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 10000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 100000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 1000000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 10000000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        reveal(stdio::decimal_length(v));
        close();
    }
}
```

**Meaning:** A value with 2 decimal digits has `stdio::decimal_length` 2.

**Kind:** theorem. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate.

### `stdio::decimal_length_eq_3`

```click
theorem decimal_length_eq_3(v: uint64) {
    requires 100u64 <= v;
    requires v < 1000u64;
    ensures stdio::decimal_length(v) == 3u64 by {
        have not (v < 10u64) by { apply(integer::uint64_le_trans(10u64, 100u64, v)); close(); }
        have not (v < 100u64) by { close(); }
        apply(integer::uint64_lt_of_lt_of_le(v, 1000u64, 10000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 1000u64, 100000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 1000u64, 1000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 1000u64, 10000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 1000u64, 100000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 1000u64, 1000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 1000u64, 10000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 1000u64, 100000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 1000u64, 1000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 1000u64, 10000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 1000u64, 100000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 1000u64, 1000000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 1000u64, 10000000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 1000u64, 100000000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 1000u64, 1000000000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 1000u64, 10000000000000000000u64));

        have (if v < 10u64 { 0u64 } else { 1u64 }) == 1u64 by { close(); }
        have (if v < 100u64 { 0u64 } else { 1u64 }) == 1u64 by { close(); }
        have (if v < 1000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 10000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 100000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 1000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 10000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 100000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 1000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 10000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 100000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 1000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 10000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 100000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 1000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 10000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 100000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 1000000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 10000000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        reveal(stdio::decimal_length(v));
        close();
    }
}
```

**Meaning:** A value with 3 decimal digits has `stdio::decimal_length` 3.

**Kind:** theorem. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate.

### `stdio::decimal_length_eq_4`

```click
theorem decimal_length_eq_4(v: uint64) {
    requires 1000u64 <= v;
    requires v < 10000u64;
    ensures stdio::decimal_length(v) == 4u64 by {
        have not (v < 10u64) by { apply(integer::uint64_le_trans(10u64, 1000u64, v)); close(); }
        have not (v < 100u64) by { apply(integer::uint64_le_trans(100u64, 1000u64, v)); close(); }
        have not (v < 1000u64) by { close(); }
        apply(integer::uint64_lt_of_lt_of_le(v, 10000u64, 100000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 10000u64, 1000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 10000u64, 10000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 10000u64, 100000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 10000u64, 1000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 10000u64, 10000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 10000u64, 100000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 10000u64, 1000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 10000u64, 10000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 10000u64, 100000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 10000u64, 1000000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 10000u64, 10000000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 10000u64, 100000000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 10000u64, 1000000000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 10000u64, 10000000000000000000u64));

        have (if v < 10u64 { 0u64 } else { 1u64 }) == 1u64 by { close(); }
        have (if v < 100u64 { 0u64 } else { 1u64 }) == 1u64 by { close(); }
        have (if v < 1000u64 { 0u64 } else { 1u64 }) == 1u64 by { close(); }
        have (if v < 10000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 100000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 1000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 10000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 100000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 1000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 10000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 100000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 1000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 10000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 100000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 1000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 10000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 100000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 1000000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 10000000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        reveal(stdio::decimal_length(v));
        close();
    }
}
```

**Meaning:** A value with 4 decimal digits has `stdio::decimal_length` 4.

**Kind:** theorem. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate.

### `stdio::decimal_length_eq_5`

```click
theorem decimal_length_eq_5(v: uint64) {
    requires 10000u64 <= v;
    requires v < 100000u64;
    ensures stdio::decimal_length(v) == 5u64 by {
        have not (v < 10u64) by { apply(integer::uint64_le_trans(10u64, 10000u64, v)); close(); }
        have not (v < 100u64) by { apply(integer::uint64_le_trans(100u64, 10000u64, v)); close(); }
        have not (v < 1000u64) by { apply(integer::uint64_le_trans(1000u64, 10000u64, v)); close(); }
        have not (v < 10000u64) by { close(); }
        apply(integer::uint64_lt_of_lt_of_le(v, 100000u64, 1000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 100000u64, 10000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 100000u64, 100000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 100000u64, 1000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 100000u64, 10000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 100000u64, 100000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 100000u64, 1000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 100000u64, 10000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 100000u64, 100000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 100000u64, 1000000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 100000u64, 10000000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 100000u64, 100000000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 100000u64, 1000000000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 100000u64, 10000000000000000000u64));

        have (if v < 10u64 { 0u64 } else { 1u64 }) == 1u64 by { close(); }
        have (if v < 100u64 { 0u64 } else { 1u64 }) == 1u64 by { close(); }
        have (if v < 1000u64 { 0u64 } else { 1u64 }) == 1u64 by { close(); }
        have (if v < 10000u64 { 0u64 } else { 1u64 }) == 1u64 by { close(); }
        have (if v < 100000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 1000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 10000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 100000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 1000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 10000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 100000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 1000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 10000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 100000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 1000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 10000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 100000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 1000000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 10000000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        reveal(stdio::decimal_length(v));
        close();
    }
}
```

**Meaning:** A value with 5 decimal digits has `stdio::decimal_length` 5.

**Kind:** theorem. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate.

### `stdio::decimal_length_eq_6`

```click
theorem decimal_length_eq_6(v: uint64) {
    requires 100000u64 <= v;
    requires v < 1000000u64;
    ensures stdio::decimal_length(v) == 6u64 by {
        have not (v < 10u64) by { apply(integer::uint64_le_trans(10u64, 100000u64, v)); close(); }
        have not (v < 100u64) by { apply(integer::uint64_le_trans(100u64, 100000u64, v)); close(); }
        have not (v < 1000u64) by { apply(integer::uint64_le_trans(1000u64, 100000u64, v)); close(); }
        have not (v < 10000u64) by { apply(integer::uint64_le_trans(10000u64, 100000u64, v)); close(); }
        have not (v < 100000u64) by { close(); }
        apply(integer::uint64_lt_of_lt_of_le(v, 1000000u64, 10000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 1000000u64, 100000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 1000000u64, 1000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 1000000u64, 10000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 1000000u64, 100000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 1000000u64, 1000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 1000000u64, 10000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 1000000u64, 100000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 1000000u64, 1000000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 1000000u64, 10000000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 1000000u64, 100000000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 1000000u64, 1000000000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 1000000u64, 10000000000000000000u64));

        have (if v < 10u64 { 0u64 } else { 1u64 }) == 1u64 by { close(); }
        have (if v < 100u64 { 0u64 } else { 1u64 }) == 1u64 by { close(); }
        have (if v < 1000u64 { 0u64 } else { 1u64 }) == 1u64 by { close(); }
        have (if v < 10000u64 { 0u64 } else { 1u64 }) == 1u64 by { close(); }
        have (if v < 100000u64 { 0u64 } else { 1u64 }) == 1u64 by { close(); }
        have (if v < 1000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 10000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 100000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 1000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 10000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 100000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 1000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 10000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 100000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 1000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 10000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 100000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 1000000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 10000000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        reveal(stdio::decimal_length(v));
        close();
    }
}
```

**Meaning:** A value with 6 decimal digits has `stdio::decimal_length` 6.

**Kind:** theorem. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate.

### `stdio::decimal_length_eq_7`

```click
theorem decimal_length_eq_7(v: uint64) {
    requires 1000000u64 <= v;
    requires v < 10000000u64;
    ensures stdio::decimal_length(v) == 7u64 by {
        have not (v < 10u64) by { apply(integer::uint64_le_trans(10u64, 1000000u64, v)); close(); }
        have not (v < 100u64) by { apply(integer::uint64_le_trans(100u64, 1000000u64, v)); close(); }
        have not (v < 1000u64) by { apply(integer::uint64_le_trans(1000u64, 1000000u64, v)); close(); }
        have not (v < 10000u64) by { apply(integer::uint64_le_trans(10000u64, 1000000u64, v)); close(); }
        have not (v < 100000u64) by { apply(integer::uint64_le_trans(100000u64, 1000000u64, v)); close(); }
        have not (v < 1000000u64) by { close(); }
        apply(integer::uint64_lt_of_lt_of_le(v, 10000000u64, 100000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 10000000u64, 1000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 10000000u64, 10000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 10000000u64, 100000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 10000000u64, 1000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 10000000u64, 10000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 10000000u64, 100000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 10000000u64, 1000000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 10000000u64, 10000000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 10000000u64, 100000000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 10000000u64, 1000000000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 10000000u64, 10000000000000000000u64));

        have (if v < 10u64 { 0u64 } else { 1u64 }) == 1u64 by { close(); }
        have (if v < 100u64 { 0u64 } else { 1u64 }) == 1u64 by { close(); }
        have (if v < 1000u64 { 0u64 } else { 1u64 }) == 1u64 by { close(); }
        have (if v < 10000u64 { 0u64 } else { 1u64 }) == 1u64 by { close(); }
        have (if v < 100000u64 { 0u64 } else { 1u64 }) == 1u64 by { close(); }
        have (if v < 1000000u64 { 0u64 } else { 1u64 }) == 1u64 by { close(); }
        have (if v < 10000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 100000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 1000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 10000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 100000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 1000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 10000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 100000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 1000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 10000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 100000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 1000000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 10000000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        reveal(stdio::decimal_length(v));
        close();
    }
}
```

**Meaning:** A value with 7 decimal digits has `stdio::decimal_length` 7.

**Kind:** theorem. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate.

### `stdio::decimal_length_eq_8`

```click
theorem decimal_length_eq_8(v: uint64) {
    requires 10000000u64 <= v;
    requires v < 100000000u64;
    ensures stdio::decimal_length(v) == 8u64 by {
        have not (v < 10u64) by { apply(integer::uint64_le_trans(10u64, 10000000u64, v)); close(); }
        have not (v < 100u64) by { apply(integer::uint64_le_trans(100u64, 10000000u64, v)); close(); }
        have not (v < 1000u64) by { apply(integer::uint64_le_trans(1000u64, 10000000u64, v)); close(); }
        have not (v < 10000u64) by { apply(integer::uint64_le_trans(10000u64, 10000000u64, v)); close(); }
        have not (v < 100000u64) by { apply(integer::uint64_le_trans(100000u64, 10000000u64, v)); close(); }
        have not (v < 1000000u64) by { apply(integer::uint64_le_trans(1000000u64, 10000000u64, v)); close(); }
        have not (v < 10000000u64) by { close(); }
        apply(integer::uint64_lt_of_lt_of_le(v, 100000000u64, 1000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 100000000u64, 10000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 100000000u64, 100000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 100000000u64, 1000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 100000000u64, 10000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 100000000u64, 100000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 100000000u64, 1000000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 100000000u64, 10000000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 100000000u64, 100000000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 100000000u64, 1000000000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 100000000u64, 10000000000000000000u64));

        have (if v < 10u64 { 0u64 } else { 1u64 }) == 1u64 by { close(); }
        have (if v < 100u64 { 0u64 } else { 1u64 }) == 1u64 by { close(); }
        have (if v < 1000u64 { 0u64 } else { 1u64 }) == 1u64 by { close(); }
        have (if v < 10000u64 { 0u64 } else { 1u64 }) == 1u64 by { close(); }
        have (if v < 100000u64 { 0u64 } else { 1u64 }) == 1u64 by { close(); }
        have (if v < 1000000u64 { 0u64 } else { 1u64 }) == 1u64 by { close(); }
        have (if v < 10000000u64 { 0u64 } else { 1u64 }) == 1u64 by { close(); }
        have (if v < 100000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 1000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 10000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 100000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 1000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 10000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 100000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 1000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 10000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 100000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 1000000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 10000000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        reveal(stdio::decimal_length(v));
        close();
    }
}
```

**Meaning:** A value with 8 decimal digits has `stdio::decimal_length` 8.

**Kind:** theorem. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate.

### `stdio::decimal_length_eq_9`

```click
theorem decimal_length_eq_9(v: uint64) {
    requires 100000000u64 <= v;
    requires v < 1000000000u64;
    ensures stdio::decimal_length(v) == 9u64 by {
        have not (v < 10u64) by { apply(integer::uint64_le_trans(10u64, 100000000u64, v)); close(); }
        have not (v < 100u64) by { apply(integer::uint64_le_trans(100u64, 100000000u64, v)); close(); }
        have not (v < 1000u64) by { apply(integer::uint64_le_trans(1000u64, 100000000u64, v)); close(); }
        have not (v < 10000u64) by { apply(integer::uint64_le_trans(10000u64, 100000000u64, v)); close(); }
        have not (v < 100000u64) by { apply(integer::uint64_le_trans(100000u64, 100000000u64, v)); close(); }
        have not (v < 1000000u64) by { apply(integer::uint64_le_trans(1000000u64, 100000000u64, v)); close(); }
        have not (v < 10000000u64) by { apply(integer::uint64_le_trans(10000000u64, 100000000u64, v)); close(); }
        have not (v < 100000000u64) by { close(); }
        apply(integer::uint64_lt_of_lt_of_le(v, 1000000000u64, 10000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 1000000000u64, 100000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 1000000000u64, 1000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 1000000000u64, 10000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 1000000000u64, 100000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 1000000000u64, 1000000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 1000000000u64, 10000000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 1000000000u64, 100000000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 1000000000u64, 1000000000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 1000000000u64, 10000000000000000000u64));

        have (if v < 10u64 { 0u64 } else { 1u64 }) == 1u64 by { close(); }
        have (if v < 100u64 { 0u64 } else { 1u64 }) == 1u64 by { close(); }
        have (if v < 1000u64 { 0u64 } else { 1u64 }) == 1u64 by { close(); }
        have (if v < 10000u64 { 0u64 } else { 1u64 }) == 1u64 by { close(); }
        have (if v < 100000u64 { 0u64 } else { 1u64 }) == 1u64 by { close(); }
        have (if v < 1000000u64 { 0u64 } else { 1u64 }) == 1u64 by { close(); }
        have (if v < 10000000u64 { 0u64 } else { 1u64 }) == 1u64 by { close(); }
        have (if v < 100000000u64 { 0u64 } else { 1u64 }) == 1u64 by { close(); }
        have (if v < 1000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 10000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 100000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 1000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 10000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 100000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 1000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 10000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 100000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 1000000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 10000000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        reveal(stdio::decimal_length(v));
        close();
    }
}
```

**Meaning:** A value with 9 decimal digits has `stdio::decimal_length` 9.

**Kind:** theorem. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate.

### `stdio::decimal_length_eq_10`

```click
theorem decimal_length_eq_10(v: uint64) {
    requires 1000000000u64 <= v;
    requires v < 10000000000u64;
    ensures stdio::decimal_length(v) == 10u64 by {
        have not (v < 10u64) by { apply(integer::uint64_le_trans(10u64, 1000000000u64, v)); close(); }
        have not (v < 100u64) by { apply(integer::uint64_le_trans(100u64, 1000000000u64, v)); close(); }
        have not (v < 1000u64) by { apply(integer::uint64_le_trans(1000u64, 1000000000u64, v)); close(); }
        have not (v < 10000u64) by { apply(integer::uint64_le_trans(10000u64, 1000000000u64, v)); close(); }
        have not (v < 100000u64) by { apply(integer::uint64_le_trans(100000u64, 1000000000u64, v)); close(); }
        have not (v < 1000000u64) by { apply(integer::uint64_le_trans(1000000u64, 1000000000u64, v)); close(); }
        have not (v < 10000000u64) by { apply(integer::uint64_le_trans(10000000u64, 1000000000u64, v)); close(); }
        have not (v < 100000000u64) by { apply(integer::uint64_le_trans(100000000u64, 1000000000u64, v)); close(); }
        have not (v < 1000000000u64) by { close(); }
        apply(integer::uint64_lt_of_lt_of_le(v, 10000000000u64, 100000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 10000000000u64, 1000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 10000000000u64, 10000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 10000000000u64, 100000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 10000000000u64, 1000000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 10000000000u64, 10000000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 10000000000u64, 100000000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 10000000000u64, 1000000000000000000u64));
        apply(integer::uint64_lt_of_lt_of_le(v, 10000000000u64, 10000000000000000000u64));

        have (if v < 10u64 { 0u64 } else { 1u64 }) == 1u64 by { close(); }
        have (if v < 100u64 { 0u64 } else { 1u64 }) == 1u64 by { close(); }
        have (if v < 1000u64 { 0u64 } else { 1u64 }) == 1u64 by { close(); }
        have (if v < 10000u64 { 0u64 } else { 1u64 }) == 1u64 by { close(); }
        have (if v < 100000u64 { 0u64 } else { 1u64 }) == 1u64 by { close(); }
        have (if v < 1000000u64 { 0u64 } else { 1u64 }) == 1u64 by { close(); }
        have (if v < 10000000u64 { 0u64 } else { 1u64 }) == 1u64 by { close(); }
        have (if v < 100000000u64 { 0u64 } else { 1u64 }) == 1u64 by { close(); }
        have (if v < 1000000000u64 { 0u64 } else { 1u64 }) == 1u64 by { close(); }
        have (if v < 10000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 100000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 1000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 10000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 100000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 1000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 10000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 100000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 1000000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        have (if v < 10000000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { close(); }
        reveal(stdio::decimal_length(v));
        close();
    }
}
```

**Meaning:** A value with 10 decimal digits has `stdio::decimal_length` 10.

**Kind:** theorem. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate.

### `stdio::decimal_digit_power_nonzero`

```click
theorem decimal_digit_power_nonzero(v: uint64, k: uint64) {
    requires k < stdio::decimal_length(v);
    ensures stdio::pow10(stdio::decimal_length(v) - 1u64 - k) != 0u64 by {
        have stdio::decimal_length(v) <= 20u64 by {
            reveal(stdio::decimal_length(v));
            close();
        }
        have (stdio::decimal_length(v) - 1u64 - k) as uint64 < 20u64 by { close(); }
        apply(stdio::pow10_nonzero(stdio::decimal_length(v) - 1u64 - k));
    }
}
```

**Meaning:** Where `k` names one of `v`'s digits, the power of ten that selects it is nonzero, so the digit's division by it is an ordinary quotient rather than the opaque quotient by zero.

**Kind:** theorem. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate.

### `stdio::decimal_digit_of_length`

```click
theorem decimal_digit_of_length(v: uint64, n: uint64, k: uint64) {
    requires stdio::decimal_length(v) == n;
    requires k < n;
    ensures stdio::decimal_digit(v, k) == (48u64 + v / stdio::pow10(n - 1u64 - k) % 10u64) as uint8 by {
        reveal(stdio::decimal_digit(v, k));
        rewrite(stdio::decimal_digit(v, k),
            if k < stdio::decimal_length(v) {
                (48u64 + v / stdio::pow10(stdio::decimal_length(v) - 1u64 - k) % 10u64) as uint8
            } else { 48u8 }
        );
        rewrite(stdio::decimal_length(v), n);
        deduce(k < n);
    }
}
```

**Meaning:** Rewrites digit `k < n` of a value whose length is known to be `n` to `48 + v / 10^(n-1-k) % 10`. For known `n` and `k`, `stdio::pow10_e` gives the value of the power `stdio::pow10(n - 1u64 - k)` it divides by.

**Kind:** theorem. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate.

### `stdio::decimal_remainder_byte_lower_bound`

```click
theorem decimal_remainder_byte_lower_bound(q: uint64) {
    ensures 48u8 <= ((48u64 + q % 10u64) as uint8) by {
        apply(integer::uint64_remainder_to_integer(q, 10u64));
        apply(integer::positive_divisor_remainder_upper(to_integer(q), 10));
        have to_integer(q % 10u64) <= 9 by {
            rewrite(to_integer(q % 10u64), truncating_remainder(to_integer(q), 10));
            close();
        }
        have 0 <= to_integer(q % 10u64) by { close(); }
        have to_integer(48u64) + to_integer(q % 10u64) <= 57 by {
            deduce(to_integer(q % 10u64) <= 9);
        }
        apply(integer::uint64_add_to_integer(48u64, q % 10u64));
        have 48 <= to_integer(48u64 + q % 10u64) by {
            rewrite(to_integer(48u64 + q % 10u64), to_integer(48u64) + to_integer(q % 10u64));
            deduce(0 <= to_integer(q % 10u64));
        }
        have to_integer(48u64 + q % 10u64) <= 57 by {
            rewrite(to_integer(48u64 + q % 10u64), to_integer(48u64) + to_integer(q % 10u64));
            close();
        }
        have to_integer((48u64 + q % 10u64) as uint8) == to_integer(48u64 + q % 10u64) by {
            deduce(48 <= to_integer(48u64 + q % 10u64), to_integer(48u64 + q % 10u64) <= 57);
        }
        have 48 <= to_integer((48u64 + q % 10u64) as uint8) by {
            rewrite(to_integer((48u64 + q % 10u64) as uint8), to_integer(48u64 + q % 10u64));
            close();
        }
        deduce(48 <= to_integer((48u64 + q % 10u64) as uint8));
    }
}
```

**Meaning:** The ASCII base plus an unsigned decimal remainder fits in a byte and is at least the character `'0'`.

**Kind:** theorem. The declaration gives its parameter type and guarantee.

**Verified use:** The ordinary mdtest gate checks an application. [Fixture](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md)

### `stdio::decimal_digit_lower_bound`

```click
theorem decimal_digit_lower_bound(v: uint64, k: uint64) {
    ensures 48u8 <= stdio::decimal_digit(v, k) by {
        if k < stdio::decimal_length(v) {
            apply(stdio::decimal_digit_power_nonzero(v, k));
            apply(stdio::decimal_digit_of_length(v, stdio::decimal_length(v), k));
            rewrite(stdio::decimal_digit(v, k), (48u64 + v / stdio::pow10(stdio::decimal_length(v) - 1u64 - k) % 10u64) as uint8);
            apply(stdio::decimal_remainder_byte_lower_bound(v / stdio::pow10(stdio::decimal_length(v) - 1u64 - k)));
        } else {
            reveal(stdio::decimal_digit(v, k));
            rewrite(stdio::decimal_digit(v, k),
                if k < stdio::decimal_length(v) {
                    (48u64 + v / stdio::pow10(stdio::decimal_length(v) - 1u64 - k) % 10u64) as uint8
                } else { 48u8 }
            );
            deduce(not (k < stdio::decimal_length(v)));
        }
    }
}
```

**Meaning:** Every decimal digit is a character from `'0'` up, so none is the terminator `0`.

**Kind:** theorem. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate.

### `stdio::padded_digit_lower_bound`

```click
theorem padded_digit_lower_bound(v: uint64, width: uint64, k: uint64) {
    ensures 48u8 <= stdio::padded_digit(v, width, 48u8, k) by {
        reveal(stdio::padded_digit(v, width, 48u8, k));
        rewrite(stdio::padded_digit(v, width, 48u8, k),
            if to_integer(k) < to_integer(stdio::padded_length(v, width) - stdio::decimal_length(v)) {
                48u8
            } else {
                stdio::decimal_digit(v, k - (stdio::padded_length(v, width) - stdio::decimal_length(v)))
            }
        );
        if to_integer(k) < to_integer(stdio::padded_length(v, width) - stdio::decimal_length(v)) {
            have (if to_integer(k) < to_integer(stdio::padded_length(v, width) - stdio::decimal_length(v)) { 48u8 } else { stdio::decimal_digit(v, k - (stdio::padded_length(v, width) - stdio::decimal_length(v))) }) == 48u8 by {
                deduce(to_integer(k) < to_integer(stdio::padded_length(v, width) - stdio::decimal_length(v)));
            }
            rewrite((if to_integer(k) < to_integer(stdio::padded_length(v, width) - stdio::decimal_length(v)) { 48u8 } else { stdio::decimal_digit(v, k - (stdio::padded_length(v, width) - stdio::decimal_length(v))) }), 48u8);
            close();
        } else {
            apply(stdio::decimal_digit_lower_bound(v, k - (stdio::padded_length(v, width) - stdio::decimal_length(v))));
            deduce(not (to_integer(k) < to_integer(stdio::padded_length(v, width) - stdio::decimal_length(v))), 48u8 <= stdio::decimal_digit(v, k - (stdio::padded_length(v, width) - stdio::decimal_length(v))));
        }
    }
}
```

**Meaning:** Every character of a `0`-padded field is a digit or the `'0'` pad, so none is the terminator; this is what a `%s` of a `%03u` fraction needs.

**Kind:** theorem. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate.

## `click::c::assert`

### `__builtin_abort`

```click
void __builtin_abort() {
    requires false;
    ensures true;
}
```

An enabled, statement-form `assert` calls this helper only if the operand
is false. Its impossible precondition makes any reachable failure branch
a verification error. With `NDEBUG` defined, the assertion skips evaluation
of the operand.

## `click::c::errno`

`library/c/errno.interface.click` models the location exposed by the Linux
userspace `<errno.h>` macro. The header also exposes the Linux values of
`ENOENT`, `EINTR`, `EAGAIN`, `ENOMEM`, `EINVAL`, `EFBIG`, `EDOM`, `ERANGE`,
`ENOSYS`, and `EILSEQ`.

### `__errno_location`

```click
int32* __errno_location() {
    ensures result != 0;
}
```

The glibc accessor `int *__errno_location(void)` returns a nonnull address.
The contract gives no access permission or identity guarantee across calls.
Verification of reads, writes, and library calls that set `errno` needs a
model of the calling thread's cell and its effects.

## `click::c::math`

`library/c/math.interface.click` covers the binary32 and binary64 hosted
math functions below. It uses Click's IEEE classification and comparison
predicates.

### `fabs` and `fabsf`

```click
double fabs(double x) {
    ensures isnan(x) implies isnan(result);
    ensures ieee_eq(x, float64_from_bits(0u64)) implies result == float64_from_bits(0u64);
    ensures x < float64_from_bits(0u64) implies result == -x;
    ensures x > float64_from_bits(0u64) implies result == x;
}

float fabsf(float x) {
    ensures isnan(x) implies isnan(result);
    ensures ieee_eq(x, float32_from_bits(0u32)) implies result == float32_from_bits(0u32);
    ensures x < float32_from_bits(0u32) implies result == -x;
    ensures x > float32_from_bits(0u32) implies result == x;
}
```

`fabs` takes and returns `double`. `fabsf` takes and returns `float`. Both
return positive zero for either signed zero, a NaN for a NaN, and the exact
magnitude for every other argument, including either infinity.

### `__builtin_isinf_sign`

```click
int32 __builtin_isinf_sign(double x) {
    ensures ieee_eq(x, float64_from_bits(0x7ff0000000000000u64)) implies result == 1;
    ensures ieee_eq(x, float64_from_bits(0xfff0000000000000u64)) implies result == -1;
    ensures not isinf(x) implies result == 0;
}
```

The modeled `<math.h>` uses the glibc signed `isinf` convention. This helper
returns `1` for positive infinity, `-1` for negative infinity, and `0` for
finite values and NaNs. The projection widens a `float` argument to `double`
exactly for this classification.

## Formatted output contracts

Click loads the contracts in `library/c/fprintf.interface.click`,
`library/c/printf.interface.click` and `library/c/snprintf.interface.click`
for the corresponding C calls. They use the [stdio](#clickcstdio)
specification module. See [formatted output](../language/c.md#formatted-output).

### `fprintf`

```click
int32 fprintf(FILE* file, const uint8* format, ...args) {
    let n: uint64;
    views click::c::string::cstr_at(format, n);
    requires n <= 2147483647u64;
    requires click::c::stdio::format_accepts(format, 0u64, n as int32, args, FormatState::Text);
    requires click::c::stdarg::well_typed(args);
    owns out: click::c::stdio::stream(file);
    ensures result == click::c::stdio::format_length(format, 0u64, n as int32, args, FormatState::Text, 0) or result < 0;
    ensures out.write_history == List::Cons(
        WriteAttempt::Attempt(click::c::stdio::format_output(format, 0u64, n as int32, args, FormatState::Text), result),
        old(out.write_history));
    ensures click::c::stdio::write_requests(out.write_history) == List::Cons(
        click::c::stdio::format_output(format, 0u64, n as int32, args, FormatState::Text),
        old(click::c::stdio::write_requests(out.write_history)));
}
```

**Meaning:** Writes the characters its format produces to the stream `file`
and adds the attempt to the front of its history: the count on success, or a
negative value on an error, which may follow partial output. A count above
`INT_MAX` is such an error (POSIX `EOVERFLOW`), so `format_length` is the
result only when the count fits. The format is a C string the caller views,
of ordinary characters, `%%`, and the `%d`, `%i` and `%u` conversions its
arguments match ([`stdio::format_accepts`](#stdioformat_accepts)); arguments
after those it converts are ignored. The C front end
selects this contract for the projected `<stdio.h>` declaration
([formatted output](../language/c.md#formatted-output)).

**Verified use:** [`mdtests/printf_and_fprintf_share_the_streams_write_history.md`](https://github.com/clicklang/click/blob/master/mdtests/printf_and_fprintf_share_the_streams_write_history.md); conversions are written in [`mdtests/printf_writes_integer_conversions.md`](https://github.com/clicklang/click/blob/master/mdtests/printf_writes_integer_conversions.md); an argument its conversion does not read is refused in [`mdtests/fprintf_refuses_an_argument_its_conversion_does_not_read.md`](https://github.com/clicklang/click/blob/master/mdtests/fprintf_refuses_an_argument_its_conversion_does_not_read.md).

### `stdout`

```click
FILE *const stdout;

theorem stdout_non_null() {
    ensures stdout != 0;
}
```

C's `<stdio.h>` supplies the linked library value. C execution, contracts,
and standalone theorems share that pointer. Writing to the stream
requires ownership of `click::c::stdio::stream(stdout)`.

**Verified use:** [`hosted_stdout_uses_its_library_value.md`](https://github.com/clicklang/click/blob/master/mdtests/hosted_stdout_uses_its_library_value.md).

### `printf`

```click
int32 printf(const uint8* format, ...args) {
    let n: uint64;
    views click::c::string::cstr_at(format, n);
    requires n <= 2147483647u64;
    requires click::c::stdio::format_accepts(format, 0u64, n as int32, args, FormatState::Text);
    requires click::c::stdarg::well_typed(args);
    owns out: click::c::stdio::stream(stdout);
    ensures result == click::c::stdio::format_length(format, 0u64, n as int32, args, FormatState::Text, 0) or result < 0;
    ensures out.write_history == List::Cons(
        WriteAttempt::Attempt(click::c::stdio::format_output(format, 0u64, n as int32, args, FormatState::Text), result),
        old(out.write_history));
    ensures click::c::stdio::write_requests(out.write_history) == List::Cons(
        click::c::stdio::format_output(format, 0u64, n as int32, args, FormatState::Text),
        old(click::c::stdio::write_requests(out.write_history)));
}
```

**Meaning:** [`fprintf`](#fprintf) with the stream `stdout`, the hosted
target's standard output, which the contract names as a linked library value. The
C front end selects this contract for the projected `<stdio.h>` declaration
on the hosted target ([formatted output](../language/c.md#formatted-output)).

**Verified use:** [`mdtests/printf_and_fprintf_share_the_streams_write_history.md`](https://github.com/clicklang/click/blob/master/mdtests/printf_and_fprintf_share_the_streams_write_history.md); the characters of a conversion are stated in [`mdtests/printf_states_the_characters_of_a_conversion.md`](https://github.com/clicklang/click/blob/master/mdtests/printf_states_the_characters_of_a_conversion.md); a conversion it does not model is refused in [`mdtests/printf_refuses_a_conversion_it_does_not_model.md`](https://github.com/clicklang/click/blob/master/mdtests/printf_refuses_a_conversion_it_does_not_model.md).

### `snprintf`

```click
// C11 7.21.6.5. A literal or a unique view supplies n. For each %s,
// count and lengths select one view in call order. Check the plan at
// entry so the output facts can refer to those same fields after writing.
// Invalid formats contribute an out-of-range field. At most INT_MAX
// fields of length at most INT_MAX + 1 fit in a uint64 sum.
int32 snprintf(uint8 buffer[], uint64 size, const uint8 *format, ...args) {
    let n: uint64;
    let count: int32;
    let lengths: List<uint64>;
    let fields: List<PrintField>;
    views click::c::string::cstr_at(format, n);
    requires n <= 2147483647u64;
    requires size <= 2147483647u64;
    requires 0 <= count;
    requires fields == click::c::stdio::buffer_fields(format, 0u64, n as int32, args, lengths, count, false, 0u64, 0u64);
    requires click::c::stdio::output_size(fields) <= 2147483647u64;
    forall (i: int32) where 0 <= i and i < count {
        views click::c::string::cstr_at(click::c::stdio::string_arg(args, i), click::c::stdio::string_size(lengths, i));
    }
    owns uninitialized(buffer[0..size]);
    ensures result == click::c::stdio::output_size(fields) as int32;
    ensures 0 <= result;
    ensures forall (k: uint64) { k < click::c::stdio::output_size(fields) and k + 1u64 < size implies defined(buffer[k]) };
    ensures forall (k: uint64) { k < click::c::stdio::output_size(fields) and k + 1u64 < size implies buffer[k] == match click::c::stdio::output_byte(fields, k) {
        PrintByte::Rendered(b) => b,
        PrintByte::Copy(p, j) => p[j],
    } };
    ensures result as uint64 < size implies buffer[result as uint64] == 0u8;
    ensures result as uint64 < size implies defined(buffer[result as uint64]);
    ensures size != 0u64 and result as uint64 >= size implies buffer[size - 1u64] == 0u8;
    ensures size != 0u64 and result as uint64 >= size implies defined(buffer[size - 1u64]);
}
```

**Meaning:** The caller supplies a format view, a complete field plan, and
views for any `%s` arguments. Click can infer the format length from its
view. See the [formatted output rules](../language/c.md#formatted-output)
for the call map and integer ranks. The result counts the full output
even when `size` clips the bytes written. If `size` is positive and the
result does not fit, the last available byte holds the terminator.

**Verified use:** [`mdtests/snprintf_counts_the_characters_that_do_not_fit.md`](https://github.com/clicklang/click/blob/master/mdtests/snprintf_counts_the_characters_that_do_not_fit.md).

## `click::c::string`

`library/c/string.interface.click` defines the C library contracts and the proof
vocabulary for C strings. A C declaration or call brings the modeled
contracts. To use a proof helper, a sidecar can name its full path or import
the module. For example, `import click::c::string::{cstr_at, readable};`
selects the C-string resource and its readability predicate.

### External C contracts

These declarations cover the narrow byte-oriented libc slice supported by Click.
They are body-less assumptions: callers must satisfy their requirements, and
Click does not verify an implementation of the external function.

### `memcpy`

```click
uint8* memcpy(uint8 destination[], const uint8 source[], uint64 bytes) {
    requires bytes == 0u64 implies destination != 0;
    requires bytes == 0u64 implies source != 0;
    views uninitialized(source[0..bytes]);
    owns uninitialized(destination[0..bytes]);
    ensures result == destination;
    ensures representation(destination[0..bytes]) == old(representation(source[0..bytes]));
    ensures bytes::equal(destination, 0u64, old(source), 0u64, bytes);
}
```

**Meaning:** Copies `bytes` bytes, a `size_t` count as in C, from a viewed source to
an owned destination and returns the destination pointer. The caller lends
the source for the call from bytes it views or owns. The `owns` and `views`
clauses of one contract are disjoint, so a call whose source overlaps its
destination is refused
([`mdtests/byte_representation_overlapping_copy_rejected.md`](https://github.com/clicklang/click/blob/master/mdtests/byte_representation_overlapping_copy_rejected.md)),
and `viewable` alone, which grants no read authority, does not lend the
source
([`mdtests/memcpy_source_needs_a_covering_resource.md`](https://github.com/clicklang/click/blob/master/mdtests/memcpy_source_needs_a_covering_resource.md)). The
`representation` postcondition also preserves typed cells. After the call,
each initialized typed cell whose complete byte
representation lies in the copied range is established at the mapped
destination offset. A source cell the copy would split, a symbolic range, an
unaligned destination, and an untyped source establish no typed value. The
same [representation postcondition](../../internals/byte-representation.md#the-representation-copy-effect)
can be verified on a
[wrapper](https://github.com/clicklang/click/blob/master/mdtests/representation_wrapper.md)
and on [forward](https://github.com/clicklang/click/blob/master/mdtests/representation_loop.md)
and [backward](https://github.com/clicklang/click/blob/master/mdtests/representation_loop_backwards.md)
loops. The loops need an initialized source for their C loads. The library
accepts a raw view so it can also transfer unwritten padding.

Both pointers must be non-null even when `bytes` is zero (C11 7.24.1p2): GCC at
`-O2` deletes a later null test of either one
([`mdtests/memcpy_of_no_bytes_needs_a_destination.md`](https://github.com/clicklang/click/blob/master/mdtests/memcpy_of_no_bytes_needs_a_destination.md)).
The requirement holds when the caller knows `bytes` is not zero. A caller that
owns or views at least one byte at the pointer proves it with
[`separation::viewable_offset_nonnull`](#separationviewable_offset_nonnull)
([`mdtests/byte_functions_accept_no_bytes_at_non_null_pointers.md`](https://github.com/clicklang/click/blob/master/mdtests/byte_functions_accept_no_bytes_at_non_null_pointers.md)).
`memcmp` and `memset` have the same requirement.

**Kind:** external C contract. The declaration is an explicit verification assumption.

**Verified use:** [`mdtests/byte_representation_scalar_copy.md`](https://github.com/clicklang/click/blob/master/mdtests/byte_representation_scalar_copy.md) checks its typed-copy effect, and [`mdtests/memcpy_reads_a_viewed_or_borrowed_source.md`](https://github.com/clicklang/click/blob/master/mdtests/memcpy_reads_a_viewed_or_borrowed_source.md) copies from a viewed source and from an owned one lent for the call.

### `memmove`

```click
uint8* memmove(uint8 destination[], const uint8 source[], uint64 bytes) {
    let before: uint64;
    let after: uint64;
    requires bytes == 0u64 implies destination != 0;
    requires bytes == 0u64 implies source != 0;
    requires before <= bytes and after <= bytes;
    requires (before == bytes and after == 0u64) or
        (after == 0u64 and destination == source + before) or
        (before == 0u64 and source == destination + after);
    views uninitialized(source[0..before]);
    views uninitialized(destination[bytes..bytes + after]);
    owns uninitialized(destination[0..bytes]);
    ensures result == destination;
    ensures representation(destination[0..bytes]) == old(representation(source[0..bytes]));
    ensures bytes::equal(destination, 0u64, old(source), 0u64, bytes);
}
```

**Meaning:** Copies `bytes` bytes as [`memcpy`](#memcpy) does, and the ranges may
overlap. The call owns the destination and views only the source bytes outside
it, which the caller counts: `before` at the start of the source and `after`
past the end of the destination.

| Call | Values |
| --- | --- |
| `memmove(p, p + k, n)`, `k <= n` | `step(memmove, { before: 0u64, after: k });` |
| `memmove(p + k, p, n)`, `k <= n` | `step(memmove, { before: k, after: 0u64 });` |
| `memmove(p, q, n)`, ranges apart | `step(memmove, { before: n, after: 0u64 });` |

The counts are in bytes: removing the first `int` of an array has `after: 4u64`.
The call always needs both values; a plain `step()` is refused. Values that do
not describe the two pointers
[are refused](https://github.com/clicklang/click/blob/master/mdtests/memmove_with_a_false_overlap_is_refused.md),
and so is a source byte the caller
[does not hold](https://github.com/clicklang/click/blob/master/mdtests/memmove_needs_the_source_byte_past_the_destination.md).

Typed cells, initialization and padding move as `memcpy` moves them, each as it
was before the call
([values](https://github.com/clicklang/click/blob/master/mdtests/memmove_carries_values_across_an_overlap.md),
[unwritten bytes](https://github.com/clicklang/click/blob/master/mdtests/memmove_moves_an_unwritten_int_over_a_written_one.md)).
Both pointers must be non-null even when `bytes` is zero.

**Kind:** external C contract. The declaration is an explicit verification assumption.

**Verified use:** [`mdtests/memmove_moves_a_symbolic_range_within_one_buffer.md`](https://github.com/clicklang/click/blob/master/mdtests/memmove_moves_a_symbolic_range_within_one_buffer.md) moves `n` bytes down, up, apart and onto themselves, and [`mdtests/memmove_deletes_and_inserts_array_elements.md`](https://github.com/clicklang/click/blob/master/mdtests/memmove_deletes_and_inserts_array_elements.md) removes and inserts elements, with the arithmetic a symbolic index needs.

### `memcmp`

```click
int32 memcmp(const uint8 left[], const uint8 right[], uint64 bytes) {
    requires bytes == 0u64 implies left != 0;
    requires bytes == 0u64 implies right != 0;
    views left[0..bytes];
    views right[0..bytes];
    requires forall (k: uint64) { k < bytes implies defined(left[k]) and defined(right[k]) };
    ensures bytes::comparison(left, right, bytes, result);
}
```

**Meaning:** Reads both `bytes`-long byte ranges (a `size_t` count, as in C) under views, without mutation. Equal ranges yield zero. For unequal ranges, the first differing byte determines the sign, with both bytes interpreted as unsigned: smaller left means negative and larger left means positive. No exact magnitude is promised. Views are shared, so one viewed or owned range can be both operands. The zero-count case yields zero; both pointers must be non-null there too, as for [`memcpy`](#memcpy). The external contract is an assumption about the C library; the `bytes::comparison_*` theorems are checked consequences of its comparison relation.

**Kind:** external C contract. The declaration is an explicit verification assumption.

**Verified use:** [`mdtests/strlen_of_an_empty_string_and_memcmp_use_the_catalog_contracts.md`](https://github.com/clicklang/click/blob/master/mdtests/strlen_of_an_empty_string_and_memcmp_use_the_catalog_contracts.md) checks its range and definedness preconditions at a call, and [`mdtests/memcmp_reads_two_viewed_buffers.md`](https://github.com/clicklang/click/blob/master/mdtests/memcmp_reads_two_viewed_buffers.md) compares two viewed buffers and one buffer with itself. Ordering, equal prefixes, unsigned high bytes, and the equal/empty cases are checked in `mdtests/memcmp_orders_the_first_differing_byte.md`, `mdtests/memcmp_orders_after_equal_prefix.md`, `mdtests/memcmp_orders_high_unsigned_bytes.md`, `mdtests/memcmp_equal_bytes_compare_as_zero.md`, and `mdtests/memcmp_zero_bytes_compare_as_zero.md`. Negative controls reject a wrong sign, a later difference overriding the first, an exact-magnitude claim, and uninitialized inputs.

### `memset`

```click
uint8* memset(uint8 destination[], int32 value, uint64 bytes) {
    requires bytes == 0u64 implies destination != 0;
    owns uninitialized(destination[0..bytes]);
    ensures result == destination;
    ensures (0u64..bytes).all(|k| {
        defined(destination[k]) and destination[k] == (value as uint8)
    });
}
```

**Meaning:** Fills `bytes` bytes (a `size_t` count, as in C) of an owned
destination with `value` converted to `unsigned char`, and returns the
destination pointer. Every `int32` fill value is accepted. Conversion reduces
it modulo 256: `-1` fills with 255 and `300` fills with 44. The destination must
be non-null even for a zero count, as for [`memcpy`](#memcpy).

**Kind:** external C contract. The declaration is an explicit verification assumption.

**Verified use:** [`mdtests/memset_converts_fill_value_to_unsigned_char.md`](https://github.com/clicklang/click/blob/master/mdtests/memset_converts_fill_value_to_unsigned_char.md) checks negative, large and symbolic fill values over a symbolic length. [`mdtests/c_builtin_memset_header_checks_its_contract.md`](https://github.com/clicklang/click/blob/master/mdtests/c_builtin_memset_header_checks_its_contract.md) checks the built-in header's binding to this contract.

### `strcmp`

```click
int32 strcmp(const uint8* left, const uint8* right) {
    let n: uint64;
    let m: uint64;
    views cstr_at(left, n);
    views cstr_at(right, m);
    ensures result == 0 implies bytes::same_content(left, n, right, m);
    ensures result != 0 implies not bytes::same_content(left, n, right, m);
}
```

Each input lends a readable C string through its first zero. The return
value is zero exactly when the two prefixes have equal lengths and bytes.
The contract leaves the sign of a nonzero result unspecified.

**Verified use:** `mdtests/strcmp_content.md` compares strings with embedded
zeros, empty strings and strings of different lengths.
`mdtests/strcmp_requires_strings.md` checks the required string view.

### `strlen`

```click
uint64 strlen(const uint8* bytes) {
    let n: uint64;
    views cstr_at(bytes, n);
    ensures result == n;
}
```

**Meaning:** Returns the `size_t` length of the C string `cstr_at(bytes, n)`
the caller holds, without mutation, as C's `strlen` does. The value
parameter `n` is the length, which the C signature does not carry. A call
takes it from the one held `cstr_at` at `bytes` (`views`, `owns`, or an
owner lending it), or from a call map, `{ n: k }`, whose string the call
assembles from owned bytes and the string's facts when the caller holds
none. The string's facts (the length is
below `SIZE_MAX`, no earlier terminator, the terminator at `len`, every byte
defined) come with the instance, so the result points at its terminator.
`string::readable` alone grants no resource and does not satisfy the call.

**Kind:** external C contract. The declaration is an explicit verification assumption.

**Verified use:** [`mdtests/strlen_of_an_empty_string_and_memcmp_use_the_catalog_contracts.md`](https://github.com/clicklang/click/blob/master/mdtests/strlen_of_an_empty_string_and_memcmp_use_the_catalog_contracts.md) returns zero for `cstr_at(text, 0u64)`;
[`mdtests/cstr_readable_witness_stated_before_call.md`](https://github.com/clicklang/click/blob/master/mdtests/cstr_readable_witness_stated_before_call.md)
names the string a call assembles; and
[`mdtests/cstr_dynamic_indexed_read_requires_permission.md`](https://github.com/clicklang/click/blob/master/mdtests/cstr_dynamic_indexed_read_requires_permission.md)
refuses a caller that holds only `string::readable`.

### C-string resources, predicates and theorems

### `string::prefix`

```click
predicate prefix(bytes: uint8[], len: uint64) {
    forall (k: uint64) { k < len implies bytes[k] != '\0' }
}
```

**Meaning:** States that the first `len` bytes contain no null terminator.

**Kind:** predicate. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate. Use `reveal(string::prefix(args))` when a proof needs the predicate body.

### `string::len`

```click
predicate len(bytes: uint8[], len: uint64) {
    len < 18446744073709551615u64 and
        viewable(bytes[0..len + 1u64]) and
        string::prefix(bytes, len) and
        bytes[len] == '\0'
}
```

**Meaning:** States that `len` is a `size_t` length below `SIZE_MAX`, the
complete prefix through its terminator is readable, the preceding bytes contain
no null terminator, and byte `len` is a null terminator.

**Kind:** predicate. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate. Use `reveal(string::len(args))` when a proof needs the predicate body.

### `string::cstr`

```click
predicate cstr(bytes: uint8[]) {
    exists (len: uint64) {
        string::len(bytes, len)
    }
}
```

**Meaning:** States that the byte array has some exact specification-level C-string length.

**Kind:** predicate. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate. Use `reveal(string::cstr(args))` when a proof needs the predicate body.

### `string::readable_len`

```click
predicate readable_len(bytes: uint8[], len: uint64) {
    len < 18446744073709551615u64 and
        viewable(bytes[0..len + 1u64]) and
        forall (k: uint64) { k < len implies bytes[k] != '\0' } and
        bytes[len] == '\0' and
        forall (k: uint64) { to_integer(k) < to_integer(len + 1u64) implies defined(bytes[k]) }
}
```

**Meaning:** States that `len` is a `size_t` C-string length below
`SIZE_MAX`, the complete prefix through its terminator is dynamically viewable,
the prefix has no embedded terminator, and every byte through the null
terminator is defined.

**Kind:** predicate. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate. Use `reveal(string::readable_len(args))` when a proof needs the predicate body.

### `string::readable_len_unique`

```click
theorem readable_len_unique(bytes: uint8[], left: uint64, right: uint64) {
    requires forall (k: uint64) { k < left implies bytes[k] != '\0' };
    requires bytes[left] == '\0';
    requires forall (k: uint64) { k < right implies bytes[k] != '\0' };
    requires bytes[right] == '\0';

    ensures left == right by {
        have left < right or not (left < right) by {
            if left < right {
                close();
            } else {
                close();
            }
        }
        cases {
            left < right => {
                instantiate(forall (k: uint64) { k < right implies bytes[k] != '\0' }, left);
                close();
            }
            not (left < right) => {
                have right < left or not (right < left) by {
                    if right < left {
                        close();
                    } else {
                        close();
                    }
                }
                cases {
                    right < left => {
                        instantiate(forall (k: uint64) { k < left implies bytes[k] != '\0' }, right);
                        close();
                    }
                    not (right < left) => {
                        have to_integer(left) <= to_integer(right) by close();
                        have to_integer(right) <= to_integer(left) by close();
                        apply(integer::le_antisymmetric(to_integer(left), to_integer(right)));
                        close();
                    }
                }
            }
        }
    }
}
```

**Meaning:** Proves that two `size_t` lengths with the same null-free prefix
condition and null terminator for one byte array are equal. It is a pure
content theorem; it does not grant viewability or read/write permission.

**Kind:** theorem. The proof is checked as part of the standard-library
definition and its requirements and guarantee are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate.

### `string::readable`

```click
predicate readable(bytes: uint8[]) {
    exists (len: uint64) {
        len < 18446744073709551615u64 and
            viewable(bytes[0..len + 1u64]) and
            forall (k: uint64) { k < len implies bytes[k] != '\0' } and
            bytes[len] == '\0' and
            forall (k: uint64) { to_integer(k) < to_integer(len + 1u64) implies defined(bytes[k]) }
    }
}
```

**Meaning:** States that the byte array has some dynamically viewable,
null-terminated C-string prefix. The length remains existential; unfold the
predicate when a proof needs to expose that witness. A caller can pass the same
unchanged plain-`char` or signed-character pointer to a callee requiring this predicate:
contract expansion retains the predicate's unsigned byte reads. The caller
must supply the requirement; it does not cover an offset pointer or survive
an arbitrary write to the string. See
[`cstr_plain_char_caller_requirement_reaches_callee.md`](https://github.com/clicklang/click/blob/master/mdtests/cstr_plain_char_caller_requirement_reaches_callee.md).

**Kind:** predicate. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate. Use `reveal(string::readable(args))` when a proof needs the predicate body.

### `cstr_at`

```click
resource cstr_at(p: const uint8*, len: uint64) {
    owns p[0..len + 1u64];
    fact len < 18446744073709551615u64;
    fact forall (k: uint64) { 0u64 <= k and k < len implies p[k] != '\0' };
    fact p[len] == '\0';
    fact forall (k: uint64) { 0u64 <= k and to_integer(k) < to_integer(len + 1u64) implies defined(p[k]) };
}
```

**Meaning:** A C string: the `len + 1` bytes of `p` through its first
terminator, with the facts that make them the C string of length `len`. The
body owns the bytes, and a contract chooses how it holds them. `views
cstr_at(p, len);` borrows the string read-only: the callee cannot write it,
and an opened view exposes the bytes as views. `owns cstr_at(p, len);` holds
it exclusively and returns the same instance, so `len` is unchanged at exit.
A function that changes the length, such as one that writes an earlier
terminator, states `consumes cstr_at(p, len);` and `produces` the new
instance with the bytes it no longer covers. The bytes determine `len`, so
`fold(cstr_at(p, m))` at any other length fails. An owner lends its instance
to a callee that views it, and a caller that owns the bytes and holds the
facts but no instance has the call assemble the view; the caller keeps its
bytes. `with(cstr_at(p, len)) { ... }` exposes the body and the facts. A
`char`, `signed char`, or `unsigned char` pointer may be passed for `p`, as
for the C-string predicates; a signed character pointer is read through its
byte view `p as (uint8 *)`.

**Kind:** composite resource. Parameter types, memory clause, and facts are normative in the declaration above.

**Verified use:** [`cstr_at_view_passes_through_a_call.md`](https://github.com/clicklang/click/blob/master/mdtests/cstr_at_view_passes_through_a_call.md),
[`cstr_at_opens_and_lends_a_prefix_to_a_copy.md`](https://github.com/clicklang/click/blob/master/mdtests/cstr_at_opens_and_lends_a_prefix_to_a_copy.md),
[`cstr_at_fold_refuses_a_wrong_length.md`](https://github.com/clicklang/click/blob/master/mdtests/cstr_at_fold_refuses_a_wrong_length.md),
[`cstr_at_viewed_string_cannot_be_written.md`](https://github.com/clicklang/click/blob/master/mdtests/cstr_at_viewed_string_cannot_be_written.md),
[`cstr_at_owner_rewrites_a_byte_and_refolds_the_same_length.md`](https://github.com/clicklang/click/blob/master/mdtests/cstr_at_owner_rewrites_a_byte_and_refolds_the_same_length.md),
[`cstr_at_owns_clause_cannot_shorten_the_string.md`](https://github.com/clicklang/click/blob/master/mdtests/cstr_at_owns_clause_cannot_shorten_the_string.md),
[`cstr_at_consumes_and_produces_a_shorter_string.md`](https://github.com/clicklang/click/blob/master/mdtests/cstr_at_consumes_and_produces_a_shorter_string.md),
[`cstr_at_owner_lends_its_string_to_a_viewing_callee.md`](https://github.com/clicklang/click/blob/master/mdtests/cstr_at_owner_lends_its_string_to_a_viewing_callee.md),
[`cstr_at_call_assembles_a_view_from_owned_bytes.md`](https://github.com/clicklang/click/blob/master/mdtests/cstr_at_call_assembles_a_view_from_owned_bytes.md),
and, through character pointers,
[`cstr_at_borrows_a_char_string_from_the_library.md`](https://github.com/clicklang/click/blob/master/mdtests/cstr_at_borrows_a_char_string_from_the_library.md).

### `string::bounded`

```click
predicate bounded(bytes: uint8[], max: uint64) {
    exists (k: uint64) { k < max and bytes[k] == '\0' }
}
```

**Meaning:** States that a null terminator occurs before the exclusive bound `max`.

**Kind:** predicate. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate. Use `reveal(string::bounded(args))` when a proof needs the predicate body.

### `string::len_is_viewable`

```click
theorem len_is_viewable(bytes: uint8[], len: uint64) {
    requires string::len(bytes, len);

    ensures viewable(bytes[0..len + 1u64]) by {
        reveal(string::len(bytes, len));
        close();
    }
}
```

**Meaning:** Given an exact C-string length, exposes the viewability of the
prefix and its terminator as a separate fact for a subsequent proof step.

**Kind:** theorem. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/cstr_viewable_witness.md`](https://github.com/clicklang/click/blob/master/mdtests/cstr_viewable_witness.md) checks this witness projection.

### `string::len_has_prefix`

```click
theorem len_has_prefix(bytes: uint8[], len: uint64) {
    requires string::len(bytes, len);

    ensures string::prefix(bytes, len) by {
        reveal(string::len(bytes, len));
        close();
    }
}
```

**Meaning:** Given its listed requirements, proves `string::prefix(bytes, len)`.

**Kind:** theorem. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate.

### `string::len_has_terminator`

```click
theorem len_has_terminator(bytes: uint8[], len: uint64) {
    requires string::len(bytes, len);

    ensures bytes[len] == '\0' by {
        reveal(string::len(bytes, len));
        close();
    }
}
```

**Meaning:** Given its listed requirements, proves `bytes[len] == '\0'`.

**Kind:** theorem. Parameter types, requirements, and guarantees are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate.

## Pthread contracts

Selecting [the modeled runtime](../language/c.md#conditional-modeled-pthread-binding)
loads `library/c/pthread.interface.click` with the built-in header. The contract
names the resources passed to `step`. The trusted transition checks availability,
lifetime, synchronization and interference. A project cannot replace that
transition by declaring a function with the same name.

An optional deposit selects the empty assertion when omitted. A protected
resource's type comes from the supplied permission or lifetime. A guard
belongs to one acquisition, even across a release and reacquisition at the
same address.

```text
int pthread_mutex_init(pthread_mutex_t *mutex, const pthread_mutexattr_t *attr) {
    requires attr == 0;
    consumes storage: *mutex;
    consumes state: optional(Resource);
    produces lifetime: mutex_live(mutex);
    ensures result == 0;
}

int pthread_mutex_lock(pthread_mutex_t *mutex) {
    owns access: mutex_use(mutex);
    produces guard: mutex_guard(mutex);
    produces state: type_of(access.payload);
    ensures result == 0;
}

int pthread_mutex_unlock(pthread_mutex_t *mutex) {
    owns access: mutex_use(mutex);
    consumes guard: mutex_guard(mutex);
    consumes state: type_of(access.payload);
    ensures result == 0;
}

int pthread_mutex_destroy(pthread_mutex_t *mutex) {
    consumes lifetime: mutex_live(mutex);
    produces storage: *mutex;
    produces state: optional(type_of(lifetime.payload));
    ensures result == 0;
}
```

**Verified use:** [Interface tests](https://github.com/clicklang/click/blob/master/src/surface/parser/transfers.rs),
[mutex helpers](https://github.com/clicklang/click/blob/master/mdtests/mutex_helper_transfers.md)
and [fork and join](https://github.com/clicklang/click/blob/master/examples/concurrency-fork-join/fork_join.c).

## C++ standard library interfaces

The C++ importer selects contracts from `library/cpp/memcpy.interface.click`,
`library/cpp/vector.interface.click`, `library/cpp/span_state_contracts.interface.click`,
`library/cpp/span.interface.click`, `library/cpp/array.interface.click` and
`library/cpp/as_writable_bytes.interface.click`. The importer adds the selected
contracts to the sidecar and writes each
`template<...> extern` block out at each element type and extent a call
names, `std::span<int>::size`. Its name table,
`src/languages/cpp/standard_library.rs`, lists the functions and element
types it maps to them. The model accessors `std_span_data`,
`std_span_size` and `std_array_data` name a span's or array's state.

### C++ `memcmp`

```click
int32 memcmp(const void* first, const void* second, unsigned long bytes) {
    views (first as (const uint8*))[0..bytes];
    views (second as (const uint8*))[0..bytes];
    requires forall (k: uint64) { k < bytes implies defined((first as (const uint8*))[k]) and defined((second as (const uint8*))[k]) };
    ensures bytes::comparison(first as (const uint8*), second as (const uint8*), bytes, result);
}
```

The global C library declaration compares all requested bytes, including
zeros. Both ranges must be readable and initialized. The common
`bytes::comparison` predicate relates zero to content equality and
the sign to the first differing byte.

**Verified use:** [C++ importer tests](https://github.com/clicklang/click/blob/master/tests/cpp_import.rs)
verify equality of a two-byte range and reject a short view or uninitialized storage.

### C++ `memcpy`

The C++ interface uses the native pointer types and the same byte equality
predicate as the C interface. It borrows initialized source bytes and
turns writable destination storage into an initialized byte range.

```click
void* memcpy(void* destination, const void* source, unsigned long bytes) {
    views (source as (const uint8*))[0..bytes];
    consumes uninitialized((destination as (uint8*))[0..bytes]);
    produces (destination as (uint8*))[0..bytes];
    ensures result == destination;
    ensures bytes::equal(destination as (uint8*), 0u64, old(source as (const uint8*)), 0u64, bytes);
}
```

**Verified use:** [C++ importer tests](https://github.com/clicklang/click/blob/master/tests/cpp_import.rs)
copy a byte through the implicit pointer conversions and check the required
destination authority.

### `std::vector<unsigned char>`

The `click::cpp::vector_state::vector_state` resource records an existing
byte vector's length and backing address. It owns the vector object's 24
bytes, so a caller holding it cannot overwrite the object. `size()`, `empty()`, and
`data()` preserve it. Const `operator[]` preserves it too and returns a
reference at the given byte offset when the index is less than the length.
A caller that reads through the reference needs authority
over the initialized byte range. The pinned libstdc++ fixture declares a
byte-range resource in the sidecar, holds it alongside `vector_state(&bytes)`,
and relates their `data` and `length` fields in the caller's contract. It
unfolds the byte resource before passing the span to a reader and folds it
again afterward.

**Verified use:** [C++ importer tests](https://github.com/clicklang/click/blob/master/tests/cpp_import.rs)
check the catalog calls. The [pinned libstdc++ tests](https://github.com/clicklang/click/blob/master/tests/bitcoin_core_money_range.rs)
pass a byte vector's backing storage to a span reader and read directly
through a bounded vector subscript.

```click
abstract resource vector_state(vector: const void*) {
    field length: uint64;
    field data: uint8*;
    owns (vector as (uint8*))[0..24];
}

unsigned long std::vector<unsigned char>::size() const {
    owns state: vector_state(this);
    ensures state.length == old(state.length);
    ensures state.data == old(state.data);
    ensures result == state.length;
}

bool std::vector<unsigned char>::empty() const {
    owns state: vector_state(this);
    ensures state.length == old(state.length);
    ensures state.data == old(state.data);
    ensures state.length == 0u64 implies result;
    ensures state.length != 0u64 implies not result;
}

const unsigned char* std::vector<unsigned char>::data() const {
    owns state: vector_state(this);
    ensures state.length == old(state.length);
    ensures state.data == old(state.data);
    ensures result == state.data;
}

const unsigned char& std::vector<unsigned char>::operator[](unsigned long index) const {
    owns state: vector_state(this);
    requires index < state.length;
    ensures state.length == old(state.length);
    ensures state.data == old(state.data);
    ensures &result == state.data + index;
}
```

### `std::span<T>`

The catalog also supplies copy construction and `empty()` for dynamic
`std::span<int>`. They read the span's own fields through `std_span_data` and
`std_span_size`. Copy construction initializes a new span with the source's
address and count. Neither grants access to the backing memory.

```click
template<class T> std::span<T>::span(const std::span<T>& source) {
    views std_span_data(source);
    views std_span_size(source);
    consumes uninitialized(this[0..1]);
    produces this[0..1];
    ensures std_span_data(this) == std_span_data(source);
    ensures std_span_size(this) == std_span_size(source);
}

template<class T> bool std::span<T>::empty() const {
    views std_span_size(this);
    ensures std_span_size(this) == 0u64 implies result;
    ensures std_span_size(this) != 0u64 implies not result;
}
```


The dynamic pointer/count constructor initializes the descriptor and establishes
its address and count. It requires the range's byte size to fit a `uint64`,
which holds of every valid range and makes `size_bytes()` an exact product.
Its contract grants no authority over the backing.

```click
template<class T> std::span<T>::span<T *>(T* first, unsigned long count) {
    requires count * sizeof(T) <= 18446744073709551615;
    consumes uninitialized(this[0..1]);
    produces this[0..1];
    ensures std_span_data(this) == first;
    ensures std_span_size(this) == count;
}
template<class T> unsigned long std::span<T>::size() const {
    views std_span_size(this);
    ensures result == std_span_size(this);
}
template<class T> unsigned long std::span<T>::size_bytes() const {
    views std_span_size(this);
    ensures result == std_span_size(this) * sizeof(T);
}
template<class T> T* std::span<T>::data() const {
    views std_span_data(this);
    ensures result == std_span_data(this);
}
template<class T> T& std::span<T>::front() const {
    views std_span_data(this);
    views std_span_size(this);
    requires 1u64 <= std_span_size(this);
    ensures &result == std_span_data(this);
}
template<class T> T& std::span<T>::back() const {
    views std_span_data(this);
    views std_span_size(this);
    requires 1u64 <= std_span_size(this);
    ensures &result == std_span_data(this) + (std_span_size(this) - 1u64);
}
template<class T> T& std::span<T>::operator[](unsigned long index) const {
    views std_span_data(this);
    views std_span_size(this);
    requires index < std_span_size(this);
    ensures &result == std_span_data(this) + index;
}
template<class T> std::span<T> std::span<T>::first(unsigned long count) const {
    views std_span_data(this);
    views std_span_size(this);
    requires count <= std_span_size(this);
    ensures std_span_data(result) == std_span_data(this);
    ensures std_span_size(result) == count;
}
template<class T> std::span<T> std::span<T>::last(unsigned long count) const {
    views std_span_data(this);
    views std_span_size(this);
    requires count <= std_span_size(this);
    ensures std_span_data(result) == std_span_data(this) + (std_span_size(this) - count);
    ensures std_span_size(result) == count;
}
template<class T> std::span<T> std::span<T>::subspan(unsigned long offset, unsigned long count) const {
    views std_span_data(this);
    views std_span_size(this);
    requires offset <= std_span_size(this);
    requires count != 18446744073709551615u64 implies count <= std_span_size(this) - offset;
    ensures std_span_data(result) == std_span_data(this) + offset;
    ensures count == 18446744073709551615u64 implies std_span_size(result) == std_span_size(this) - offset;
    ensures count != 18446744073709551615u64 implies std_span_size(result) == count;
}
```

**Meaning:** A dynamic-extent span is a view of `[data, data + size)`. The
element accessors require an index inside the view and form an address
without reading it; the subviews require the subview to lie inside the view
and keep the backing storage. `subspan`'s count `std::dynamic_extent`,
`18446744073709551615u64`, means "to the end".

**Kind:** C++ standard library interface. Each declaration is an explicit verification assumption, reported as `C++ std`.

**Verified use:** [`tests/bitcoin_core_money_range.rs`](https://github.com/clicklang/click/blob/master/tests/bitcoin_core_money_range.rs) calls each through `axiomatic_span_*` probes, and refuses each requirement it drops (nightly).

### `std::span<T, N>`

```click
template<class T, std::size_t N> unsigned long std::span<T, N>::size() const {
    ensures result == N;
}
template<class T, std::size_t N> unsigned long std::span<T, N>::size_bytes() const {
    ensures result == N * sizeof(T);
}
template<class T, std::size_t N> T* std::span<T, N>::data() const {
    views std_span_data(this);
    ensures result == std_span_data(this);
}
template<class T, std::size_t N> T& std::span<T, N>::front() const {
    views std_span_data(this);
    requires 1u64 <= N;
    ensures &result == std_span_data(this);
}
template<class T, std::size_t N> T& std::span<T, N>::back() const {
    views std_span_data(this);
    requires 1u64 <= N;
    ensures &result == std_span_data(this) + (N - 1u64);
}
template<class T, std::size_t N> T& std::span<T, N>::operator[](unsigned long index) const {
    views std_span_data(this);
    requires index < N;
    ensures &result == std_span_data(this) + index;
}
template<class T, std::size_t N> std::span<T> std::span<T, N>::first(unsigned long count) const {
    views std_span_data(this);
    requires count <= N;
    ensures std_span_data(result) == std_span_data(this);
    ensures std_span_size(result) == count;
}
template<class T, std::size_t N> std::span<T> std::span<T, N>::last(unsigned long count) const {
    views std_span_data(this);
    requires count <= N;
    ensures std_span_data(result) == std_span_data(this) + (N - count);
    ensures std_span_size(result) == count;
}
template<class T, std::size_t N> std::span<T> std::span<T, N>::subspan(unsigned long offset, unsigned long count) const {
    views std_span_data(this);
    requires offset <= N;
    requires count != 18446744073709551615u64 implies count <= N - offset;
    ensures std_span_data(result) == std_span_data(this) + offset;
    ensures count == 18446744073709551615u64 implies std_span_size(result) == N - offset;
    ensures count != 18446744073709551615u64 implies std_span_size(result) == count;
}
```

**Meaning:** A static-extent span is a view of `[data, data + N)`. `N` is
the template argument, written at an instance as a literal, `4u64`; only the
data pointer is state. The subviews taking a runtime count are
dynamic-extent spans.

**Kind:** C++ standard library interface. Each declaration is an explicit verification assumption, reported as `C++ std`.

**Verified use:** [`tests/bitcoin_core_money_range.rs`](https://github.com/clicklang/click/blob/master/tests/bitcoin_core_money_range.rs) reads, measures and subviews `std::span<int, 4>` and `std::span<const unsigned char, 32>` in `axiomatic_static_extent_*` (nightly).

### `std::array<T, N>`

```click
template<class T, std::size_t N> unsigned long std::array<T, N>::size() const {
    ensures result == N;
}
template<class T, std::size_t N> T* std::array<T, N>::data() {
    ensures result == &std_array_data(this)[0];
}
template<class T, std::size_t N> const T* std::array<T, N>::data() const {
    ensures result == &std_array_data(this)[0];
}
template<class T, std::size_t N> T& std::array<T, N>::operator[](unsigned long index) {
    requires index < N;
    ensures &result == &std_array_data(this)[index];
}
template<class T, std::size_t N> const T& std::array<T, N>::operator[](unsigned long index) const {
    requires index < N;
    ensures &result == &std_array_data(this)[index];
}
template<class T, std::size_t N> T& std::array<T, N>::front() {
    requires 1u64 <= N;
    ensures &result == &std_array_data(this)[0];
}
template<class T, std::size_t N> const T& std::array<T, N>::front() const {
    requires 1u64 <= N;
    ensures &result == &std_array_data(this)[0];
}
template<class T, std::size_t N> T& std::array<T, N>::back() {
    requires 1u64 <= N;
    ensures &result == &std_array_data(this)[N - 1u64];
}
template<class T, std::size_t N> const T& std::array<T, N>::back() const {
    requires 1u64 <= N;
    ensures &result == &std_array_data(this)[N - 1u64];
}
```

**Meaning:** A `std::array<T, N>` holds `N` elements in the object, named by
`std_array_data(a)`. Each accessor has a `const` and a mutable overload,
written as its own template; an instance is written from the overload whose
receiver constness it has. The element accessors require an index inside
the array and form an address without reading it.

**Kind:** C++ standard library interface. Each declaration is an explicit verification assumption, reported as `C++ std`.

**Verified use:** [`tests/bitcoin_core_money_range.rs`](https://github.com/clicklang/click/blob/master/tests/bitcoin_core_money_range.rs) reads and writes elements in `axiomatic_std_array_reference_element_resources_verify`, and calls `size`, `data` and `back` in the nightly `axiomatic_std_array_*` tests.

### `std::as_writable_bytes<T, N>`

```click
template<class T, std::size_t N> std::span<std::byte> std::as_writable_bytes<T, N>(std::span<T> s) {
    ensures std_span_data(result) == old(std_span_data(s) as (uint8 *));
    ensures std_span_size(result) == old(std_span_size(s)) * sizeof(T);
}
```

**Meaning:** The same storage as a span of bytes: the backing address as
`uint8 *` and `sizeof(T)` bytes per element. It reads and grants nothing.
The argument is a span passed by value, so the result is stated from it as
it was on entry.

**Kind:** C++ standard library interface. Each declaration is an explicit verification assumption, reported as `C++ std`.

**Verified use:** [`tests/bitcoin_core_money_range.rs`](https://github.com/clicklang/click/blob/master/tests/bitcoin_core_money_range.rs) views an `std::span<int>` as bytes in `pinned_writable_byte_span_*` (nightly).

## `click::rust::i8` through `click::rust::usize`

Source: `library/rust/i8.click` through `library/rust/usize.click`, one module per Rust integer type, imported as `import click::rust::u32;`. The Rust integer-method contracts of `library/rust/integers.interface.click` name them by path.

### Rust core methods

`click::rust::i8` through `click::rust::usize` define, for each Rust integer
type, the core methods the Rust importer specifies: `min`, `max`,
`wrapping_add`, `wrapping_sub`, `wrapping_mul`, `saturating_add`,
`saturating_sub`, `checked_add`, `checked_mul`, `checked_sub`, `abs_diff`, and, for a signed
type, `unsigned_abs`. A call of one of these methods in imported Rust calls an
external function whose contract is the library's
([Rust integer methods](#rust-integer-methods)), `ensures result ==
click::rust::u32::min(a, b);`, so a sidecar states and proves claims about it
with the same function after `import click::rust::u32;`. Each is opaque until
`unfold` gives its definition. A signed type's wrapping arithmetic, `abs_diff`
and `unsigned_abs` go through the unsigned type of its width, whose casts are
modular; an 8- or 16-bit result is cast back from C's promoted `int`.

### Rust names for library lemmas

A Rust proof applies the library lemmas it needs by Rust names, in the
module of the operand type: `u32::multiply_to_integer`,
`usize::multiply_to_integer` and `usize::product_bound_from_division`. Each
restates a width-named lemma of [`click::integer`](#clickinteger) and is
proved by applying it, so it adds no trust. These modules import
`click::integer` for those proofs; a sidecar that applies a Rust name needs
only `import click::rust::u32;` or `import click::rust::usize;`.

### `i8::min`

```click
function min(a: int8, b: int8) -> int8 {
    if a <= b { a } else { b }
}
```

### `i8::max`

```click
function max(a: int8, b: int8) -> int8 {
    if a <= b { b } else { a }
}
```

### `i8::wrapping_add`

```click
function wrapping_add(a: int8, b: int8) -> int8 {
    a + b
}
```

### `i8::wrapping_sub`

```click
function wrapping_sub(a: int8, b: int8) -> int8 {
    a - b
}
```

### `i8::wrapping_mul`

```click
function wrapping_mul(a: int8, b: int8) -> int8 {
    a * b
}
```

### `i8::saturating_add`

```click
function saturating_add(a: int8, b: int8) -> int8 {
    if to_integer(a) + to_integer(b) > 127 {
        (127i64 as int8)
    } else {
        if to_integer(a) + to_integer(b) < -128 {
            (-128i64 as int8)
        } else {
            ((a as uint8) + (b as uint8)) as int8
        }
    }
}
```

### `i8::saturating_sub`

```click
function saturating_sub(a: int8, b: int8) -> int8 {
    if to_integer(a) - to_integer(b) > 127 {
        (127i64 as int8)
    } else {
        if to_integer(a) - to_integer(b) < -128 {
            (-128i64 as int8)
        } else {
            ((a as uint8) - (b as uint8)) as int8
        }
    }
}
```

### `i8::checked_add`

```click
function checked_add(a: int8, b: int8) -> Option<int8> {
    if -128 <= to_integer(a) + to_integer(b) and to_integer(a) + to_integer(b) <= 127 {
        Option<int8>::Some(((a as uint8) + (b as uint8)) as int8)
    } else {
        Option<int8>::None
    }
}
```

### `i8::checked_mul`

```click
function checked_mul(a: int8, b: int8) -> Option<int8> {
    if -128 <= to_integer(a) * to_integer(b) and to_integer(a) * to_integer(b) <= 127 {
        Option<int8>::Some(((a as uint8) * (b as uint8)) as int8)
    } else {
        Option<int8>::None
    }
}
```

### `i8::checked_sub`

```click
function checked_sub(a: int8, b: int8) -> Option<int8> {
    if -128 <= to_integer(a) - to_integer(b) and to_integer(a) - to_integer(b) <= 127 {
        Option<int8>::Some(((a as uint8) - (b as uint8)) as int8)
    } else {
        Option<int8>::None
    }
}
```

### `i8::abs_diff`

```click
function abs_diff(a: int8, b: int8) -> uint8 {
    if b <= a { ((a as uint8) - (b as uint8)) as uint8 } else { ((b as uint8) - (a as uint8)) as uint8 }
}
```

### `i8::unsigned_abs`

```click
function unsigned_abs(a: int8) -> uint8 {
    if a < (0i64 as int8) { ((0u32 as uint8) - (a as uint8)) as uint8 } else { a as uint8 }
}
```

### `i16::min`

```click
function min(a: int16, b: int16) -> int16 {
    if a <= b { a } else { b }
}
```

### `i16::max`

```click
function max(a: int16, b: int16) -> int16 {
    if a <= b { b } else { a }
}
```

### `i16::wrapping_add`

```click
function wrapping_add(a: int16, b: int16) -> int16 {
    a + b
}
```

### `i16::wrapping_sub`

```click
function wrapping_sub(a: int16, b: int16) -> int16 {
    a - b
}
```

### `i16::wrapping_mul`

```click
function wrapping_mul(a: int16, b: int16) -> int16 {
    a * b
}
```

### `i16::saturating_add`

```click
function saturating_add(a: int16, b: int16) -> int16 {
    if to_integer(a) + to_integer(b) > 32767 {
        (32767i64 as int16)
    } else {
        if to_integer(a) + to_integer(b) < -32768 {
            (-32768i64 as int16)
        } else {
            ((a as uint16) + (b as uint16)) as int16
        }
    }
}
```

### `i16::saturating_sub`

```click
function saturating_sub(a: int16, b: int16) -> int16 {
    if to_integer(a) - to_integer(b) > 32767 {
        (32767i64 as int16)
    } else {
        if to_integer(a) - to_integer(b) < -32768 {
            (-32768i64 as int16)
        } else {
            ((a as uint16) - (b as uint16)) as int16
        }
    }
}
```

### `i16::checked_add`

```click
function checked_add(a: int16, b: int16) -> Option<int16> {
    if -32768 <= to_integer(a) + to_integer(b) and to_integer(a) + to_integer(b) <= 32767 {
        Option<int16>::Some(((a as uint16) + (b as uint16)) as int16)
    } else {
        Option<int16>::None
    }
}
```

### `i16::checked_mul`

```click
function checked_mul(a: int16, b: int16) -> Option<int16> {
    if -32768 <= to_integer(a) * to_integer(b) and to_integer(a) * to_integer(b) <= 32767 {
        Option<int16>::Some(((a as uint16) * (b as uint16)) as int16)
    } else {
        Option<int16>::None
    }
}
```

### `i16::checked_sub`

```click
function checked_sub(a: int16, b: int16) -> Option<int16> {
    if -32768 <= to_integer(a) - to_integer(b) and to_integer(a) - to_integer(b) <= 32767 {
        Option<int16>::Some(((a as uint16) - (b as uint16)) as int16)
    } else {
        Option<int16>::None
    }
}
```

### `i16::abs_diff`

```click
function abs_diff(a: int16, b: int16) -> uint16 {
    if b <= a { ((a as uint16) - (b as uint16)) as uint16 } else { ((b as uint16) - (a as uint16)) as uint16 }
}
```

### `i16::unsigned_abs`

```click
function unsigned_abs(a: int16) -> uint16 {
    if a < (0i64 as int16) { ((0u32 as uint16) - (a as uint16)) as uint16 } else { a as uint16 }
}
```

### `i32::min`

```click
function min(a: int32, b: int32) -> int32 {
    if a <= b { a } else { b }
}
```

### `i32::max`

```click
function max(a: int32, b: int32) -> int32 {
    if a <= b { b } else { a }
}
```

### `i32::wrapping_add`

```click
function wrapping_add(a: int32, b: int32) -> int32 {
    ((a as uint32) + (b as uint32)) as int32
}
```

### `i32::wrapping_sub`

```click
function wrapping_sub(a: int32, b: int32) -> int32 {
    ((a as uint32) - (b as uint32)) as int32
}
```

### `i32::wrapping_mul`

```click
function wrapping_mul(a: int32, b: int32) -> int32 {
    ((a as uint32) * (b as uint32)) as int32
}
```

### `i32::saturating_add`

```click
function saturating_add(a: int32, b: int32) -> int32 {
    if to_integer(a) + to_integer(b) > 2147483647 {
        (2147483647i64 as int32)
    } else {
        if to_integer(a) + to_integer(b) < -2147483648 {
            (-2147483648i64 as int32)
        } else {
            ((a as uint32) + (b as uint32)) as int32
        }
    }
}
```

### `i32::saturating_sub`

```click
function saturating_sub(a: int32, b: int32) -> int32 {
    if to_integer(a) - to_integer(b) > 2147483647 {
        (2147483647i64 as int32)
    } else {
        if to_integer(a) - to_integer(b) < -2147483648 {
            (-2147483648i64 as int32)
        } else {
            ((a as uint32) - (b as uint32)) as int32
        }
    }
}
```

### `i32::checked_add`

```click
function checked_add(a: int32, b: int32) -> Option<int32> {
    if -2147483648 <= to_integer(a) + to_integer(b) and to_integer(a) + to_integer(b) <= 2147483647 {
        Option<int32>::Some(((a as uint32) + (b as uint32)) as int32)
    } else {
        Option<int32>::None
    }
}
```

### `i32::checked_mul`

```click
function checked_mul(a: int32, b: int32) -> Option<int32> {
    if -2147483648 <= to_integer(a) * to_integer(b) and to_integer(a) * to_integer(b) <= 2147483647 {
        Option<int32>::Some(((a as uint32) * (b as uint32)) as int32)
    } else {
        Option<int32>::None
    }
}
```

### `i32::checked_sub`

```click
function checked_sub(a: int32, b: int32) -> Option<int32> {
    if -2147483648 <= to_integer(a) - to_integer(b) and to_integer(a) - to_integer(b) <= 2147483647 {
        Option<int32>::Some(((a as uint32) - (b as uint32)) as int32)
    } else {
        Option<int32>::None
    }
}
```

### `i32::abs_diff`

```click
function abs_diff(a: int32, b: int32) -> uint32 {
    if b <= a { (a as uint32) - (b as uint32) } else { (b as uint32) - (a as uint32) }
}
```

### `i32::unsigned_abs`

```click
function unsigned_abs(a: int32) -> uint32 {
    if a < (0i64 as int32) { 0u32 - (a as uint32) } else { a as uint32 }
}
```

### `i64::min`

```click
function min(a: int64, b: int64) -> int64 {
    if a <= b { a } else { b }
}
```

### `i64::max`

```click
function max(a: int64, b: int64) -> int64 {
    if a <= b { b } else { a }
}
```

### `i64::wrapping_add`

```click
function wrapping_add(a: int64, b: int64) -> int64 {
    ((a as uint64) + (b as uint64)) as int64
}
```

### `i64::wrapping_sub`

```click
function wrapping_sub(a: int64, b: int64) -> int64 {
    ((a as uint64) - (b as uint64)) as int64
}
```

### `i64::wrapping_mul`

```click
function wrapping_mul(a: int64, b: int64) -> int64 {
    ((a as uint64) * (b as uint64)) as int64
}
```

### `i64::saturating_add`

```click
function saturating_add(a: int64, b: int64) -> int64 {
    if to_integer(a) + to_integer(b) > 9223372036854775807 {
        9223372036854775807i64
    } else {
        if to_integer(a) + to_integer(b) < -9223372036854775808 {
            -9223372036854775808i64
        } else {
            ((a as uint64) + (b as uint64)) as int64
        }
    }
}
```

### `i64::saturating_sub`

```click
function saturating_sub(a: int64, b: int64) -> int64 {
    if to_integer(a) - to_integer(b) > 9223372036854775807 {
        9223372036854775807i64
    } else {
        if to_integer(a) - to_integer(b) < -9223372036854775808 {
            -9223372036854775808i64
        } else {
            ((a as uint64) - (b as uint64)) as int64
        }
    }
}
```

### `i64::checked_add`

```click
function checked_add(a: int64, b: int64) -> Option<int64> {
    if -9223372036854775808 <= to_integer(a) + to_integer(b) and to_integer(a) + to_integer(b) <= 9223372036854775807 {
        Option<int64>::Some(((a as uint64) + (b as uint64)) as int64)
    } else {
        Option<int64>::None
    }
}
```

### `i64::checked_mul`

```click
function checked_mul(a: int64, b: int64) -> Option<int64> {
    if -9223372036854775808 <= to_integer(a) * to_integer(b) and to_integer(a) * to_integer(b) <= 9223372036854775807 {
        Option<int64>::Some(((a as uint64) * (b as uint64)) as int64)
    } else {
        Option<int64>::None
    }
}
```

### `i64::checked_sub`

```click
function checked_sub(a: int64, b: int64) -> Option<int64> {
    if -9223372036854775808 <= to_integer(a) - to_integer(b) and to_integer(a) - to_integer(b) <= 9223372036854775807 {
        Option<int64>::Some(((a as uint64) - (b as uint64)) as int64)
    } else {
        Option<int64>::None
    }
}
```

### `i64::abs_diff`

```click
function abs_diff(a: int64, b: int64) -> uint64 {
    if b <= a { (a as uint64) - (b as uint64) } else { (b as uint64) - (a as uint64) }
}
```

### `i64::unsigned_abs`

```click
function unsigned_abs(a: int64) -> uint64 {
    if a < 0i64 { 0u64 - (a as uint64) } else { a as uint64 }
}
```

### `isize::min`

```click
function min(a: int64, b: int64) -> int64 {
    if a <= b { a } else { b }
}
```

### `isize::max`

```click
function max(a: int64, b: int64) -> int64 {
    if a <= b { b } else { a }
}
```

### `isize::wrapping_add`

```click
function wrapping_add(a: int64, b: int64) -> int64 {
    ((a as uint64) + (b as uint64)) as int64
}
```

### `isize::wrapping_sub`

```click
function wrapping_sub(a: int64, b: int64) -> int64 {
    ((a as uint64) - (b as uint64)) as int64
}
```

### `isize::wrapping_mul`

```click
function wrapping_mul(a: int64, b: int64) -> int64 {
    ((a as uint64) * (b as uint64)) as int64
}
```

### `isize::saturating_add`

```click
function saturating_add(a: int64, b: int64) -> int64 {
    if to_integer(a) + to_integer(b) > 9223372036854775807 {
        9223372036854775807i64
    } else {
        if to_integer(a) + to_integer(b) < -9223372036854775808 {
            -9223372036854775808i64
        } else {
            ((a as uint64) + (b as uint64)) as int64
        }
    }
}
```

### `isize::saturating_sub`

```click
function saturating_sub(a: int64, b: int64) -> int64 {
    if to_integer(a) - to_integer(b) > 9223372036854775807 {
        9223372036854775807i64
    } else {
        if to_integer(a) - to_integer(b) < -9223372036854775808 {
            -9223372036854775808i64
        } else {
            ((a as uint64) - (b as uint64)) as int64
        }
    }
}
```

### `isize::checked_add`

```click
function checked_add(a: int64, b: int64) -> Option<int64> {
    if -9223372036854775808 <= to_integer(a) + to_integer(b) and to_integer(a) + to_integer(b) <= 9223372036854775807 {
        Option<int64>::Some(((a as uint64) + (b as uint64)) as int64)
    } else {
        Option<int64>::None
    }
}
```

### `isize::checked_mul`

```click
function checked_mul(a: int64, b: int64) -> Option<int64> {
    if -9223372036854775808 <= to_integer(a) * to_integer(b) and to_integer(a) * to_integer(b) <= 9223372036854775807 {
        Option<int64>::Some(((a as uint64) * (b as uint64)) as int64)
    } else {
        Option<int64>::None
    }
}
```

### `isize::checked_sub`

```click
function checked_sub(a: int64, b: int64) -> Option<int64> {
    if -9223372036854775808 <= to_integer(a) - to_integer(b) and to_integer(a) - to_integer(b) <= 9223372036854775807 {
        Option<int64>::Some(((a as uint64) - (b as uint64)) as int64)
    } else {
        Option<int64>::None
    }
}
```

### `isize::abs_diff`

```click
function abs_diff(a: int64, b: int64) -> uint64 {
    if b <= a { (a as uint64) - (b as uint64) } else { (b as uint64) - (a as uint64) }
}
```

### `isize::unsigned_abs`

```click
function unsigned_abs(a: int64) -> uint64 {
    if a < 0i64 { 0u64 - (a as uint64) } else { a as uint64 }
}
```

### `u8::min`

```click
function min(a: uint8, b: uint8) -> uint8 {
    if a <= b { a } else { b }
}
```

### `u8::max`

```click
function max(a: uint8, b: uint8) -> uint8 {
    if a <= b { b } else { a }
}
```

### `u8::wrapping_add`

```click
function wrapping_add(a: uint8, b: uint8) -> uint8 {
    a + b
}
```

### `u8::wrapping_sub`

```click
function wrapping_sub(a: uint8, b: uint8) -> uint8 {
    a - b
}
```

### `u8::wrapping_mul`

```click
function wrapping_mul(a: uint8, b: uint8) -> uint8 {
    a * b
}
```

### `u8::saturating_add`

```click
function saturating_add(a: uint8, b: uint8) -> uint8 {
    if to_integer(a) + to_integer(b) <= 255 { (a + b) as uint8 } else { (255u32 as uint8) }
}
```

### `u8::saturating_sub`

```click
function saturating_sub(a: uint8, b: uint8) -> uint8 {
    if b <= a { (a - b) as uint8 } else { (0u32 as uint8) }
}
```

### `u8::checked_add`

```click
function checked_add(a: uint8, b: uint8) -> Option<uint8> {
    if to_integer(a) + to_integer(b) <= 255 {
        Option<uint8>::Some((a + b) as uint8)
    } else {
        Option<uint8>::None
    }
}
```

### `u8::checked_mul`

```click
function checked_mul(a: uint8, b: uint8) -> Option<uint8> {
    if to_integer(a) * to_integer(b) <= 255 {
        Option<uint8>::Some((a * b) as uint8)
    } else {
        Option<uint8>::None
    }
}
```

### `u8::checked_sub`

```click
function checked_sub(a: uint8, b: uint8) -> Option<uint8> {
    if b <= a { Option<uint8>::Some((a - b) as uint8) } else { Option<uint8>::None }
}
```

### `u8::abs_diff`

```click
function abs_diff(a: uint8, b: uint8) -> uint8 {
    if b <= a { (a - b) as uint8 } else { (b - a) as uint8 }
}
```

### `u16::min`

```click
function min(a: uint16, b: uint16) -> uint16 {
    if a <= b { a } else { b }
}
```

### `u16::max`

```click
function max(a: uint16, b: uint16) -> uint16 {
    if a <= b { b } else { a }
}
```

### `u16::wrapping_add`

```click
function wrapping_add(a: uint16, b: uint16) -> uint16 {
    a + b
}
```

### `u16::wrapping_sub`

```click
function wrapping_sub(a: uint16, b: uint16) -> uint16 {
    a - b
}
```

### `u16::wrapping_mul`

```click
function wrapping_mul(a: uint16, b: uint16) -> uint16 {
    a * b
}
```

### `u16::saturating_add`

```click
function saturating_add(a: uint16, b: uint16) -> uint16 {
    if to_integer(a) + to_integer(b) <= 65535 { (a + b) as uint16 } else { (65535u32 as uint16) }
}
```

### `u16::saturating_sub`

```click
function saturating_sub(a: uint16, b: uint16) -> uint16 {
    if b <= a { (a - b) as uint16 } else { (0u32 as uint16) }
}
```

### `u16::checked_add`

```click
function checked_add(a: uint16, b: uint16) -> Option<uint16> {
    if to_integer(a) + to_integer(b) <= 65535 {
        Option<uint16>::Some((a + b) as uint16)
    } else {
        Option<uint16>::None
    }
}
```

### `u16::checked_mul`

```click
function checked_mul(a: uint16, b: uint16) -> Option<uint16> {
    if to_integer(a) * to_integer(b) <= 65535 {
        Option<uint16>::Some((a * b) as uint16)
    } else {
        Option<uint16>::None
    }
}
```

### `u16::checked_sub`

```click
function checked_sub(a: uint16, b: uint16) -> Option<uint16> {
    if b <= a { Option<uint16>::Some((a - b) as uint16) } else { Option<uint16>::None }
}
```

### `u16::abs_diff`

```click
function abs_diff(a: uint16, b: uint16) -> uint16 {
    if b <= a { (a - b) as uint16 } else { (b - a) as uint16 }
}
```

### `u32::min`

```click
function min(a: uint32, b: uint32) -> uint32 {
    if a <= b { a } else { b }
}
```

### `u32::max`

```click
function max(a: uint32, b: uint32) -> uint32 {
    if a <= b { b } else { a }
}
```

### `u32::wrapping_add`

```click
function wrapping_add(a: uint32, b: uint32) -> uint32 {
    a + b
}
```

### `u32::wrapping_sub`

```click
function wrapping_sub(a: uint32, b: uint32) -> uint32 {
    a - b
}
```

### `u32::wrapping_mul`

```click
function wrapping_mul(a: uint32, b: uint32) -> uint32 {
    a * b
}
```

### `u32::saturating_add`

```click
function saturating_add(a: uint32, b: uint32) -> uint32 {
    if to_integer(a) + to_integer(b) <= 4294967295 { a + b } else { 4294967295u32 }
}
```

### `u32::saturating_sub`

```click
function saturating_sub(a: uint32, b: uint32) -> uint32 {
    if b <= a { a - b } else { 0u32 }
}
```

### `u32::checked_add`

```click
function checked_add(a: uint32, b: uint32) -> Option<uint32> {
    if to_integer(a) + to_integer(b) <= 4294967295 {
        Option<uint32>::Some(a + b)
    } else {
        Option<uint32>::None
    }
}
```

### `u32::checked_mul`

```click
function checked_mul(a: uint32, b: uint32) -> Option<uint32> {
    if to_integer(a) * to_integer(b) <= 4294967295 {
        Option<uint32>::Some(a * b)
    } else {
        Option<uint32>::None
    }
}
```

### `u32::checked_sub`

```click
function checked_sub(a: uint32, b: uint32) -> Option<uint32> {
    if b <= a { Option<uint32>::Some(a - b) } else { Option<uint32>::None }
}
```

### `u32::abs_diff`

```click
function abs_diff(a: uint32, b: uint32) -> uint32 {
    if b <= a { a - b } else { b - a }
}
```

### `u32::multiply_to_integer`

```click
theorem multiply_to_integer(left: uint32, right: uint32) {
    requires right == 0u32 or left <= 4294967295u32 / right;
    ensures to_integer(left * right) == to_integer(left) * to_integer(right) by apply(integer::uint32_multiply_to_integer(left, right));
}
```

An in-range `u32` product is the Integer product: the Rust name of
[`integer::uint32_multiply_to_integer`](#integeruint32_multiply_to_integer),
proved by applying it.

**Verified use:** [`examples/rust-unsigned/arithmetic.click`](https://github.com/clicklang/click/blob/master/examples/rust-unsigned/arithmetic.click), [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md).

### `u64::min`

```click
function min(a: uint64, b: uint64) -> uint64 {
    if a <= b { a } else { b }
}
```

### `u64::max`

```click
function max(a: uint64, b: uint64) -> uint64 {
    if a <= b { b } else { a }
}
```

### `u64::wrapping_add`

```click
function wrapping_add(a: uint64, b: uint64) -> uint64 {
    a + b
}
```

### `u64::wrapping_sub`

```click
function wrapping_sub(a: uint64, b: uint64) -> uint64 {
    a - b
}
```

### `u64::wrapping_mul`

```click
function wrapping_mul(a: uint64, b: uint64) -> uint64 {
    a * b
}
```

### `u64::saturating_add`

```click
function saturating_add(a: uint64, b: uint64) -> uint64 {
    if to_integer(a) + to_integer(b) <= 18446744073709551615 { a + b } else { 18446744073709551615u64 }
}
```

### `u64::saturating_sub`

```click
function saturating_sub(a: uint64, b: uint64) -> uint64 {
    if b <= a { a - b } else { 0u64 }
}
```

### `u64::checked_add`

```click
function checked_add(a: uint64, b: uint64) -> Option<uint64> {
    if to_integer(a) + to_integer(b) <= 18446744073709551615 {
        Option<uint64>::Some(a + b)
    } else {
        Option<uint64>::None
    }
}
```

### `u64::checked_mul`

```click
function checked_mul(a: uint64, b: uint64) -> Option<uint64> {
    if to_integer(a) * to_integer(b) <= 18446744073709551615 {
        Option<uint64>::Some(a * b)
    } else {
        Option<uint64>::None
    }
}
```

### `u64::checked_sub`

```click
function checked_sub(a: uint64, b: uint64) -> Option<uint64> {
    if b <= a { Option<uint64>::Some(a - b) } else { Option<uint64>::None }
}
```

### `u64::abs_diff`

```click
function abs_diff(a: uint64, b: uint64) -> uint64 {
    if b <= a { a - b } else { b - a }
}
```

### `usize::min`

```click
function min(a: uint64, b: uint64) -> uint64 {
    if a <= b { a } else { b }
}
```

### `usize::max`

```click
function max(a: uint64, b: uint64) -> uint64 {
    if a <= b { b } else { a }
}
```

### `usize::wrapping_add`

```click
function wrapping_add(a: uint64, b: uint64) -> uint64 {
    a + b
}
```

### `usize::wrapping_sub`

```click
function wrapping_sub(a: uint64, b: uint64) -> uint64 {
    a - b
}
```

### `usize::wrapping_mul`

```click
function wrapping_mul(a: uint64, b: uint64) -> uint64 {
    a * b
}
```

### `usize::saturating_add`

```click
function saturating_add(a: uint64, b: uint64) -> uint64 {
    if to_integer(a) + to_integer(b) <= 18446744073709551615 { a + b } else { 18446744073709551615u64 }
}
```

### `usize::saturating_sub`

```click
function saturating_sub(a: uint64, b: uint64) -> uint64 {
    if b <= a { a - b } else { 0u64 }
}
```

### `usize::checked_add`

```click
function checked_add(a: uint64, b: uint64) -> Option<uint64> {
    if to_integer(a) + to_integer(b) <= 18446744073709551615 {
        Option<uint64>::Some(a + b)
    } else {
        Option<uint64>::None
    }
}
```

### `usize::checked_mul`

```click
function checked_mul(a: uint64, b: uint64) -> Option<uint64> {
    if to_integer(a) * to_integer(b) <= 18446744073709551615 {
        Option<uint64>::Some(a * b)
    } else {
        Option<uint64>::None
    }
}
```

### `usize::checked_sub`

```click
function checked_sub(a: uint64, b: uint64) -> Option<uint64> {
    if b <= a { Option<uint64>::Some(a - b) } else { Option<uint64>::None }
}
```

### `usize::abs_diff`

```click
function abs_diff(a: uint64, b: uint64) -> uint64 {
    if b <= a { a - b } else { b - a }
}
```

### `usize::product_bound_from_division`

```click
theorem product_bound_from_division(x: uint64, y: uint64) {
    requires y != 0u64;
    requires x <= 18446744073709551615u64 / y;
    ensures to_integer(x) * to_integer(y) <= to_integer(18446744073709551615u64) by apply(integer::uint64_product_bound_from_division(x, y));
}
```

A product bounded by division does not exceed `usize::MAX`: the Rust name of
[`integer::uint64_product_bound_from_division`](#integeruint64_product_bound_from_division),
proved by applying it.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md); `tests/rust_import.rs` applies it to imported Rust (`rust_usize_arithmetic_casts_and_expansion_verify`).

### `usize::multiply_to_integer`

```click
theorem multiply_to_integer(left: uint64, right: uint64) {
    requires to_integer(left) * to_integer(right) <= 18446744073709551615;
    ensures to_integer(left * right) == to_integer(left) * to_integer(right) by apply(integer::uint64_multiply_to_integer(left, right));
}
```

An in-range `usize` product is the Integer product: the Rust name of
[`integer::uint64_multiply_to_integer`](#integeruint64_multiply_to_integer),
proved by applying it.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md); `tests/rust_import.rs` applies it to imported Rust (`rust_usize_arithmetic_casts_and_expansion_verify`).

## `click::rust::option`

The proof helper in `library/rust/option.click` states the result of Rust's
`Option::unwrap_or`.

### `option::unwrap_or`

```click
function unwrap_or<T>(o: Option<T>, default: T) -> T {
    match o {
        Option::Some(value) => value,
        Option::None => default,
    }
}
```

`unwrap_or` returns the payload of `Some` or the supplied default.
A sidecar can write `click::rust::option::unwrap_or(o, d)` or selectively
import it with `import click::rust::option::{unwrap_or};`.

**Verified use:** [`core-methods/methods.click`](https://github.com/clicklang/click/blob/master/design/charon-trial/core-methods/methods.click).

## `click::rust::result`

The proof helper in `library/rust/result.click` states the result of Rust's
`Result::unwrap_or`.

### `result::unwrap_or`

```click
function unwrap_or<T, E>(r: Result<T, E>, default: T) -> T {
    match r {
        Result::Ok(value) => value,
        Result::Err(error) => default,
    }
}
```

`unwrap_or` returns the payload of `Ok` or the supplied default.
A sidecar can write `click::rust::result::unwrap_or(r, d)` or selectively
import it with `import click::rust::result::{unwrap_or};`.

**Verified use:** [`result-values/results.click`](https://github.com/clicklang/click/blob/master/design/charon-trial/result-values/results.click).

## `click::rust::vec`

Source: `library/rust/vec.click`, `import click::rust::vec;`.

### Rust vectors

`click::rust::vec` declares `Vec<T>`, the values a Rust vector holds, as a
primitive library type, with four operations and the axioms that relate them.
A sidecar reads them after `import click::rust::vec;` and proves claims about
vectors by citing the axioms, `apply(vec::len_push(v, x));`. The `type`, the
bodyless `function`s and the `axiom`s are forms only the built-in library
modules may declare; each axiom is trusted, not proved
([trust](../../concepts/trust.md#the-click-library)). Capacity and allocation
are outside the model.
A Rust `Vec<u32>` an import reads is this type at `uint32`, and its methods'
contracts are stated with these operations
([Vec values](../rust.md#vec-values)).

### `Vec`

```click
type Vec<T>;
```

A Rust vector's values: a finite sequence of fewer than 2^64 values of `T`. It is a primitive type, like `uint32`: it has no constructors, so a `match`, a proof `match` and `induct` refuse it, and the kernel reads each instance, `Vec<uint32>`, as a rigid type of its own. Its meaning is the four operations below and the axioms that relate them; two vectors that hold the same values are equal by `vec::extensionality`. A `spec enum` field cannot hold a `Vec` yet.

### `vec::len`

```click
function len<T>(v: Vec<T>) -> uint64;
```

The number of values in `v`. Opaque: `unfold` refuses it, since it has no definition.

### `vec::get`

```click
function get<T>(v: Vec<T>, i: uint64) -> T;
```

The value at index `i`. The axioms describe it only below `vec::len(v)`; past the end it names a value nothing constrains.

### `vec::push`

```click
function push<T>(v: Vec<T>, x: T) -> Vec<T>;
```

`v` with `x` appended.

### `vec::set`

```click
function set<T>(v: Vec<T>, i: uint64, x: T) -> Vec<T>;
```

`v` with the value at index `i` replaced by `x`. The axioms describe it only for `i` below `vec::len(v)`.

### `vec::len_push`

```click
axiom len_push<T>(v: Vec<T>, x: T) {
    requires vec::len(v) < 18446744073709551615u64;
    ensures vec::len(vec::push(v, x)) == vec::len(v) + 1;
}
```

**Axiom:** trusted, not proved.

### `vec::get_push_last`

```click
axiom get_push_last<T>(v: Vec<T>, x: T) {
    requires vec::len(v) < 18446744073709551615u64;
    ensures vec::get(vec::push(v, x), vec::len(v)) == x;
}
```

**Axiom:** trusted, not proved.

### `vec::get_push_kept`

```click
axiom get_push_kept<T>(v: Vec<T>, x: T, i: uint64) {
    requires i < vec::len(v);
    ensures vec::get(vec::push(v, x), i) == vec::get(v, i);
}
```

**Axiom:** trusted, not proved.

### `vec::len_set`

```click
axiom len_set<T>(v: Vec<T>, i: uint64, x: T) {
    requires i < vec::len(v);
    ensures vec::len(vec::set(v, i, x)) == vec::len(v);
}
```

**Axiom:** trusted, not proved.

### `vec::get_set_same`

```click
axiom get_set_same<T>(v: Vec<T>, i: uint64, x: T) {
    requires i < vec::len(v);
    ensures vec::get(vec::set(v, i, x), i) == x;
}
```

**Axiom:** trusted, not proved.

### `vec::get_set_other`

```click
axiom get_set_other<T>(v: Vec<T>, i: uint64, j: uint64, x: T) {
    requires i < vec::len(v);
    requires j < vec::len(v);
    requires i != j;
    ensures vec::get(vec::set(v, i, x), j) == vec::get(v, j);
}
```

**Axiom:** trusted, not proved.

### `vec::extensionality`

```click
axiom extensionality<T>(v: Vec<T>, w: Vec<T>) {
    requires vec::len(v) == vec::len(w);
    requires forall (i: uint64) { i < vec::len(v) implies vec::get(v, i) == vec::get(w, i) };
    ensures v == w;
}
```

**Axiom:** trusted, not proved.

## `click::rust::slice`

Source: `library/rust/slice.click`, `import click::rust::slice;`.

### Rust slices

`Slice<T>` is the built-in type of a Rust slice, `&[T]`, and `Str` the type
of `&str`: one value, a wide pointer holding its data pointer and its
length. `==`
on slices is identity, the same pointer and the same length. A slice value
grants no access: reading `s[i]` reads memory through its pointer under the
caller's `views` or `owns`. `click::rust::slice` names the type's operations,
after `import click::rust::slice;`. None has a body: each is a component or
the constructor of the built-in value, read or built in place, so
`slice::len(slice::from_raw_parts(p, n))` is `n` with no `unfold`. A Rust
sidecar writes them with Rust's syntax, `s.len()`, `s.as_ptr()`, `s[i]` and
`s[a..b]`, and each slice is one argument of a pure-function call, so a
pointer and a length are passed as `slice::from_raw_parts(p, n)`
([pure functions](../rust.md)). A slice parameter of a `fn` is lowered as
its pointer and its length; passed to a pure function, it is the slice
`slice::from_raw_parts(bytes, bytes.len())` of the two.

### `slice::len`

```click
function len<T>(s: Slice<T>) -> uint64;
```

The number of elements, Rust's `s.len()`.

### `slice::as_ptr`

```click
function as_ptr<T>(s: Slice<T>) -> T*;
```

The data pointer, Rust's `s.as_ptr()`.

### `slice::from_raw_parts`

```click
function from_raw_parts<T>(p: T*, n: uint64) -> Slice<T>;
```

The slice with data `p` and length `n`, Rust's
`core::slice::from_raw_parts(p, n)`. Building one owes nothing.

### `slice::subslice`

```click
function subslice<T>(s: Slice<T>, start: uint64, end: uint64) -> Slice<T>;
```

The subslice `s[start..end]`: the slice with data `s.as_ptr() + start` and
length `end - start`. A call owes `start <= end` and `end <= s.len()` where
it is evaluated, guarded as every evaluation condition is, where Rust panics
otherwise. A Rust sidecar's subslice `s[a..b]` is `slice::subslice(s, a,
b)`, and prints as `s[a..b]`.

## `click::rust::str`

Source: `library/rust/str.click`, `import click::rust::str;`, implied by a
Rust sidecar's `&str` in a value position.

### Rust string slices

`Str` is the built-in type of a Rust string slice, `&str`: the same wide
pointer as a byte slice, its data pointer and its length in bytes, at its
own type. A `Str` is no `Slice<T>`: a generic `Slice<T>` parameter, a slice
method other than `len` and `as_ptr`, an index and a comparison with a byte
slice each refuse it, and `str::as_bytes` gives its bytes as a
`Slice<uint8>`. `==` on string slices is identity. A string slice grants no
access. [Rust core calls](#rust-string-slice-methods) provide UTF-8
validity for their string arguments. The four component operations below
have no body. `len` and `as_ptr` read the component in
place, and `as_bytes` and `from_utf8_unchecked` are casts between the two
slice types, which keep the data pointer and the length, so
`str::as_bytes(s).len()` is `s.len()` and
`str::from_utf8_unchecked(s.as_bytes())` is `s` with no `unfold`. A Rust
sidecar writes `s.len()`, `s.as_ptr()` and `s.as_bytes()`, and a failure
prints a string slice, and one built from bytes, in those spellings and
`click::rust::str::from_utf8_unchecked(v)`. A `&str` parameter of a `fn` is
one string slice; its contract reads `s.len()` and `s.as_ptr()`, and its
bytes as `click::rust::str::as_bytes(s)`, which a call of `s.as_bytes()` in
the code returns ([string slices](../rust.md#string-slices)).

### `str::len`

```click
function len(s: Str) -> uint64;
```

The length in bytes, Rust's `s.len()`.

### `str::as_ptr`

```click
function as_ptr(s: Str) -> uint8*;
```

The data pointer, Rust's `s.as_ptr()`.

### `str::as_bytes`

```click
function as_bytes(s: Str) -> Slice<uint8>;
```

The same bytes as a byte slice, Rust's `s.as_bytes()`: the same data
pointer and length at the type `Slice<uint8>`.

### `str::from_utf8_unchecked`

```click
function from_utf8_unchecked(v: Slice<uint8>) -> Str;
```

The byte slice `v` as a string slice, Rust's
`core::str::from_utf8_unchecked(v)`: the same data pointer and length at the
type `Str`. This logical retyping alone supplies no proof of UTF-8 validity.


### `str::equal`

```click
predicate equal(left: Str, right: Str) {
    bytes::same_content(str::as_ptr(left), str::len(left), str::as_ptr(right), str::len(right))
}
```

Compares all UTF-8 bytes, including embedded zeros. Logical equality of string slices also requires equal data pointers. The caller needs access to the bytes.

**Verified use:** `mdtests/byte_content_equality.md`.

### `str::starts_with`

```click
predicate starts_with(s: Str, pattern: Str) {
    bytes::starts_with(str::as_ptr(s), str::len(s), str::as_ptr(pattern), str::len(pattern))
}
```

Apply [`bytes::starts_with`](#bytesstarts_with) to both UTF-8 byte sequences.
The slices can come from different allocations.

**Verified use:** `mdtests/stdlib_every_symbol.md`.

### `str::ends_with`

```click
predicate ends_with(s: Str, pattern: Str) {
    bytes::ends_with(str::as_ptr(s), str::len(s), str::as_ptr(pattern), str::len(pattern))
}
```

Apply [`bytes::ends_with`](#bytesends_with) to both UTF-8 byte sequences.
The slices can come from different allocations.

**Verified use:** `mdtests/stdlib_every_symbol.md`.

### `ParseIntError`

```click
spec enum ParseIntError { Empty, InvalidDigit, PosOverflow, NegOverflow, Zero }
```

This Rust error type is imported with the core type of the same name. Each variant models one `IntErrorKind` in the supported toolchain. The [`str::parse` contract](#rust-string-slice-methods) leaves the kind unspecified.

**Verified use:** `tests/rust_import.rs::charon_str_parse_u32`.

### `str::u32_start`

```click
function u32_start(s: Str) -> uint64 {
    if str::len(s) > 0u64 and str::as_ptr(s)[0u64] == 43u8 {
        1u64
    } else {
        0u64
    }
}
```

Return the offset of the digits, one after a leading ASCII plus and zero otherwise.

**Verified use:** `mdtests/stdlib_every_symbol.md`.

### `str::valid_u32`

```click
predicate valid_u32(s: Str) {
    bytes::valid_decimal_u32(str::as_ptr(s) + str::u32_start(s), str::len(s) - str::u32_start(s))
}
```

Check for a nonempty decimal digit sequence after an optional plus, with every prefix in range for `u32`.

**Verified use:** `mdtests/stdlib_every_symbol.md`.

### `str::u32_value`

```click
function u32_value(s: Str) -> Integer {
    bytes::decimal_value(str::as_ptr(s) + str::u32_start(s), str::len(s) - str::u32_start(s))
}
```

Compute the mathematical decimal value after the optional plus. Use [`str::valid_u32`](#strvalid_u32) to check that parsing succeeds.

**Verified use:** `mdtests/stdlib_every_symbol.md`.

### `str::trimmed_ascii`

```click
predicate trimmed_ascii(s: Str, trimmed: Str) {
    exists (lo: uint64, hi: uint64) {
        lo <= hi and hi <= str::len(s) and
        bytes::ascii_trim(str::as_ptr(s), str::len(s), lo, hi) and
        str::len(trimmed) == hi - lo and str::as_ptr(trimmed) == str::as_ptr(s) + lo
    }
}
```

The result borrows the exact [trimmed byte range](#bytesascii_trim)
of the input. Its pointer and length identify the entire interior, including
any whitespace between two non-whitespace bytes.

**Verified use:** `mdtests/ascii_trim.md`.

## Rust core interfaces

The Rust importer appends `library/rust/core.interface.click` or
`library/rust/index.interface.click` when an import calls one of its methods,
and writes each generic `extern fn` block out at each element type a call
names, `Vec::push<u32>`. A block no call names is dropped. The integer
core-method contracts are in [Rust integer methods](#rust-integer-methods).

### `Vec<T>` methods

```click
type Vec<T> {
    abstract;
}
fn Vec::new<T>() -> Vec<T> {
    produces Vec<T>(result);
    ensures click::rust::vec::len(result) == 0u64;
}
fn Vec::with_capacity<T>(capacity: usize) -> Vec<T> {
    produces Vec<T>(result);
    ensures click::rust::vec::len(result) == 0u64;
}
fn Vec::push<T>(v: &mut Vec<T>, x: T) {
    owns *v;
    consumes Vec<T>(*v);
    moves_in T(x);
    produces Vec<T>(*v);
    requires click::rust::vec::len(*v) < 18446744073709551615u64;
    ensures *v == click::rust::vec::push(old(*v), x);
    ensures click::rust::vec::len(*v) == click::rust::vec::len(old(*v)) + 1;
    ensures click::rust::vec::get(*v, click::rust::vec::len(old(*v))) == x;
    ensures forall (k: usize) { k < click::rust::vec::len(old(*v)) implies click::rust::vec::get(*v, k) == click::rust::vec::get(old(*v), k) };
}
fn Vec::pop<T>(v: &mut Vec<T>) -> Option<T> {
    owns *v;
    consumes Vec<T>(*v);
    produces Vec<T>(*v);
    moves_out Option<T>(result);
    ensures click::rust::vec::len(old(*v)) == 0u64 implies *v == old(*v);
    ensures click::rust::vec::len(old(*v)) == 0u64 implies result == Option<T>::None;
    ensures 0u64 < click::rust::vec::len(old(*v)) implies click::rust::vec::len(*v) == click::rust::vec::len(old(*v)) - 1;
    ensures 0u64 < click::rust::vec::len(old(*v)) implies result == Option<T>::Some(click::rust::vec::get(old(*v), click::rust::vec::len(*v)));
    ensures forall (k: usize) { k < click::rust::vec::len(*v) implies click::rust::vec::get(*v, k) == click::rust::vec::get(old(*v), k) };
}
fn Vec::remove<T>(v: &mut Vec<T>, index: usize) -> T {
    owns *v;
    consumes Vec<T>(*v);
    requires index < click::rust::vec::len(*v);
    produces Vec<T>(*v);
    moves_out T(result);
    ensures result == click::rust::vec::get(old(*v), index);
    ensures click::rust::vec::len(*v) == click::rust::vec::len(old(*v)) - 1;
    ensures forall (k: usize) { k < index implies click::rust::vec::get(*v, k) == click::rust::vec::get(old(*v), k) };
    ensures forall (k: usize) { index <= k and k < click::rust::vec::len(*v) implies click::rust::vec::get(*v, k) == click::rust::vec::get(old(*v), k + 1) };
}

fn Vec::len<T>(v: &Vec<T>) -> usize {
    views *v;
    views Vec<T>(*v);
    ensures result == click::rust::vec::len(old(*v));
}
resource element_view<Vector, Element>(slot: *const Element, before: Vector) {
    views *slot;
    views Element(*slot);
    views Vector(before);
}
fn Vec::index<T>(v: &Vec<T>, i: usize) -> &T {
    views *v;
    views Vec<T>(*v) as backing;
    requires i < click::rust::vec::len(*v);
    projects element_view<Vec<T>, T>(result, old(*v)) from backing;
    ensures *result == click::rust::vec::get(old(*v), i);
}
fn Vec::index::on_expiry<T>(v: &Vec<T>, i: usize, slot: &T) {
    views *v;
    consumes element_view<Vec<T>, T>(slot, *v);
}
abstract resource element_loan<Vector, Element>(owner: *mut Vector, i: usize, slot: *mut Element, before: Vector);
fn Vec::index_mut<T>(v: &mut Vec<T>, i: usize) -> &mut T {
    owns *v;
    consumes Vec<T>(*v);
    requires i < click::rust::vec::len(*v);
    produces element_loan<Vec<T>, T>(v, i, result, old(*v));
    produces *result;
    moves_out T(*result);
    ensures *v == old(*v);
    ensures *result == click::rust::vec::get(old(*v), i);
}
fn Vec::index_mut::on_expiry<T>(v: &mut Vec<T>, i: usize, slot: &mut T, before: Vec<T>) {
    consumes element_loan<Vec<T>, T>(v, i, slot, before);
    consumes *slot;
    moves_in T(*slot);
    owns *v;
    produces Vec<T>(*v);
    ensures *v == click::rust::vec::set(before, i, old(*slot));
    ensures click::rust::vec::len(*v) == click::rust::vec::len(before);
    ensures click::rust::vec::get(*v, i) == old(*slot);
    ensures forall (k: usize) { k < click::rust::vec::len(*v) and k != i implies click::rust::vec::get(*v, k) == click::rust::vec::get(before, k) };
}
```

**Meaning:** Each vector owns its backing storage and the resources of its
initialized elements. The [logical sequence](#rust-vectors) determines
length and element values. Sequence equality alone gives no ownership.
A push moves in the new element's resource. A pop moves the last
element's resource through `Some` and leaves the shorter vector with the
caller. Popping an empty vector returns `None`. Removing an element at
`index` requires `index < v.len()`. It returns the selected element and
its resource, leaves the earlier elements in place and shifts every later
element left by one. Drop consumes the remaining
vector, including any elements still in it. Shared borrows grant a view.
Both index operations require an in-bounds index. A shared loan projects
read access to the element cell and its value's type resource. It also
keeps a view of the vector so other readers can borrow a slot while the
buffer owner is suspended. The last reader releases the backing. An
exclusive loan gives the caller the cell and moves out its type resource.
The caller keeps the header. The loan token identifies the vector,
index, slot and original sequence. Expiry consumes this token, the cell
and its current payload, then restores the buffer owner with exactly
that element replaced.
The caller can reuse the vector after the loan.
The [intact transfers](../language/index.md#read-and-write-resources) on
push, pop and remove preserve an element's owned cells and their allocations.
The vector can reallocate its own storage independently.

**Kind:** Each contract is a trusted Rust core assumption. Capacity and the
backing address are private. The model assumes successful allocation on
normal return and requires room below `u64::MAX` before a push.

**Verified use:** [The vector tests](https://github.com/clicklang/click/blob/master/tests/rust_import.rs)
check [scalar reads](https://github.com/clicklang/click/blob/master/design/charon-trial/vec-values/vecs.rs)
in `charon_vec_values_read_as_the_library_vec` and
[generic owners](https://github.com/clicklang/click/blob/master/design/charon-trial/owned-vectors/vecs.rs)
in `charon_vectors_transfer_each_element_once`. The
[removal proofs](https://github.com/clicklang/click/blob/master/design/charon-trial/vector-removal/slots.click)
check the shifted suffix and recover a removed box after dropping the
remaining vector. The
[element loan fixture](https://github.com/clicklang/click/blob/master/design/charon-trial/borrowed-vectors/slots.rs)
uses both shared and mutable indexing, including reads, writes and moves
through `Vec<Option<Box<T>>>`. The tests reject an unchecked index, a
mutation with only header ownership and duplicate element transfers.
The [returned element fixture](https://github.com/clicklang/click/blob/master/design/charon-trial/returned-elements/slots.click)
checks [getters](../rust.md#returning-a-borrowed-element) that pass either
loan to their caller. The same expiry contracts apply at the last use
in the caller.

### `Box<T>`

```click
type Box<T> {
    owns allocation(self, sizeof(T));
    owns *self;
    owns T(*self);
}
fn Box::new<T>(x: T) -> Box<T> {
    allocates(result, sizeof(T));
    consumes T(x);
    produces *result;
    produces T(*result);
    ensures result != 0;
    ensures aligned(result, alignof(T));
    ensures *result == x;
}
fn Box::drop<T>(b: Box<T>) {
    consumes allocation(b, sizeof(T));
    consumes uninitialized(*b);
}
```

**Meaning:** A box owns its allocation, `sizeof(T)` bytes, the value in
it, and what that value owns, `T(*self)`: its [type
resource](../rust.md#type-resources), `Box<R>(b)`, holds all three.
`Box::new(x)` consumes what `x` owns, `T(x)`, and the box holds it.
`T(v)` is nothing for a scalar, a `Copy` type parameter, or a crate struct;
an unbounded type parameter's is the opaque resource `T` ([Boxes](../rust.md#boxes)). `Box::new(x)` moves `x` into an allocation the call creates
([fresh allocations](../language/c.md#fresh-allocations)); allocation
failure aborts, so it returns only a non-null box. `Box::drop(b)` is
`<Box<T> as Drop>::drop`, which the compiler calls after the contents'
drop glue or after they were moved out, and frees the allocation; it needs
the box's storage, initialized or not, and no alignment. A zero-sized `T`'s
allocation is zero bytes: Rust calls no allocator and returns a dangling,
non-null pointer, which holds no block, whose free frees nothing, and whose
address may be another such box's ([Boxes](../rust.md#boxes)). The
contracts hold at every `T`, an abstract one included. The importer calls
these for `Box::new` and for each box's drop, at the boxed struct
(`Box::new<boxed::Cell>`), symbolic layouts included
([Boxes](../rust.md#boxes)).

**Kind:** Rust core model. Each declaration is an explicit verification assumption, reported as `Rust core`.

**Verified use:** [`tests/rust_import.rs`](https://github.com/clicklang/click/blob/master/tests/rust_import.rs) verifies [`design/charon-trial/boxes`](https://github.com/clicklang/click/blob/master/design/charon-trial/boxes/boxed.rs) in `charon_boxes_allocate_read_write_and_free_their_struct`, [`design/charon-trial/recursive-drop`](https://github.com/clicklang/click/blob/master/design/charon-trial/recursive-drop/list.rs) in `charon_recursive_drop_frees_every_node`, [`design/charon-trial/generic-stack`](https://github.com/clicklang/click/blob/master/design/charon-trial/generic-stack/stack.rs) in `charon_generic_stack_verifies_once_for_every_type`, [`design/charon-trial/zero-sized-boxes`](https://github.com/clicklang/click/blob/master/design/charon-trial/zero-sized-boxes/marker.rs) in `charon_zero_sized_boxes_own_a_zero_byte_allocation`, and [`design/charon-trial/generic-boxes`](https://github.com/clicklang/click/blob/master/design/charon-trial/generic-boxes/boxes.rs) in `charon_generic_boxes_verify_once_for_every_type`, and [`design/charon-trial/owned-generics`](https://github.com/clicklang/click/blob/master/design/charon-trial/owned-generics/owned.rs) in `charon_owned_generics_move_what_a_value_owns`.

### `mem::drop<T>`

```click
fn mem::drop<T>(x: T) {
    consumes T(x);
    ensures true;
}
```

**Meaning:** `core::mem::drop(x)` drops `x`, consuming what it owns,
`T(x)`: nothing for a scalar, a `Copy` type parameter, or a crate struct;
the box's resource for a box; what its fields own for a generic struct with
no box field. It is the abstract drop
([Boxes](../rust.md#boxes)): the importer calls it for the compiler's drop
of a value of a type parameter (`mem::drop<T>`) or of such a generic struct
(`mem::drop<Wrap<T>>`), whether the value is a local or the value in a box,
which is dropped before `Box::drop` frees the box (`mem::drop<T>(*b)`, then
`Box::drop<T>(b)`). A box in a box is dropped by Rust's box drop again, not
by this call. At an instance it is the type's drop glue, which consumes the
same resource.

**Kind:** Rust core model. Each declaration is an explicit verification assumption, reported as `Rust core`.

**Verified use:** [`tests/rust_import.rs`](https://github.com/clicklang/click/blob/master/tests/rust_import.rs) verifies [`design/charon-trial/owned-generics`](https://github.com/clicklang/click/blob/master/design/charon-trial/owned-generics/owned.rs) in `charon_owned_generics_move_what_a_value_owns`: `discard_nested` frees both boxes of a `Box<Box<u32>>` through `discard_box`'s `mem::drop<T>`, `wrap_nested` frees the box in a `Wrap<Box<u32>>`, and a `discard_box` or `discard_wrap` that also hands back what it dropped is refused.

### `mem::swap<T>`

```click
fn mem::swap<T>(x: &mut T, y: &mut T) {
    owns *x;
    owns *y;
    ensures *x == old(*y);
    ensures *y == old(*x);
}
```

**Meaning:** `std::mem::swap` resolves to `core::mem::swap`. The caller
supplies two initialized writable places of the same supported type.
The call exchanges their values without a copy bound or a destructor call.
The contract needs only the slots. Resources for the values stay with
the caller, who can use the equalities to recover them at the new places.

**Kind:** Rust core model. Each declaration is an explicit verification assumption, reported as `Rust core`.

**Verified use:** [`tests/rust_import/core_methods.rs`](https://github.com/clicklang/click/blob/master/tests/rust_import/core_methods.rs)
checks the [generic swap callers](https://github.com/clicklang/click/blob/master/design/charon-trial/generic-swap/swap.rs)
and rejects a read-only slot and a duplicate claim to the transferred option.

### `slice::swap<T>`

```click
fn slice::swap<T>(s: &mut [T], a: usize, b: usize) {
    owns *s;
    requires a < s.len();
    requires b < s.len();
    ensures s[a] == old(s[b]);
    ensures s[b] == old(s[a]);
    ensures forall (k: usize) { k < s.len() and k != a and k != b implies s[k] == old(s[k]) };
}
```

**Meaning:** `<[T]>::swap(s, a, b)` owns the slice, requires both indices in
bounds, as Rust panics otherwise, and exchanges the two elements, leaving
every other element unchanged.

**Kind:** Rust core model. Each declaration is an explicit verification assumption, reported as `Rust core`.

**Verified use:** [`tests/rust_import/core_methods.rs`](https://github.com/clicklang/click/blob/master/tests/rust_import/core_methods.rs) verifies `exchange`, `swap_bytes` and `reverse_three` in [`design/charon-trial/core-methods/methods.rs`](https://github.com/clicklang/click/blob/master/design/charon-trial/core-methods/methods.rs), and refuses a `swap` index not shown in bounds.

### `slice::split_at<T>`

```click
fn slice::split_at<T>(s: &[T], mid: usize) -> (&[T], &[T]) {
    requires mid <= s.len();
    ensures result == (s[..mid], s[mid..]);
}
```

**Meaning:** `<[T]>::split_at(s, mid)` on a shared slice requires the
midpoint in bounds, as Rust panics otherwise, and returns the pair of
subslices `s[..mid]` and `s[mid..]`, one value of the tuple `(&[T], &[T])`
([tuples](../rust.md#tuples)). A shared slice owns nothing, so the call
reads no memory and lends none: a read through either half needs the
caller's `views` of the source, as a read of `s[..mid]` does. The
importer calls it for `split_at` on a shared slice of any integer element
at that element, `slice::split_at<u8>` or `slice::split_at<u32>`;
[`slice::split_at_mut<T>`](#slicesplit_at_mutt)
is the mutable split.

**Kind:** Rust core model. Each declaration is an explicit verification assumption, reported as `Rust core`.

**Verified use:** [`tests/rust_import/split_slices.rs`](https://github.com/clicklang/click/blob/master/tests/rust_import/split_slices.rs) verifies [`design/charon-trial/split-slices`](https://github.com/clicklang/click/blob/master/design/charon-trial/split-slices/split.rs) in `charon_split_at_original_tools_agree`, and `charon_split_at_empty_endpoints_and_full_width_lengths` refuses a midpoint past the end. [`src/languages/rust/charon/split_slices_tests.rs`](https://github.com/clicklang/click/blob/master/src/languages/rust/charon/split_slices_tests.rs) verifies the `&[u32]` splits of [`design/charon-trial/split-slices/widths.rs`](https://github.com/clicklang/click/blob/master/design/charon-trial/split-slices/widths.rs) in `charon_split_at_splits_slices_of_other_widths`.

### `slice::split_at_mut<T>`

```click
fn slice::split_at_mut<T>(s: &mut [T], mid: usize) -> (&mut [T], &mut [T]) {
    requires mid <= s.len();
    ensures result == (s[..mid], s[mid..]);
}
```

**Meaning:** `<[T]>::split_at_mut(s, mid)` on a mutable slice requires the
midpoint in bounds and returns the pair of subslices `s[..mid]` and
`s[mid..]`, one value of the tuple `(&mut [T], &mut [T])`. The contract has
no ownership clause: a Rust reference is the address of the place it
borrows, and rustc has checked the borrows, so the call reads and writes no
memory. A write through either half is a write of the source under the
caller's `owns` of it (`left[i]` is `s[i]`, `right[j]` is `s[mid + j]`),
and passing a half to a callee that `owns` it lends that sub-range of what
the caller holds. The importer calls it for `split_at_mut` on a mutable
slice of any integer element at that element, `slice::split_at_mut<u8>` or
`slice::split_at_mut<i64>`.

**Kind:** Rust core model. Each declaration is an explicit verification assumption, reported as `Rust core`.

**Verified use:** [`src/languages/rust/charon/split_slices_tests.rs`](https://github.com/clicklang/click/blob/master/src/languages/rust/charon/split_slices_tests.rs) verifies [`design/charon-trial/split-slices/mutable.rs`](https://github.com/clicklang/click/blob/master/design/charon-trial/split-slices/mutable.rs) in `charon_split_at_mut_writes_through_both_halves`, which writes through both halves directly and through a callee, and refuses false contents, a swapped pair and an unshown midpoint; `charon_split_at_splits_slices_of_other_widths` does the same for the `&mut [i64]` splits of [`design/charon-trial/split-slices/widths.rs`](https://github.com/clicklang/click/blob/master/design/charon-trial/split-slices/widths.rs).

### `Option::take<T>`

```click
fn Option::take<T>(o: &mut Option<T>) -> Option<T> {
    owns *o;
    ensures result == old(*o);
    ensures *o == Option<T>::None;
}
```

**Meaning:** `o.take()` is `mem::replace(o, None)`: it returns the option
`*o` held and leaves `None` there. Both `Option::take<u32>` and
`Option::take<Box<T>>` use this contract. It writes the slot and leaves
the payload storage alone. See [type resources](../rust.md#type-resources).

**Kind:** Rust core model. Each declaration is an explicit verification assumption, reported as `Rust core`.

**Verified use:** [`tests/rust_import.rs`](https://github.com/clicklang/click/blob/master/tests/rust_import.rs)
checks the scalar and boxed calls in [`option-take`](https://github.com/clicklang/click/blob/master/design/charon-trial/option-take/take.rs).
The [`owned-options` proof](https://github.com/clicklang/click/blob/master/design/charon-trial/owned-options/slot.click)
checks that a generic caller can take twice and recover the original payload.

### `Option<T>` and `Result<T, E>` unwrapping

```click
fn Option::unwrap<T>(o: Option<T>) -> T {
    moves_in Option<T>(o);
    moves_out T(result);
    requires o != Option<T>::None;
    ensures o == Option<T>::Some(result);
    ensures forall (v: T) { o == Option<T>::Some(v) implies result == old(v) };
}
fn Option::expect<T>(o: Option<T>) -> T {
    moves_in Option<T>(o);
    moves_out T(result);
    requires o != Option<T>::None;
    ensures o == Option<T>::Some(result);
    ensures forall (v: T) { o == Option<T>::Some(v) implies result == old(v) };
}
fn Option::unwrap_or<T>(o: Option<T>, d: T) -> T {
    consumes Option<T>(o);
    consumes T(d);
    produces T(result);
    ensures result == click::rust::option::unwrap_or(o, d);
    ensures forall (v: T) { o == Option<T>::Some(v) implies result == old(v) };
    ensures o == Option<T>::None implies result == d;
}
fn Result::unwrap<T, E>(r: Result<T, E>) -> T {
    consumes Result<T, E>(r);
    produces T(result);
    requires exists (value: T) { r == Result<T, E>::Ok(value) };
    ensures r == Result<T, E>::Ok(result);
    ensures forall (v: T) { r == Result<T, E>::Ok(v) implies result == old(v) };
}
fn Result::expect<T, E>(r: Result<T, E>) -> T {
    consumes Result<T, E>(r);
    produces T(result);
    requires exists (value: T) { r == Result<T, E>::Ok(value) };
    ensures r == Result<T, E>::Ok(result);
    ensures forall (v: T) { r == Result<T, E>::Ok(v) implies result == old(v) };
}
fn Result::unwrap_or<T, E>(r: Result<T, E>, d: T) -> T {
    consumes Result<T, E>(r);
    consumes T(d);
    produces T(result);
    ensures result == click::rust::result::unwrap_or(r, d);
    ensures forall (v: T) { r == Result<T, E>::Ok(v) implies result == old(v) };
    ensures (match r { Result::Ok(v) => false, Result::Err(e) => true }) implies result == d;
}
```

**Meaning:** `unwrap` and `expect` require `Some` or `Ok`, as Rust panics
otherwise, and return its payload; `expect`'s message serves the panic alone
and is not passed. `unwrap_or` is the library's `option::unwrap_or` or
`result::unwrap_or`. The receiver transfers its active payload's resource.
An option's `unwrap` and `expect` transfer the contents of an owner
intact, including the allocation inside a nested `Some(Some(b))`.
`unwrap_or` also consumes the default. Only the selected result returns
its type resource. The equality with `old(v)` preserves the payload's
value across the call, including the cell of a box. When the default
is selected, `result == d` gives the corresponding guarantee for it.
Scalar arguments transfer no resources. The error type of these `Result`
methods must be a scalar.

**Kind:** Rust core model. Each declaration is an explicit verification assumption, reported as `Rust core`.

**Verified use:** [`owned-options`](https://github.com/clicklang/click/blob/master/design/charon-trial/owned-options/slot.click) verifies the transfer at `Box<T>`.
[`tests/rust_import/panics.rs`](https://github.com/clicklang/click/blob/master/tests/rust_import/panics.rs) verifies `unwrapped` and `expected` in [`design/charon-trial/panics/panics.rs`](https://github.com/clicklang/click/blob/master/design/charon-trial/panics/panics.rs) and refuses an unwrap not shown `Some`; [`tests/rust_import.rs`](https://github.com/clicklang/click/blob/master/tests/rust_import.rs) verifies `Result` `unwrap`, `expect` and `unwrap_or` in [`design/charon-trial/result-values/results.rs`](https://github.com/clicklang/click/blob/master/design/charon-trial/result-values/results.rs) in `charon_result_values_read_as_click_results`; [`tests/rust_import/core_methods.rs`](https://github.com/clicklang/click/blob/master/tests/rust_import/core_methods.rs) verifies `Option::unwrap_or` in [`design/charon-trial/core-methods/methods.rs`](https://github.com/clicklang/click/blob/master/design/charon-trial/core-methods/methods.rs).

## Rust integer methods

Source: `library/rust/integers.interface.click`, one contract per Rust integer core
method and type, each on one line. This file is not a module: the Rust
importer appends to a sidecar the line of each method an import calls, and
only those, so a contract at a type no call names, `Option<i8>`, is never
read. Arithmetic methods state their results with the specification function of the same
path in [`click::rust::i8` through `click::rust::usize`](#clickrusti8-through-clickrustusize);
the `extern`'s own path, `u32::min`, names the program's function, never the
library function ([core library methods](../rust.md#core-library-methods)).

### ASCII digits

```click
fn u8::is_ascii_digit(b: &u8) -> bool { views *b; ensures result implies click::bytes::ascii_digit(*b); ensures not result implies not click::bytes::ascii_digit(*b); }
```

The method reads the receiver and tests [`bytes::ascii_digit`](#bytesascii_digit).

**Verified use:** [`tests/rust_import.rs`](https://github.com/clicklang/click/blob/master/tests/rust_import.rs) checks both outcomes in `charon_byte_ascii_digit`.

### ASCII whitespace

```click
fn u8::is_ascii_whitespace(b: &u8) -> bool { views *b; ensures result implies click::bytes::ascii_whitespace(*b); ensures not result implies not click::bytes::ascii_whitespace(*b); }
```

The method reads a shared byte and reports whether it satisfies
[`bytes::ascii_whitespace`](#bytesascii_whitespace).

**Verified use:** `charon_byte_ascii_whitespace` in [`tests/rust_import.rs`](https://github.com/clicklang/click/blob/master/tests/rust_import.rs).

### Integer `min` and `max`

```click
fn i8::min(a: i8, b: i8) -> i8 { ensures result == click::rust::i8::min(a, b); }
fn i8::max(a: i8, b: i8) -> i8 { ensures result == click::rust::i8::max(a, b); }
fn i16::min(a: i16, b: i16) -> i16 { ensures result == click::rust::i16::min(a, b); }
fn i16::max(a: i16, b: i16) -> i16 { ensures result == click::rust::i16::max(a, b); }
fn i32::min(a: i32, b: i32) -> i32 { ensures result == click::rust::i32::min(a, b); }
fn i32::max(a: i32, b: i32) -> i32 { ensures result == click::rust::i32::max(a, b); }
fn i64::min(a: i64, b: i64) -> i64 { ensures result == click::rust::i64::min(a, b); }
fn i64::max(a: i64, b: i64) -> i64 { ensures result == click::rust::i64::max(a, b); }
fn isize::min(a: isize, b: isize) -> isize { ensures result == click::rust::isize::min(a, b); }
fn isize::max(a: isize, b: isize) -> isize { ensures result == click::rust::isize::max(a, b); }
fn u8::min(a: u8, b: u8) -> u8 { ensures result == click::rust::u8::min(a, b); }
fn u8::max(a: u8, b: u8) -> u8 { ensures result == click::rust::u8::max(a, b); }
fn u16::min(a: u16, b: u16) -> u16 { ensures result == click::rust::u16::min(a, b); }
fn u16::max(a: u16, b: u16) -> u16 { ensures result == click::rust::u16::max(a, b); }
fn u32::min(a: u32, b: u32) -> u32 { ensures result == click::rust::u32::min(a, b); }
fn u32::max(a: u32, b: u32) -> u32 { ensures result == click::rust::u32::max(a, b); }
fn u64::min(a: u64, b: u64) -> u64 { ensures result == click::rust::u64::min(a, b); }
fn u64::max(a: u64, b: u64) -> u64 { ensures result == click::rust::u64::max(a, b); }
fn usize::min(a: usize, b: usize) -> usize { ensures result == click::rust::usize::min(a, b); }
fn usize::max(a: usize, b: usize) -> usize { ensures result == click::rust::usize::max(a, b); }
```

**Meaning:** `a.min(b)` and `a.max(b)`, of `Ord` at an integer type, are the library's
`min` and `max` of that type.

**Kind:** Rust core model. Each declaration is an explicit verification assumption, reported as `Rust core`.

**Verified use:** [`tests/rust_import/core_methods.rs`](https://github.com/clicklang/click/blob/master/tests/rust_import/core_methods.rs) verifies `smaller`, `larger` and `fewer` in [`design/charon-trial/core-methods/methods.rs`](https://github.com/clicklang/click/blob/master/design/charon-trial/core-methods/methods.rs), and refuses a wrong claim about `smaller(1, 2)`.

### Integer wrapping arithmetic

```click
fn i8::wrapping_add(a: i8, b: i8) -> i8 { ensures result == click::rust::i8::wrapping_add(a, b); }
fn i8::wrapping_sub(a: i8, b: i8) -> i8 { ensures result == click::rust::i8::wrapping_sub(a, b); }
fn i8::wrapping_mul(a: i8, b: i8) -> i8 { ensures result == click::rust::i8::wrapping_mul(a, b); }
fn i16::wrapping_add(a: i16, b: i16) -> i16 { ensures result == click::rust::i16::wrapping_add(a, b); }
fn i16::wrapping_sub(a: i16, b: i16) -> i16 { ensures result == click::rust::i16::wrapping_sub(a, b); }
fn i16::wrapping_mul(a: i16, b: i16) -> i16 { ensures result == click::rust::i16::wrapping_mul(a, b); }
fn i32::wrapping_add(a: i32, b: i32) -> i32 { ensures result == click::rust::i32::wrapping_add(a, b); }
fn i32::wrapping_sub(a: i32, b: i32) -> i32 { ensures result == click::rust::i32::wrapping_sub(a, b); }
fn i32::wrapping_mul(a: i32, b: i32) -> i32 { ensures result == click::rust::i32::wrapping_mul(a, b); }
fn i64::wrapping_add(a: i64, b: i64) -> i64 { ensures result == click::rust::i64::wrapping_add(a, b); }
fn i64::wrapping_sub(a: i64, b: i64) -> i64 { ensures result == click::rust::i64::wrapping_sub(a, b); }
fn i64::wrapping_mul(a: i64, b: i64) -> i64 { ensures result == click::rust::i64::wrapping_mul(a, b); }
fn isize::wrapping_add(a: isize, b: isize) -> isize { ensures result == click::rust::isize::wrapping_add(a, b); }
fn isize::wrapping_sub(a: isize, b: isize) -> isize { ensures result == click::rust::isize::wrapping_sub(a, b); }
fn isize::wrapping_mul(a: isize, b: isize) -> isize { ensures result == click::rust::isize::wrapping_mul(a, b); }
fn u8::wrapping_add(a: u8, b: u8) -> u8 { ensures result == click::rust::u8::wrapping_add(a, b); }
fn u8::wrapping_sub(a: u8, b: u8) -> u8 { ensures result == click::rust::u8::wrapping_sub(a, b); }
fn u8::wrapping_mul(a: u8, b: u8) -> u8 { ensures result == click::rust::u8::wrapping_mul(a, b); }
fn u16::wrapping_add(a: u16, b: u16) -> u16 { ensures result == click::rust::u16::wrapping_add(a, b); }
fn u16::wrapping_sub(a: u16, b: u16) -> u16 { ensures result == click::rust::u16::wrapping_sub(a, b); }
fn u16::wrapping_mul(a: u16, b: u16) -> u16 { ensures result == click::rust::u16::wrapping_mul(a, b); }
fn u32::wrapping_add(a: u32, b: u32) -> u32 { ensures result == click::rust::u32::wrapping_add(a, b); }
fn u32::wrapping_sub(a: u32, b: u32) -> u32 { ensures result == click::rust::u32::wrapping_sub(a, b); }
fn u32::wrapping_mul(a: u32, b: u32) -> u32 { ensures result == click::rust::u32::wrapping_mul(a, b); }
fn u64::wrapping_add(a: u64, b: u64) -> u64 { ensures result == click::rust::u64::wrapping_add(a, b); }
fn u64::wrapping_sub(a: u64, b: u64) -> u64 { ensures result == click::rust::u64::wrapping_sub(a, b); }
fn u64::wrapping_mul(a: u64, b: u64) -> u64 { ensures result == click::rust::u64::wrapping_mul(a, b); }
fn usize::wrapping_add(a: usize, b: usize) -> usize { ensures result == click::rust::usize::wrapping_add(a, b); }
fn usize::wrapping_sub(a: usize, b: usize) -> usize { ensures result == click::rust::usize::wrapping_sub(a, b); }
fn usize::wrapping_mul(a: usize, b: usize) -> usize { ensures result == click::rust::usize::wrapping_mul(a, b); }
```

**Meaning:** `wrapping_add`, `wrapping_sub` and `wrapping_mul` are the library's
modular sums, differences and products of each type.

**Kind:** Rust core model. Each declaration is an explicit verification assumption, reported as `Rust core`.

**Verified use:** [`tests/rust_import/core_methods.rs`](https://github.com/clicklang/click/blob/master/tests/rust_import/core_methods.rs) verifies `byte_ring` in [`design/charon-trial/core-methods/methods.rs`](https://github.com/clicklang/click/blob/master/design/charon-trial/core-methods/methods.rs); [`tests/examples.rs`](https://github.com/clicklang/click/blob/master/tests/examples.rs) verifies `wrapping_add_u32`, `wrapping_sub_u32` and `wrapping_mul_u32` in [`examples/integer-languages/rust/integers.rs`](https://github.com/clicklang/click/blob/master/examples/integer-languages/rust/integers.rs) in `example_projects`.

### Integer saturating arithmetic

```click
fn i8::saturating_add(a: i8, b: i8) -> i8 { ensures result == click::rust::i8::saturating_add(a, b); }
fn i8::saturating_sub(a: i8, b: i8) -> i8 { ensures result == click::rust::i8::saturating_sub(a, b); }
fn i16::saturating_add(a: i16, b: i16) -> i16 { ensures result == click::rust::i16::saturating_add(a, b); }
fn i16::saturating_sub(a: i16, b: i16) -> i16 { ensures result == click::rust::i16::saturating_sub(a, b); }
fn i32::saturating_add(a: i32, b: i32) -> i32 { ensures result == click::rust::i32::saturating_add(a, b); }
fn i32::saturating_sub(a: i32, b: i32) -> i32 { ensures result == click::rust::i32::saturating_sub(a, b); }
fn i64::saturating_add(a: i64, b: i64) -> i64 { ensures result == click::rust::i64::saturating_add(a, b); }
fn i64::saturating_sub(a: i64, b: i64) -> i64 { ensures result == click::rust::i64::saturating_sub(a, b); }
fn isize::saturating_add(a: isize, b: isize) -> isize { ensures result == click::rust::isize::saturating_add(a, b); }
fn isize::saturating_sub(a: isize, b: isize) -> isize { ensures result == click::rust::isize::saturating_sub(a, b); }
fn u8::saturating_add(a: u8, b: u8) -> u8 { ensures result == click::rust::u8::saturating_add(a, b); }
fn u8::saturating_sub(a: u8, b: u8) -> u8 { ensures result == click::rust::u8::saturating_sub(a, b); }
fn u16::saturating_add(a: u16, b: u16) -> u16 { ensures result == click::rust::u16::saturating_add(a, b); }
fn u16::saturating_sub(a: u16, b: u16) -> u16 { ensures result == click::rust::u16::saturating_sub(a, b); }
fn u32::saturating_add(a: u32, b: u32) -> u32 { ensures result == click::rust::u32::saturating_add(a, b); }
fn u32::saturating_sub(a: u32, b: u32) -> u32 { ensures result == click::rust::u32::saturating_sub(a, b); }
fn u64::saturating_add(a: u64, b: u64) -> u64 { ensures result == click::rust::u64::saturating_add(a, b); }
fn u64::saturating_sub(a: u64, b: u64) -> u64 { ensures result == click::rust::u64::saturating_sub(a, b); }
fn usize::saturating_add(a: usize, b: usize) -> usize { ensures result == click::rust::usize::saturating_add(a, b); }
fn usize::saturating_sub(a: usize, b: usize) -> usize { ensures result == click::rust::usize::saturating_sub(a, b); }
```

**Meaning:** `saturating_add` and `saturating_sub` are the library's sums and
differences clamped to the type's range.

**Kind:** Rust core model. Each declaration is an explicit verification assumption, reported as `Rust core`.

**Verified use:** [`tests/rust_import/core_methods.rs`](https://github.com/clicklang/click/blob/master/tests/rust_import/core_methods.rs) verifies `shortfall` and `sample_sum` in [`design/charon-trial/core-methods/methods.rs`](https://github.com/clicklang/click/blob/master/design/charon-trial/core-methods/methods.rs).

### Integer checked arithmetic

```click
fn i8::checked_add(a: i8, b: i8) -> Option<i8> { ensures result == click::rust::i8::checked_add(a, b); }
fn i8::checked_mul(a: i8, b: i8) -> Option<i8> { ensures result == click::rust::i8::checked_mul(a, b); }
fn i8::checked_sub(a: i8, b: i8) -> Option<i8> { ensures result == click::rust::i8::checked_sub(a, b); }
fn i16::checked_add(a: i16, b: i16) -> Option<i16> { ensures result == click::rust::i16::checked_add(a, b); }
fn i16::checked_mul(a: i16, b: i16) -> Option<i16> { ensures result == click::rust::i16::checked_mul(a, b); }
fn i16::checked_sub(a: i16, b: i16) -> Option<i16> { ensures result == click::rust::i16::checked_sub(a, b); }
fn i32::checked_add(a: i32, b: i32) -> Option<i32> { ensures result == click::rust::i32::checked_add(a, b); }
fn i32::checked_mul(a: i32, b: i32) -> Option<i32> { ensures result == click::rust::i32::checked_mul(a, b); }
fn i32::checked_sub(a: i32, b: i32) -> Option<i32> { ensures result == click::rust::i32::checked_sub(a, b); }
fn i64::checked_add(a: i64, b: i64) -> Option<i64> { ensures result == click::rust::i64::checked_add(a, b); }
fn i64::checked_mul(a: i64, b: i64) -> Option<i64> { ensures result == click::rust::i64::checked_mul(a, b); }
fn i64::checked_sub(a: i64, b: i64) -> Option<i64> { ensures result == click::rust::i64::checked_sub(a, b); }
fn isize::checked_add(a: isize, b: isize) -> Option<isize> { ensures result == click::rust::isize::checked_add(a, b); }
fn isize::checked_mul(a: isize, b: isize) -> Option<isize> { ensures result == click::rust::isize::checked_mul(a, b); }
fn isize::checked_sub(a: isize, b: isize) -> Option<isize> { ensures result == click::rust::isize::checked_sub(a, b); }
fn u8::checked_add(a: u8, b: u8) -> Option<u8> { ensures result == click::rust::u8::checked_add(a, b); }
fn u8::checked_mul(a: u8, b: u8) -> Option<u8> { ensures result == click::rust::u8::checked_mul(a, b); }
fn u8::checked_sub(a: u8, b: u8) -> Option<u8> { ensures result == click::rust::u8::checked_sub(a, b); }
fn u16::checked_add(a: u16, b: u16) -> Option<u16> { ensures result == click::rust::u16::checked_add(a, b); }
fn u16::checked_mul(a: u16, b: u16) -> Option<u16> { ensures result == click::rust::u16::checked_mul(a, b); }
fn u16::checked_sub(a: u16, b: u16) -> Option<u16> { ensures result == click::rust::u16::checked_sub(a, b); }
fn u32::checked_add(a: u32, b: u32) -> Option<u32> { ensures result == click::rust::u32::checked_add(a, b); }
fn u32::checked_mul(a: u32, b: u32) -> Option<u32> { ensures result == click::rust::u32::checked_mul(a, b); }
fn u32::checked_sub(a: u32, b: u32) -> Option<u32> { ensures result == click::rust::u32::checked_sub(a, b); }
fn u64::checked_add(a: u64, b: u64) -> Option<u64> { ensures result == click::rust::u64::checked_add(a, b); }
fn u64::checked_mul(a: u64, b: u64) -> Option<u64> { ensures result == click::rust::u64::checked_mul(a, b); }
fn u64::checked_sub(a: u64, b: u64) -> Option<u64> { ensures result == click::rust::u64::checked_sub(a, b); }
fn usize::checked_add(a: usize, b: usize) -> Option<usize> { ensures result == click::rust::usize::checked_add(a, b); }
fn usize::checked_mul(a: usize, b: usize) -> Option<usize> { ensures result == click::rust::usize::checked_mul(a, b); }
fn usize::checked_sub(a: usize, b: usize) -> Option<usize> { ensures result == click::rust::usize::checked_sub(a, b); }
```

**Meaning:** `checked_add`, `checked_mul` and `checked_sub` return the library's `Option` of the
type: `Some` of the sum, product or difference when it is in range, `None`
otherwise.

**Kind:** Rust core model. Each declaration is an explicit verification assumption, reported as `Rust core`.

**Verified use:** [`tests/rust_import/core_methods.rs`](https://github.com/clicklang/click/blob/master/tests/rust_import/core_methods.rs) verifies `clamp_add`, `product` and `spend` in [`design/charon-trial/core-methods/methods.rs`](https://github.com/clicklang/click/blob/master/design/charon-trial/core-methods/methods.rs), and refuses a fitting sum claimed `None`.

### Integer `abs_diff` and `unsigned_abs`

```click
fn i8::abs_diff(a: i8, b: i8) -> u8 { ensures result == click::rust::i8::abs_diff(a, b); }
fn i8::unsigned_abs(a: i8) -> u8 { ensures result == click::rust::i8::unsigned_abs(a); }
fn i16::abs_diff(a: i16, b: i16) -> u16 { ensures result == click::rust::i16::abs_diff(a, b); }
fn i16::unsigned_abs(a: i16) -> u16 { ensures result == click::rust::i16::unsigned_abs(a); }
fn i32::abs_diff(a: i32, b: i32) -> u32 { ensures result == click::rust::i32::abs_diff(a, b); }
fn i32::unsigned_abs(a: i32) -> u32 { ensures result == click::rust::i32::unsigned_abs(a); }
fn i64::abs_diff(a: i64, b: i64) -> u64 { ensures result == click::rust::i64::abs_diff(a, b); }
fn i64::unsigned_abs(a: i64) -> u64 { ensures result == click::rust::i64::unsigned_abs(a); }
fn isize::abs_diff(a: isize, b: isize) -> usize { ensures result == click::rust::isize::abs_diff(a, b); }
fn isize::unsigned_abs(a: isize) -> usize { ensures result == click::rust::isize::unsigned_abs(a); }
fn u8::abs_diff(a: u8, b: u8) -> u8 { ensures result == click::rust::u8::abs_diff(a, b); }
fn u16::abs_diff(a: u16, b: u16) -> u16 { ensures result == click::rust::u16::abs_diff(a, b); }
fn u32::abs_diff(a: u32, b: u32) -> u32 { ensures result == click::rust::u32::abs_diff(a, b); }
fn u64::abs_diff(a: u64, b: u64) -> u64 { ensures result == click::rust::u64::abs_diff(a, b); }
fn usize::abs_diff(a: usize, b: usize) -> usize { ensures result == click::rust::usize::abs_diff(a, b); }
```

**Meaning:** `abs_diff` is the distance between its operands and `unsigned_abs` the
magnitude of a signed value, each in the unsigned type of the operand's
width.

**Kind:** Rust core model. Each declaration is an explicit verification assumption, reported as `Rust core`.

**Verified use:** [`tests/rust_import/core_methods.rs`](https://github.com/clicklang/click/blob/master/tests/rust_import/core_methods.rs) verifies `distance` and `magnitude` in [`design/charon-trial/core-methods/methods.rs`](https://github.com/clicklang/click/blob/master/design/charon-trial/core-methods/methods.rs).

## Rust string slice methods

Source: `library/rust/str.interface.click`, one contract per Rust `str` core
method, each on one line. This file is not a module: the Rust importer
appends to a sidecar the line of each method an import calls, and only those.
A `&str` is a shared slice of the UTF-8 bytes it refers to
([string slices](../rust.md#string-slices)), so each contract states its
method over the slice's bytes. Each supported call supplies
[`utf8::valid`](#utf8valid) for its string inputs. `str::is_char_boundary`
returns true exactly at [code point boundaries](#utf8boundary), including
the byte length. Indices past the end return false. `str::is_ascii`
returns true exactly when every byte is below 128, including for an empty
string, as defined by [`utf8::ascii`](#utf8ascii). The result of
`str::trim_ascii` satisfies [`str::trimmed_ascii`](#strtrimmed_ascii)
and is valid UTF-8. The contract for `str::parse` covers only
[`s.parse::<u32>()`](../rust.md#string-slices). The error type in
`library/rust/num.interface.click` represents the five kinds of
`ParseIntError` in the supported Rust toolchain. The contract leaves the
kind unspecified. See `tests/rust_import.rs::charon_str_parse_u32`.

```click
fn str::len(s: &str) -> usize { ensures result == s.len(); ensures click::utf8::valid(s.as_ptr(), s.len()); }
fn str::starts_with(s: &str, pattern: &str) -> bool { ensures click::utf8::valid(s.as_ptr(), s.len()); ensures click::utf8::valid(pattern.as_ptr(), pattern.len()); ensures result implies click::rust::str::starts_with(s, pattern); ensures not result implies not click::rust::str::starts_with(s, pattern); }
fn str::ends_with(s: &str, pattern: &str) -> bool { ensures click::utf8::valid(s.as_ptr(), s.len()); ensures click::utf8::valid(pattern.as_ptr(), pattern.len()); ensures result implies click::rust::str::ends_with(s, pattern); ensures not result implies not click::rust::str::ends_with(s, pattern); }
fn str::strip_prefix(s: &str, pattern: &str) -> Option<&str> { ensures click::utf8::valid(s.as_ptr(), s.len()); ensures click::utf8::valid(pattern.as_ptr(), pattern.len()); ensures result == Option<&str>::None implies not click::rust::str::starts_with(s, pattern); ensures result != Option<&str>::None implies click::rust::str::starts_with(s, pattern); ensures result != Option<&str>::None implies pattern.len() <= s.len(); ensures result != Option<&str>::None implies (match result { Option::Some(rest) => click::rust::str::len(rest), Option::None => 0u64 }) + pattern.len() == s.len(); ensures pattern.len() <= s.len() and result != Option<&str>::None implies result == Option<&str>::Some(click::rust::str::from_utf8_unchecked(click::rust::slice::subslice(click::rust::str::as_bytes(s), pattern.len(), s.len()))); }
fn str::parse(s: &str) -> Result<u32, ParseIntError> { ensures click::utf8::valid(s.as_ptr(), s.len()); ensures click::rust::str::valid_u32(s) implies (match result { Result::Ok(n) => true, Result::Err(e) => false }); ensures click::rust::str::valid_u32(s) implies (match result { Result::Ok(n) => to_integer(n), Result::Err(e) => 0 }) == click::rust::str::u32_value(s); ensures not click::rust::str::valid_u32(s) implies (match result { Result::Ok(n) => false, Result::Err(e) => true }); }
fn str::trim_ascii(s: &str) -> &str { ensures click::utf8::valid(s.as_ptr(), s.len()); ensures click::utf8::valid(result.as_ptr(), result.len()); ensures result.len() <= s.len(); ensures click::rust::str::trimmed_ascii(s, result); }
fn str::is_ascii(s: &str) -> bool { ensures click::utf8::valid(s.as_ptr(), s.len()); ensures result implies click::utf8::ascii(s.as_ptr(), s.len()); ensures not result implies not click::utf8::ascii(s.as_ptr(), s.len()); }
fn str::is_empty(s: &str) -> bool { ensures result == (s.len() == 0u64); ensures click::utf8::valid(s.as_ptr(), s.len()); }
fn str::as_bytes(s: &str) -> &[u8] { ensures result == click::rust::str::as_bytes(s); ensures click::utf8::valid(s.as_ptr(), s.len()); }
fn str::eq(left: &str, right: &str) -> bool { ensures result implies click::rust::str::equal(left, right); ensures not result implies not click::rust::str::equal(left, right); ensures click::utf8::valid(left.as_ptr(), left.len()); ensures click::utf8::valid(right.as_ptr(), right.len()); }
fn str::ne(left: &str, right: &str) -> bool { ensures result implies not click::rust::str::equal(left, right); ensures not result implies click::rust::str::equal(left, right); ensures click::utf8::valid(left.as_ptr(), left.len()); ensures click::utf8::valid(right.as_ptr(), right.len()); }
fn str::is_char_boundary(s: &str, index: usize) -> bool { ensures click::utf8::valid(s.as_ptr(), s.len()); ensures result implies click::utf8::boundary(s.as_ptr(), s.len(), index); ensures not result implies not click::utf8::boundary(s.as_ptr(), s.len(), index); }
fn str::split_at(s: &str, mid: usize) -> (&str, &str) { requires click::utf8::boundary(s.as_ptr(), s.len(), mid); ensures click::utf8::valid(s.as_ptr(), s.len()); ensures result == (click::rust::str::from_utf8_unchecked(click::rust::slice::subslice(click::rust::str::as_bytes(s), 0u64, mid)), click::rust::str::from_utf8_unchecked(click::rust::slice::subslice(click::rust::str::as_bytes(s), mid, s.len()))); }
fn str::index(s: &str, start: usize, end: usize) -> &str { requires start <= end; requires click::utf8::boundary(s.as_ptr(), s.len(), start); requires click::utf8::boundary(s.as_ptr(), s.len(), end); ensures click::utf8::valid(s.as_ptr(), s.len()); ensures result == click::rust::str::from_utf8_unchecked(click::rust::slice::subslice(click::rust::str::as_bytes(s), start, end)); }
fn str::index_from(s: &str, start: usize) -> &str { requires click::utf8::boundary(s.as_ptr(), s.len(), start); ensures click::utf8::valid(s.as_ptr(), s.len()); ensures result == click::rust::str::from_utf8_unchecked(click::rust::slice::subslice(click::rust::str::as_bytes(s), start, s.len())); }
fn str::index_to(s: &str, end: usize) -> &str { requires click::utf8::boundary(s.as_ptr(), s.len(), end); ensures click::utf8::valid(s.as_ptr(), s.len()); ensures result == click::rust::str::from_utf8_unchecked(click::rust::slice::subslice(click::rust::str::as_bytes(s), 0u64, end)); }
fn str::index_full(s: &str) -> &str { ensures click::utf8::valid(s.as_ptr(), s.len()); ensures result == s; }
fn str::index_inclusive(s: &str, start: usize, end: usize) -> &str { requires end < s.len(); requires start <= end + 1u64; requires click::utf8::boundary(s.as_ptr(), s.len(), start); requires click::utf8::boundary(s.as_ptr(), s.len(), end + 1u64); ensures click::utf8::valid(s.as_ptr(), s.len()); ensures result == click::rust::str::from_utf8_unchecked(click::rust::slice::subslice(click::rust::str::as_bytes(s), start, end + 1u64)); }
fn str::index_to_inclusive(s: &str, end: usize) -> &str { requires end < s.len(); requires click::utf8::boundary(s.as_ptr(), s.len(), end + 1u64); ensures click::utf8::valid(s.as_ptr(), s.len()); ensures result == click::rust::str::from_utf8_unchecked(click::rust::slice::subslice(click::rust::str::as_bytes(s), 0u64, end + 1u64)); }
```

`str::as_bytes` gives the string slice's bytes as a byte slice, the
[`str::as_bytes`](#stras_bytes) retyping of the same data pointer and length,
so a caller reads the result with the byte slice's own methods.

`split_at` uses the same boundary predicate and returns two borrowed
string slices. The `index` contracts correspond to Rust's standard
`Index` implementations for half-open, one-sided, full and inclusive
ranges. The importer passes the supplied endpoints as `usize` arguments. Each
contract reads only the endpoints present in its range form.
Inclusive ranges require the last included byte to be in bounds before
advancing to the exclusive end. The returned string reuses the selected
bytes. No call transfers ownership.

The standard `PartialEq` calls compare content through [`str::equal`](#strequal).
The caller can use the result without assuming pointer identity.

**Verified use:** [`tests/rust_import.rs`](https://github.com/clicklang/click/blob/master/tests/rust_import.rs) checks `s.starts_with(pattern)` in `charon_str_starts_with`, checks `s.ends_with(pattern)` in `charon_str_ends_with`, checks `s.strip_prefix(pattern)` in `charon_str_strip_prefix`, checks `s.trim_ascii()` in `charon_str_trim_ascii` and verifies both outcomes of `s.is_ascii()` in `charon_str_ascii_uses_declared_interface`. It verifies `byte_len`, `blank`, `longer` and `width` in [`tests/fixtures/rust-verification/str-views/strs.rs`](https://github.com/clicklang/click/blob/master/tests/fixtures/rust-verification/str-views/strs.rs) in `charon_str_views_read_as_byte_slices`, and refuses claims about a length the calls do not give. It verifies `byte_count` and `first_byte` in [`tests/fixtures/rust-verification/str-bytes/bytes.rs`](https://github.com/clicklang/click/blob/master/tests/fixtures/rust-verification/str-bytes/bytes.rs), which read a string's length and index its first byte through `s.as_bytes()`, in `charon_str_as_bytes_reads_the_same_bytes`, and refuses a claim about a length the view does not have and an index into a string that may be empty. The test `charon_str_comparisons_use_contents_without_implying_identity` verifies [string comparisons](https://github.com/clicklang/click/blob/master/tests/fixtures/rust-verification/str-equality/eq.rs). The [boundary fixture](https://github.com/clicklang/click/blob/master/tests/fixtures/rust-verification/str-boundary/checks.rs) checks validity and byte offsets inside, at the end of and past a two-byte character. The [range fixture](https://github.com/clicklang/click/blob/master/tests/fixtures/rust-verification/str-ranges/ranges.rs) exercises `split_at` and all six forms of range indexing.

## `click::separation`

Source: `library/separation.click`, `import click::separation;`.

Law names identify their conclusion: `separate_*` establishes resource separation,
`contains_*` establishes containment, and `viewable_*` establishes viewability.
`distinct_elements` establishes element-address inequality.

### `separation::separate_restrict`

```click
theorem separate_restrict(A: Resource, B: Resource, a: Resource, b: Resource) {
    requires separate(A, B);
    requires contains(A, a);
    requires contains(B, b);
    ensures separate(a, b);
}
```

**Meaning:** Contained parts of separate parents are separate. Import
`click::separation` and apply the theorem with the three explicit premises.
`Resource` arguments are descriptors and grant no ownership. This named axiom
is backed by a trusted kernel constructor; application does not search memory
history or discover containment facts.

**Verified use:** [`mdtests/resource_theorem_parameters.md`](https://github.com/clicklang/click/blob/master/mdtests/resource_theorem_parameters.md).

### `separation::viewable_restrict`

```click
theorem viewable_restrict(A: Resource, B: Resource) {
    requires viewable(A);
    requires contains(A, B);
    ensures viewable(B);
}
```

**Meaning:** A contained part of a viewable resource is viewable at the same
point. This applies to arbitrary resource descriptors, including named
resources and separating conjunctions. For memory,
`viewable(memory(p[a..b]))` is the same fact as `viewable(p[a..b])`.
The axiom grants no ownership and discovers neither containment nor history
paths; both premises are explicit.

**Verified use:** `mdtests/viewable_restrict_memory.md` and
`mdtests/viewable_restrict_resources.md`.

### `separation::viewable_star`

```click
theorem viewable_star(A: Resource, B: Resource) {
    requires viewable(A);
    requires viewable(B);
    ensures viewable(A * B);
}
```

**Meaning:** Two viewable resources at one point give a viewable separating
conjunction. The conjunction only names both regions; the axiom asserts no
disjointness and grants no ownership. With
`separation::contains_joined_ranges` and `separation::viewable_restrict` it
joins adjacent ranges, and `close()` writes that route for two selected
adjacent views.

**Verified use:** `mdtests/viewable_star_joins_adjacent_ranges.md` and
`mdtests/close_joins_adjacent_viewable_ranges.md`.

### `separation::viewable_offset_nonnull`

```click
axiom viewable_offset_nonnull<T>(p: T*, lo: uint64, hi: uint64, k: uint64) {
    requires viewable(memory(p[lo..hi]));
    requires lo < hi;
    requires lo <= k;
    requires k <= hi;
    ensures &p[k] != 0;
}
```

**Axiom:** trusted, not proved. C11 6.3.2.3p3 makes a null pointer unequal to
every pointer to an object. A nonempty viewable range `p[lo..hi]` lies in a
live object, and every element address `&p[k]` from `&p[lo]` through
`&p[hi]`, one past the range's end, points into or just past that object
(C11 6.5.6p8, 6.5.9p6), so none is null. An empty range states nothing:
`lo < hi` is required, as C allows a null pointer with a zero length. With
`k` equal to `0`, `&p[0]` is `p` itself, so a view of `p[0..n]` with `0 < n`
gives `p != 0`. The premises are explicit; the axiom grants no access and
searches for no range.

**Verified use:** `mdtests/a_pointer_inside_a_viewed_range_is_not_null.md`.

### `separation::contains_joined_ranges`

Two ordered adjacent ranges on the same pointer cover their combined interval.
This theorem describes the ranges and grants no memory permission.

```click
theorem contains_joined_ranges<T, I>(p: T*, lo: I, mid: I, hi: I) {
    requires lo <= mid;
    requires mid <= hi;
    ensures contains(memory(p[lo..mid]) * memory(p[mid..hi]), memory(p[lo..hi]));
}
```

### Separating conjunction laws

`A * B` is a resource descriptor for separating conjunction; `separation::emp`
is the empty descriptor. Neither grants ownership. The following named axioms
construct their conclusions from exactly the written premises, without opening
resource definitions or discovering containment paths.

| Theorem | Required premises | Conclusion |
| --- | --- | --- |
| `contains_refl(A)` | none | `contains(A, A)` |
| `contains_trans(A, B, C)` | `contains(A, B)`; `contains(B, C)` | `contains(A, C)` |
| `contains_left(A, B)` | none | `contains(A * B, A)` |
| `contains_right(A, B)` | none | `contains(A * B, B)` |
| `separate_symm(A, B)` | `separate(A, B)` | `separate(B, A)` |
| `separate_star(A, B, C)` | `separate(A, C)`; `separate(B, C)` | `separate(A * B, C)` |
| `separate_emp(A)` | none | `separate(separation::emp, A)` |

Import `click::separation`; each theorem above is in the `separation::`
namespace. All parameters have type `Resource`. There is no rule deriving
separation between the two operands merely from writing their conjunction.
For example, `A * A` retains two occurrences and is not identified with `A`.
Use `separate_restrict` to pass separation from a containing resource to a selected part.

**Checked examples:** `mdtests/separation_conjunction.md` and
`mdtests/separation_conjunction_missing_premise.md`.

### `separation::contains_refl`

```click
theorem contains_refl(A: Resource) { ensures contains(A, A); }
```

### `separation::contains_trans`

```click
theorem contains_trans(A: Resource, B: Resource, C: Resource) {
    requires contains(A, B);
    requires contains(B, C);
    ensures contains(A, C);
}
```

### `separation::contains_left`

```click
theorem contains_left(A: Resource, B: Resource) { ensures contains(A * B, A); }
```

### `separation::contains_right`

```click
theorem contains_right(A: Resource, B: Resource) { ensures contains(A * B, B); }
```

### `separation::separate_symm`

```click
theorem separate_symm(A: Resource, B: Resource) {
    requires separate(A, B);
    ensures separate(B, A);
}
```

### `separation::separate_star`

```click
theorem separate_star(A: Resource, B: Resource, C: Resource) {
    requires separate(A, C);
    requires separate(B, C);
    ensures separate(A * B, C);
}
```

### `separation::separate_emp`

```click
theorem separate_emp(A: Resource) { ensures separate(separation::emp, A); }
```

### `separation::separate_elements`

```click
theorem separate_elements<T, I>(p: T*, i: I, j: I) {
    requires i != j;
    requires (to_integer(i) - to_integer(j) + 1) * to_integer(sizeof(T)) <= 18446744073709551616;
    requires (to_integer(j) - to_integer(i) + 1) * to_integer(sizeof(T)) <= 18446744073709551616;
    ensures separate(memory(p[i]), memory(p[j]));
}
```

**Meaning:** Unequal indices of one typed array describe separate complete
elements. Both indices have the same inferred type `I`: `int32`, `int64`, or
`uint64`. Signed indices retain signed offsets, including negative offsets;
no unsigned conversion is inserted. The inferred `T` supplies the physical
storage width, including struct padding. Apply with the explicit disequality
premise. The law constructs two element descriptors directly, without enumerating
an interval or inspecting memory history. These are logical resource descriptors;
the law grants no ownership or permission to read or write either element.
Executable pointer arithmetic and accesses retain their normal definedness checks.

Addresses repeat after 2^64 bytes: for a `uint64*` `p`, `p + 2305843009213693952u64`
is `p` again. The last two premises say that both elements lie within one such
span, whichever comes first. `sizeof(T)` is the element's size at each use. The
index types alone prove them for every `int32` index and for one-byte elements,
and there `apply` asks for nothing. For other 64-bit indices, `apply` proves them
from bounds on the indices: a constant one, or `i < n` and `j < n` where
`p[0..n]` is owned or viewed
([`element_addresses_repeat_after_the_address_space.md`](https://github.com/clicklang/click/blob/master/mdtests/element_addresses_repeat_after_the_address_space.md),
[`owned_elements_at_64_bit_indices_are_separate.md`](https://github.com/clicklang/click/blob/master/mdtests/owned_elements_at_64_bit_indices_are_separate.md)).

The first premise is the disequality of the index values at type `I`. For an
`int32` index `m - 1` that is `((m - 1) as int32) != 0`, not the
mathematical Integer fact `m - 1 != 0`, which is a
different proposition. State the word fact with `have ((m - 1) as int32) != 0 by
close();`, which `close()` proves from the Integer fact where the facts keep
`m - 1` in range, and cite `defined(m - 1)` for the argument expression
([`separation_elements_index_word_from_an_integer_fact.md`](https://github.com/clicklang/click/blob/master/mdtests/separation_elements_index_word_from_an_integer_fact.md)).

**Verified use:** [`mdtests/separation_elements.md`](https://github.com/clicklang/click/blob/master/mdtests/separation_elements.md) and [`mdtests/separation_elements_types.md`](https://github.com/clicklang/click/blob/master/mdtests/separation_elements_types.md). Signed indices and preservation are checked by [`mdtests/separation_elements_signed.md`](https://github.com/clicklang/click/blob/master/mdtests/separation_elements_signed.md) and [`mdtests/separation_elements_signed_store.md`](https://github.com/clicklang/click/blob/master/mdtests/separation_elements_signed_store.md).


### `separation::distinct_elements`

```click
theorem distinct_elements<T, I>(p: T*, i: I, j: I) {
    requires i != j;
    requires (to_integer(i) - to_integer(j) + 1) * to_integer(sizeof(T)) <= 18446744073709551616;
    requires (to_integer(j) - to_integer(i) + 1) * to_integer(sizeof(T)) <= 18446744073709551616;
    ensures &p[i] != &p[j];
}
```

**Meaning:** Unequal indices of one typed array give unequal element
addresses. Like `separation::separate_elements`, both indices have the same inferred
type `I` (`int32`, `int64`, or `uint64`), the addresses are the exact scaled
offsets `p + i * sizeof(T)` and `p + j * sizeof(T)`, and the first premise is the
disequality of the index values at type `I`, such as
`((m - 1) as int32) != 0` or `j != 0u64`. The other two are the span premises of
`separation::separate_elements`. The law states only the address
disequality; it grants no ownership and checks no pointer arithmetic.
`close()` applies it to a goal `&q[j] != &q[0]` after proving the index
disequality. Expansion states the premise with `have` before `apply`
([tactics](../tactics/index.md#arithmetic-with-selected-premises)).

**Verified use:** [`mdtests/solve_proves_element_addresses_distinct_from_their_indices.md`](https://github.com/clicklang/click/blob/master/mdtests/solve_proves_element_addresses_distinct_from_their_indices.md) applies it explicitly and through `close()`, and [`mdtests/solve_proves_element_addresses_distinct_at_each_index_type.md`](https://github.com/clicklang/click/blob/master/mdtests/solve_proves_element_addresses_distinct_at_each_index_type.md) at `uint64` and `int64` indices; [`mdtests/solve_does_not_prove_element_addresses_distinct_when_the_indices_may_be_equal.md`](https://github.com/clicklang/click/blob/master/mdtests/solve_does_not_prove_element_addresses_distinct_when_the_indices_may_be_equal.md) refuses equal-possible indices.
### `separation::contains_subrange`

```click
theorem contains_subrange<T, I>(p: T*, lo: I, hi: I, inner_lo: I, inner_hi: I) {
    requires lo <= inner_lo;
    requires inner_lo <= inner_hi;
    requires inner_hi <= hi;
    ensures contains(memory(p[lo..hi]), memory(p[inner_lo..inner_hi]));
}
```

**Meaning:** Nested element intervals describe contained resources. Index type
`I` is `int32` or `uint64`; all four bounds have that same type. Bounds are in
elements of the inferred type `T`, not bytes. Both descriptors retain the
same pointer origin and element width. The law grants no ownership or read
permission. It constructs the containment implication directly, without
searching facts, enumerating elements, or traversing memory history.
Applications supply all three bound premises explicitly. Empty inner intervals
are permitted. Memory access still requires its usual validity conditions. Separation
alone grants no physical-access validity.

**Verified use:** [`mdtests/generic_pointer_theorem_parameters.md`](https://github.com/clicklang/click/blob/master/mdtests/generic_pointer_theorem_parameters.md) and [`mdtests/generic_pointer_struct_parameters.md`](https://github.com/clicklang/click/blob/master/mdtests/generic_pointer_struct_parameters.md), including padded structs and struct-pointer elements. [`mdtests/separation_subrange_supports_wide_bounds.md`](https://github.com/clicklang/click/blob/master/mdtests/separation_subrange_supports_wide_bounds.md) covers unsigned 64-bit bounds.

### `separation::contains_element`

```click
theorem contains_element<T, I>(p: T*, lo: I, hi: I, i: I) {
    requires lo <= i;
    requires i < hi;
    ensures contains(memory(p[lo..hi]), memory(p[i]));
}
```

**Meaning:** An explicitly bounded index denotes a complete element inside its
interval. `I` is `int32` or `uint64`. The upper endpoint is exclusive. The rule
constructs the selected element address directly, preserving the pointer's
carrier and the inferred element width; it does not form a wrapping `i + 1`
endpoint, inspect memory, or search facts. It grants no ownership.

**Verified use:** [`mdtests/separation_element_contains_the_selected_cell.md`](https://github.com/clicklang/click/blob/master/mdtests/separation_element_contains_the_selected_cell.md).

### `separation::contains_rebase`

```click
theorem contains_rebase<T, I>(p: T*, lo: I, hi: I) {
    requires 0 <= to_integer(lo);
    requires lo <= hi;
    ensures contains(memory(p[lo..hi]), memory((p + lo)[0..hi-lo]));
}
```

**Meaning:** The selected interval contains the same interval expressed relative
to its first element. `I` is `int32` or `uint64`; the nonnegative ordered bounds
make `hi-lo` exact. Both descriptors retain the pointer's provenance and the
width of `T`. The rule grants no ownership or read permission and searches no
facts or memory history. Pointer arithmetic and resource expressions retain
their usual evaluation obligations.

**Verified use:** [`mdtests/separation_rebase.md`](https://github.com/clicklang/click/blob/master/mdtests/separation_rebase.md).

### `separation::separate_adjacent_ranges`

```click
theorem separate_adjacent_ranges<T, I>(p: T*, lo: I, mid: I, hi: I) {
    requires lo <= mid;
    requires mid <= hi;
    requires (to_integer(hi) - to_integer(lo)) * to_integer(sizeof(T)) <= 18446744073709551616;
    ensures separate(memory(p[lo..mid]), memory(p[mid..hi]));
}
```

**Meaning:** Ordered adjacent half-open intervals of one typed array are separate.
Either interval may be empty. The bounds share one index type (`int32` or
`uint64`); descriptors use exact element coordinates, without endpoint
subtraction or modular byte arithmetic. The law grants no ownership or access
permission. Application requires both explicit ordering premises, and that the
two intervals together span at most the 2^64 bytes after which addresses repeat;
as in `separation::separate_elements`, `int32` bounds and one-byte elements prove
that themselves. It does not inspect memory history or search for ranges.

**Verified use:** [`mdtests/separation_adjacent_ranges.md`](https://github.com/clicklang/click/blob/master/mdtests/separation_adjacent_ranges.md).

## Additional integer laws

These declarations belong to [`click::integer`](#clickinteger).

### `integer::le_of_lt`

```click
theorem le_of_lt(a: Integer, b: Integer) {
    requires a < b;
    ensures a <= b by {
        have a + 1 <= b by {
            apply(integer::add_one_le_of_lt(a, b));
            close();
        }
        have a <= a + 1 by { close(); }
        apply(integer::le_trans(a, a + 1, b));
        close();
    }
}
```

### `integer::multiply_associative`

```click
axiom multiply_associative(a: Integer, b: Integer, c: Integer) {
    ensures (a * b) * c == a * (b * c);
}
```

### `integer::multiply_add_left`

```click
theorem multiply_add_left(a: Integer, b: Integer, c: Integer) {
    ensures a * (b + c) == a * b + a * c by {
        apply(integer::multiply_commutative(a, b + c));
        apply(integer::multiply_add(b, c, a));
        apply(integer::multiply_commutative(b, a));
        apply(integer::multiply_commutative(c, a));
        close();
    }
}
```

### `integer::negate_as_product`

```click
theorem negate_as_product(a: Integer) {
    ensures -a == -1 * a by {
        apply(integer::multiply_negate(a, 1));
        apply(integer::multiply_commutative(-1, a));
        have a * 1 == a by close();
        close();
    }
}
```

### `integer::multiply_swap_front`

```click
theorem multiply_swap_front(a: Integer, b: Integer, c: Integer) {
    ensures a * (b * c) == b * (a * c) by {
        apply(integer::multiply_associative(a, b, c));
        apply(integer::multiply_commutative(a, b));
        apply(integer::multiply_associative(b, a, c));
        close();
    }
}
```

### `integer::nonnegative_quotient_from_remainder`

```click
theorem nonnegative_quotient_from_remainder(n: Integer, d: Integer, q: Integer, r: Integer) {
    requires d != 0;
    requires 1 <= d;
    requires 0 <= n;
    requires 0 <= r;
    requires r <= d - 1;
    requires n == q * d + r;
    ensures truncating_quotient(n, d) == q by {
        have q * d + 0 <= q * d + r by {
            apply(integer::add_le(q * d, q * d, 0, r));
            close();
        }
        have q * d == q * d + 0 by close();
        have q * d <= n by {
            apply(integer::le_substitute(q * d + 0, q * d + r, q * d, n));
            close();
        }
        have q <= truncating_quotient(n, d) by {
            apply(integer::positive_divisor_quotient_lower(n, d, q));
            close();
        }
        have q * d + r <= q * d + (d - 1) by {
            apply(integer::add_le(q * d, q * d, r, d - 1));
            close();
        }
        have n <= q * d + (d - 1) by {
            apply(integer::le_substitute(q * d + r, q * d + (d - 1), n, q * d + (d - 1)));
            close();
        }
        have truncating_quotient(n, d) <= q by {
            apply(integer::positive_divisor_quotient_upper_rounded(n, d, q));
            close();
        }
        apply(integer::le_antisymmetric(truncating_quotient(n, d), q));
        close();
    }
}
```

### `integer::uint32_rem_eq_self_of_lt`

```click
theorem uint32_rem_eq_self_of_lt(value: uint32, divisor: uint32) {
    requires value < divisor;
    ensures value % divisor == value by {
        if divisor != 0u32 {
            have 0 <= to_integer(value) by close();
            have to_integer(value) + 1 <= to_integer(divisor) by {
                apply(integer::add_one_le_of_lt(to_integer(value), to_integer(divisor)));
            }
            have 0 + 1 <= to_integer(divisor) by {
                have 0 + 1 <= to_integer(value) + 1 by {
                    apply(integer::add_right_order(0, to_integer(value), 1));
                }
                apply(integer::le_trans(0 + 1, to_integer(value) + 1, to_integer(divisor)));
            }
            have 1 <= to_integer(divisor) by close();
            have 0 < to_integer(divisor) by {
                apply(integer::lt_of_add_one_le(0, to_integer(divisor)));
            }
            have to_integer(divisor) != 0 by close();
            have to_integer(value) <= to_integer(divisor) - 1 by {
                apply(integer::le_sub_one_of_lt(to_integer(value), to_integer(divisor)));
            }
            have to_integer(value) == 0 * to_integer(divisor) + to_integer(value) by close();
            apply(integer::nonnegative_quotient_from_remainder(to_integer(value), to_integer(divisor), 0, to_integer(value)));
            apply(integer::truncation_identity(to_integer(value), to_integer(divisor)));
            apply(integer::uint32_remainder_to_integer(value, divisor));
            have to_integer(value) == truncating_remainder(to_integer(value), to_integer(divisor)) by {
                have truncating_remainder(to_integer(value), to_integer(divisor)) == 0 * to_integer(divisor) + truncating_remainder(to_integer(value), to_integer(divisor)) by close();
                rewrite(truncating_remainder(to_integer(value), to_integer(divisor)), 0 * to_integer(divisor) + truncating_remainder(to_integer(value), to_integer(divisor)));
                rewrite(0, truncating_quotient(to_integer(value), to_integer(divisor)));
                close();
            }
            have to_integer(value % divisor) == to_integer(value) by {
                rewrite(to_integer(value % divisor), truncating_remainder(to_integer(value), to_integer(divisor)));
                close();
            }
            close();
        } else {
            have divisor == 0u32 by close();
            have to_integer(divisor) == 0 by close();
            have to_integer(value) < 0 by {
                rewrite(0, to_integer(divisor));
                close();
            }
            have 0 <= to_integer(value) by close();
            close();
        }
    }
}
```

A dividend below its unsigned divisor is unchanged by reduction. The strict
unsigned premise excludes a zero divisor; a nonzero divisor or a non-strict
bound alone is insufficient. Values above the signed sign bit retain their
unsigned meaning.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md).

### `integer::nonnegative_quotient_shift`

```click
theorem nonnegative_quotient_shift(x: Integer, d: Integer, k: Integer) {
    requires d != 0;
    requires 1 <= d;
    requires 0 <= x;
    requires 0 <= k;
    ensures truncating_quotient(x + d * k, d) == truncating_quotient(x, d) + k by {
        have 0 <= d by { apply(integer::le_trans(0, 1, d)); close(); }
        have 0 * d <= k * d by {
            apply(integer::multiply_order_nonnegative(0, k, d));
            close();
        }
        have 0 * d == 0 by close();
        have d * k == k * d by { apply(integer::multiply_commutative(d, k)); close(); }
        have 0 <= d * k by {
            apply(integer::le_substitute(0 * d, k * d, 0, d * k));
            close();
        }
        have 0 + 0 <= x + d * k by {
            apply(integer::add_le(0, x, 0, d * k));
            close();
        }
        have 0 + 0 == 0 by close();
        have 0 <= x + d * k by close();
        have x == truncating_quotient(x, d) * d + truncating_remainder(x, d) by {
            apply(integer::truncation_identity(x, d));
            close();
        }
        have 0 <= truncating_remainder(x, d) by {
            apply(integer::nonnegative_dividend_remainder(x, d));
            close();
        }
        have 0 < d by { apply(integer::lt_of_add_one_le(0, d)); close(); }
        have truncating_remainder(x, d) <= d - 1 by {
            apply(integer::positive_divisor_remainder_upper(x, d));
            close();
        }
        have x + d * k == (truncating_quotient(x, d) * d + truncating_remainder(x, d)) + d * k by {
            apply(integer::equal_add(x, truncating_quotient(x, d) * d + truncating_remainder(x, d), d * k, d * k));
            close();
        }
        have (truncating_quotient(x, d) + k) * d == truncating_quotient(x, d) * d + k * d by {
            apply(integer::multiply_add(truncating_quotient(x, d), k, d));
            close();
        }
        have (truncating_quotient(x, d) * d + truncating_remainder(x, d)) + d * k == (truncating_quotient(x, d) + k) * d + truncating_remainder(x, d) by {
            rewrite((truncating_quotient(x, d) + k) * d, truncating_quotient(x, d) * d + k * d);
            rewrite(d * k, k * d);
            close();
        }
        have x + d * k == (truncating_quotient(x, d) + k) * d + truncating_remainder(x, d) by close();
        apply(integer::nonnegative_quotient_from_remainder(x + d * k, d, truncating_quotient(x, d) + k, truncating_remainder(x, d)));
        close();
    }
}
```

### Aligned address word laws

These unsigned equations use explicit `uint64` casts for wrapping arithmetic.
Alignment weakening and masked tags use proved helpers; the elementary word
and scalar-pointer offset laws are trusted axioms. Pointer offsets retain their
element width and either an `int32` or `int64` index.

### `integer::add_sub_cancel`

```click
theorem add_sub_cancel<T: uintn>(x: T, y: T) {
    ensures (x + y - y : T) == x;
    ensures (x + y - x : T) == y;
}
```

Either addend can be recovered by subtracting the other from the wrapping sum. No range premise is needed.

[uintn_library.md](https://github.com/clicklang/click/blob/master/mdtests/uintn_library.md) checks this theorem.

### `integer::add_distinct`

```click
theorem add_distinct<T: uintn>(base: T, a: T, b: T) {
    requires a != b;
    ensures (base + a : T) != (base + b : T) by {
        deduce(a != b);
    }
}
```

Adding the same word to distinct inputs preserves their inequality even if one sum wraps.

[uintn_library.md](https://github.com/clicklang/click/blob/master/mdtests/uintn_library.md) checks this theorem.

### `integer::increment_gt`

```click
theorem increment_gt<T: uintn>(x: T) {
    requires to_integer(x) < integer::max<T>();
    ensures (x + 1 : T) > x by {
        deduce(to_integer(x) < integer::max<T>());
    }
}
```

A word smaller than the maximum increases when incremented in its format.

[uintn_library.md](https://github.com/clicklang/click/blob/master/mdtests/uintn_library.md) checks this theorem.

### `integer::add_to_integer`

```click
theorem add_to_integer<T: uintn>(x: T, y: T) {
    requires to_integer(x) + to_integer(y) < integer::modulus<T>();
    ensures to_integer((x + y : T)) == to_integer(x) + to_integer(y) by {
        deduce(to_integer(x) + to_integer(y) < integer::modulus<T>());
    }
    ensures x <= (x + y : T) by {
        deduce(to_integer(x) + to_integer(y) < integer::modulus<T>());
    }
}
```

A sum strictly below the modulus has its exact observation and is at least its left addend.

[uintn_library.md](https://github.com/clicklang/click/blob/master/mdtests/uintn_library.md) checks this theorem.

### `integer::add_with_carry`

```click
theorem add_with_carry<T: uintn>(x: T, y: T) {
    requires integer::modulus<T>() <= to_integer(x) + to_integer(y);
    ensures to_integer((x + y : T)) == to_integer(x) + to_integer(y) - integer::modulus<T>() by {
        deduce(integer::modulus<T>() <= to_integer(x) + to_integer(y));
    }
    ensures (x + y : T) < x by {
        deduce(integer::modulus<T>() <= to_integer(x) + to_integer(y));
    }
}
```

A sum at least as large as the modulus loses one modulus and is less than its left addend.

[uintn_library.md](https://github.com/clicklang/click/blob/master/mdtests/uintn_library.md) checks this theorem.

### `integer::carry_of_add_lt`

```click
theorem carry_of_add_lt<T: uintn>(x: T, y: T) {
    requires (x + y : T) < x;
    ensures integer::modulus<T>() <= to_integer(x) + to_integer(y) by {
        deduce((x + y : T) < x);
    }
}
```

A wrapping sum below its left addend implies a carry.

[uintn_library.md](https://github.com/clicklang/click/blob/master/mdtests/uintn_library.md) checks this theorem.

### `integer::subtract_to_integer`

```click
theorem subtract_to_integer<T: uintn>(x: T, y: T) {
    requires y <= x;
    ensures to_integer((x - y : T)) == to_integer(x) - to_integer(y) by {
        deduce(y <= x);
    }
}
```

Subtracting a smaller or equal word gives the exact mathematical difference.

[uintn_library.md](https://github.com/clicklang/click/blob/master/mdtests/uintn_library.md) checks this theorem.

### `integer::subtract_with_borrow`

```click
theorem subtract_with_borrow<T: uintn>(x: T, y: T) {
    requires x < y;
    ensures to_integer((x - y : T)) == to_integer(x) - to_integer(y) + integer::modulus<T>() by {
        deduce(x < y);
    }
    ensures (x - y : T) > x by {
        deduce(x < y);
    }
}
```

Subtracting a larger word adds the modulus to the mathematical difference. The result exceeds the minuend.

[uintn_library.md](https://github.com/clicklang/click/blob/master/mdtests/uintn_library.md) checks this theorem.

### `integer::multiply_to_integer`

```click
theorem multiply_to_integer<T: uintn>(x: T, y: T) {
    requires to_integer(x) * to_integer(y) < integer::modulus<T>();
    ensures to_integer((x * y : T)) == to_integer(x) * to_integer(y) by {
        deduce(to_integer(x) * to_integer(y) < integer::modulus<T>());
    }
}
```

A product below the modulus has its exact mathematical value.

[uintn_library.md](https://github.com/clicklang/click/blob/master/mdtests/uintn_library.md) checks this theorem.

### `integer::difference_decreases_after_increment`

```click
theorem difference_decreases_after_increment<T: uintn>(value: T, bound: T) {
    requires value < bound;
    let distance: T = bound - value;
    ensures to_integer(((0 - value) + (bound - 1) : T)) < to_integer(((0 - value) + bound : T)) by {
        have distance >= 1 by {
            deduce(value < bound);
        }
        have ((0 - value) + (bound - 1) : T) == (distance - 1 : T) by close();
        have ((0 - value) + bound : T) == distance by close();
        rewrite(((0 - value) + (bound - 1) : T), (distance - 1 : T));
        rewrite(((0 - value) + bound : T), distance);
        deduce(distance >= 1);
    }
}
```

If `value < bound`, incrementing `value` decreases the remaining distance. The proof first shows that the distance is positive, then rewrites each wrapping sum in terms of it.

[uintn_library.md](https://github.com/clicklang/click/blob/master/mdtests/uintn_library.md) checks this theorem.

### `integer::and_commute`

```click
theorem and_commute<T: uintn>(a: T, b: T) {
    ensures (a & b : T) == (b & a : T);
}
```

Interchanging the operands of bitwise AND preserves the word.

[uintn_word_laws.md](https://github.com/clicklang/click/blob/master/mdtests/uintn_word_laws.md) checks this theorem.

### `integer::and_associate`

```click
theorem and_associate<T: uintn>(a: T, b: T, c: T) {
    ensures ((a & b) & c : T) == (a & (b & c) : T);
}
```

Regrouping a chain of bitwise AND preserves every bit.

[uintn_word_laws.md](https://github.com/clicklang/click/blob/master/mdtests/uintn_word_laws.md) checks this theorem.

### `integer::or_commute`

```click
theorem or_commute<T: uintn>(a: T, b: T) {
    ensures (a | b : T) == (b | a : T);
}
```

Interchanging the operands of bitwise OR preserves the word.

[uintn_word_laws.md](https://github.com/clicklang/click/blob/master/mdtests/uintn_word_laws.md) checks this theorem.

### `integer::and_or`

```click
theorem and_or<T: uintn>(a: T, b: T, mask: T) {
    ensures ((a | b) & mask : T) == ((a & mask) | (b & mask) : T);
}
```

Masking a bitwise OR gives the OR of the masked operands.

[uintn_word_laws.md](https://github.com/clicklang/click/blob/master/mdtests/uintn_word_laws.md) checks this theorem.

### `integer::or_disjoint`

```click
theorem or_disjoint<T: uintn>(a: T, b: T) {
    requires (a & b : T) == 0;
    ensures (a | b : T) == (a + b : T) by {
        deduce((a & b : T) == 0);
    }
}
```

When no bit is set in both operands, their sum generates no carry. Their OR is the same word.

[uintn_word_laws.md](https://github.com/clicklang/click/blob/master/mdtests/uintn_word_laws.md) checks this theorem.

### `integer::mask_keep`

```click
theorem mask_keep<T: uintn>(a: T, mask: T) {
    requires (a & (~mask) : T) == 0;
    ensures (a & mask : T) == a by {
        deduce((a & (~mask) : T) == 0);
    }
}
```

A mask keeps a value with no bits outside the mask.

[uintn_word_laws.md](https://github.com/clicklang/click/blob/master/mdtests/uintn_word_laws.md) checks this theorem.

### `integer::xor_cancel`

```click
theorem xor_cancel<T: uintn>(a: T, b: T) {
    ensures ((a ^ b) ^ b : T) == a;
}
```

XOR with the same operand twice restores the input.

[uintn_word_laws.md](https://github.com/clicklang/click/blob/master/mdtests/uintn_word_laws.md) checks this theorem.

### `integer::complement_to_integer`

```click
theorem complement_to_integer<T: uintn>(a: T) {
    ensures to_integer((~a : T)) == integer::max<T>() - to_integer(a);
}
```

The mathematical reading of the complement is the maximum minus the original reading.

[uintn_word_laws.md](https://github.com/clicklang/click/blob/master/mdtests/uintn_word_laws.md) checks this theorem.

### `integer::shift_zero`

```click
theorem shift_zero<T: uintn>(a: T) {
    ensures (a << 0 : T) == a;
    ensures (a >> 0 : T) == a;
}
```

Shifting either way by zero preserves the word.

[uintn_word_laws.md](https://github.com/clicklang/click/blob/master/mdtests/uintn_word_laws.md) checks this theorem.

### `integer::shift_left_mul`

```click
theorem shift_left_mul<T: uintn>(a: T, k: T) {
    requires to_integer(k) < integer::bits<T>();
    ensures (a << k : T) == (a * (1 << k) : T);
}
```

Within the count domain, shifting left is modular multiplication by the corresponding power of two.

[uintn_word_laws.md](https://github.com/clicklang/click/blob/master/mdtests/uintn_word_laws.md) checks this theorem.

### `integer::shift_right_div`

```click
theorem shift_right_div<T: uintn>(a: T, k: T) {
    requires to_integer(k) < integer::bits<T>();
    ensures (a >> k : T) == (a / (1 << k) : T);
}
```

Within the count domain, shifting right divides by the corresponding power of two and rounds down.

[uintn_word_laws.md](https://github.com/clicklang/click/blob/master/mdtests/uintn_word_laws.md) checks this theorem.

### `integer::shift_right_le`

```click
theorem shift_right_le<T: uintn>(a: T, k: T) {
    requires to_integer(k) < integer::bits<T>();
    ensures (a >> k : T) <= a;
}
```

An unsigned right shift by a valid count never increases the word.

[uintn_word_laws.md](https://github.com/clicklang/click/blob/master/mdtests/uintn_word_laws.md) checks this theorem.

### `integer::quotient_remainder`

```click
theorem quotient_remainder<T: uintn>(a: T, b: T) {
    requires b != 0;
    ensures to_integer(a) == to_integer((a / b : T)) * to_integer(b) + to_integer((a % b : T)) by {
        deduce(b != 0);
    }
    ensures (a % b : T) < b by {
        deduce(b != 0);
    }
    ensures (a / b : T) <= a by {
        deduce(b != 0);
    }
}
```

For a nonzero divisor, the exact quotient times the divisor plus the remainder equals the dividend. The remainder is below the divisor and the quotient is at most the dividend.

[uintn_word_laws.md](https://github.com/clicklang/click/blob/master/mdtests/uintn_word_laws.md) checks this theorem.

### `integer::and_zero`

```click
theorem and_zero<T: uintn>(x: T) {
    ensures (x & 0 : T) == 0;
}
```

Clearing every bit gives the zero word.

[uintn_word_laws.md](https://github.com/clicklang/click/blob/master/mdtests/uintn_word_laws.md) checks this theorem.

### `integer::or_zero`

```click
theorem or_zero<T: uintn>(x: T) {
    ensures (x | 0 : T) == x;
}
```

Taking the bitwise OR with zero preserves the word.

[uintn_word_laws.md](https://github.com/clicklang/click/blob/master/mdtests/uintn_word_laws.md) checks this theorem.

### `integer::mask_subset`

```click
theorem mask_subset<T: uintn>(base: T, large: T, small: T) {
    requires (base & large : T) == 0;
    requires (large & small : T) == small;
    ensures (base & small : T) == 0 by {
        deduce((base & large : T) == 0, (large & small : T) == small);
    }
}
```

Clearing a mask clears every submask.

[uintn_word_laws.md](https://github.com/clicklang/click/blob/master/mdtests/uintn_word_laws.md) checks this theorem.

### `integer::mask_add_clear`

```click
theorem mask_add_clear<T: uintn>(base: T, tag: T, mask: T) {
    requires (base & (~mask) : T) == 0;
    requires (tag & mask : T) == 0;
    ensures ((base + tag) & mask : T) == base by {
        deduce((base & (~mask) : T) == 0, (tag & mask : T) == 0);
    }
}
```

A base inside a mask and a tag outside it have no common bits. Masking their sum recovers the base.

[uintn_word_laws.md](https://github.com/clicklang/click/blob/master/mdtests/uintn_word_laws.md) checks this theorem.

### `integer::or_masked`

```click
theorem or_masked<T: uintn>(base: T, tag: T, mask: T) {
    requires (base & mask : T) == 0;
    ensures (base | (tag & mask) : T) == (base + (tag & mask) : T) by {
        deduce((base & mask : T) == 0);
    }
}
```

If the base has no bits inside the mask, adding the masked tag equals setting those bits by OR.

[uintn_word_laws.md](https://github.com/clicklang/click/blob/master/mdtests/uintn_word_laws.md) checks this theorem.

### `integer::divide_to_integer`

```click
theorem divide_to_integer<T: uintn>(a: T, b: T) {
    requires to_integer(b) != 0;
    ensures to_integer((a / b : T)) == truncating_quotient(to_integer(a), to_integer(b)) by {
        deduce(to_integer(b) != 0);
    }
}
```

The integer observation of an unsigned quotient is the truncating quotient of the two observations when the divisor is positive.

[uintn_word_laws.md](https://github.com/clicklang/click/blob/master/mdtests/uintn_word_laws.md) checks this theorem.

### `integer::remainder_to_integer`

```click
theorem remainder_to_integer<T: uintn>(a: T, b: T) {
    requires to_integer(b) != 0;
    ensures to_integer((a % b : T)) == truncating_remainder(to_integer(a), to_integer(b)) by {
        deduce(to_integer(b) != 0);
    }
}
```

For a positive divisor the unsigned remainder agrees with the truncating remainder of the two observations.

[uintn_word_laws.md](https://github.com/clicklang/click/blob/master/mdtests/uintn_word_laws.md) checks this theorem.

### `integer::shift_left_exact`

```click
theorem shift_left_exact<T: uintn>(a: T, k: T) {
    requires to_integer(k) < integer::bits<T>();
    requires to_integer(a) * to_integer((1 << k : T)) < integer::modulus<T>();
    ensures to_integer((a << k : T)) == to_integer(a) * to_integer((1 << k : T)) by {
        deduce(to_integer(a) * to_integer((1 << k : T)) < integer::modulus<T>());
    }
}
```

A left shift is exact when the count is valid and the mathematical product fits. The word `(1 << k : T)` is the positive scale 2^k.

[uintn_word_laws.md](https://github.com/clicklang/click/blob/master/mdtests/uintn_word_laws.md) checks this theorem.

### `integer::uint64_and_commute`

```click
theorem uint64_and_commute(a: uint64, b: uint64) {
    ensures (a & b) == (b & a) by {
        apply(integer::and_commute(a, b));
    }
}
```

The `uint64` specialization of `integer::and_commute`.

[aligned_address_word_library.md](https://github.com/clicklang/click/blob/master/mdtests/aligned_address_word_library.md) checks this theorem.

### `integer::uint64_and_associate`

```click
theorem uint64_and_associate(a: uint64, b: uint64, c: uint64) {
    ensures ((a & b) & c) == (a & (b & c)) by {
        apply(integer::and_associate(a, b, c));
    }
}
```

The `uint64` specialization of `integer::and_associate`.

[aligned_address_word_library.md](https://github.com/clicklang/click/blob/master/mdtests/aligned_address_word_library.md) checks this theorem.

### `integer::uint64_or_commute`

```click
theorem uint64_or_commute(a: uint64, b: uint64) {
    ensures (a | b) == (b | a) by {
        apply(integer::or_commute(a, b));
    }
}
```

The `uint64` specialization of `integer::or_commute`.

[aligned_address_word_library.md](https://github.com/clicklang/click/blob/master/mdtests/aligned_address_word_library.md) checks this theorem.

### `integer::uint64_and_or`

```click
theorem uint64_and_or(a: uint64, b: uint64, mask: uint64) {
    ensures ((a | b) & mask) == ((a & mask) | (b & mask)) by {
        apply(integer::and_or(a, b, mask));
    }
}
```

The `uint64` specialization of `integer::and_or`.

[aligned_address_word_library.md](https://github.com/clicklang/click/blob/master/mdtests/aligned_address_word_library.md) checks this theorem.

### `integer::uint64_and_zero`

```click
theorem uint64_and_zero(a: uint64) {
    ensures (a & 0u64) == 0u64 by {
        apply(integer::and_zero(a));
    }
}
```

The `uint64` specialization of `integer::and_zero`.

[aligned_address_word_library.md](https://github.com/clicklang/click/blob/master/mdtests/aligned_address_word_library.md) checks this theorem.

### `integer::uint64_or_zero`

```click
theorem uint64_or_zero(a: uint64) {
    ensures (a | 0u64) == a by {
        apply(integer::or_zero(a));
    }
}
```

The `uint64` specialization of `integer::or_zero`.

[aligned_address_word_library.md](https://github.com/clicklang/click/blob/master/mdtests/aligned_address_word_library.md) checks this theorem.

### `integer::uint64_or_disjoint`

```click
theorem uint64_or_disjoint(a: uint64, b: uint64) {
    requires (a & b) == 0u64;
    ensures (a | b) == ((a + b) as uint64) by {
        apply(integer::or_disjoint(a, b));
    }
}
```

The `uint64` specialization of `integer::or_disjoint`.

[aligned_address_word_library.md](https://github.com/clicklang/click/blob/master/mdtests/aligned_address_word_library.md) checks this theorem.

### `integer::uint64_mask_add_low`

```click
axiom uint64_mask_add_low(base: uint64, tag: uint64, mask: uint64) {
    requires (mask & (mask + 1u64)) == 0u64;
    requires (base & mask) == 0u64;
    ensures ((base + tag) & mask) == (tag & mask);
}
```

**Axiom:** trusted, not proved.

### `integer::uint64_mask_add_high`

```click
axiom uint64_mask_add_high(base: uint64, tag: uint64, mask: uint64) {
    requires ((~mask) & ((~mask) + 1u64)) == 0u64;
    requires (base & (~mask)) == 0u64;
    ensures ((base + tag) & mask) == ((base + (tag & mask)) as uint64);
}
```

**Axiom:** trusted, not proved.

### `integer::uint64_mask_multiple`

```click
axiom uint64_mask_multiple(value: uint64, factor: uint64, mask: uint64) {
    requires (mask & (mask + 1u64)) == 0u64;
    requires (factor & mask) == 0u64;
    ensures ((value * factor) & mask) == 0u64;
}
```

**Axiom:** trusted, not proved.

### `integer::uint64_mask_keep`

```click
theorem uint64_mask_keep(base: uint64, mask: uint64) {
    requires (base & (~mask)) == 0u64;
    ensures (base & mask) == base by {
        apply(integer::mask_keep(base, mask));
    }
}
```

The `uint64` specialization of `integer::mask_keep`.

[aligned_address_word_library.md](https://github.com/clicklang/click/blob/master/mdtests/aligned_address_word_library.md) checks this theorem.

### `integer::uint64_mask_add_clear`

```click
theorem uint64_mask_add_clear(base: uint64, tag: uint64, mask: uint64) {
    requires ((~mask) & ((~mask) + 1u64)) == 0u64;
    requires (base & (~mask)) == 0u64;
    requires (tag & mask) == 0u64;
    ensures ((base + tag) & mask) == base by {
        apply(integer::mask_add_clear(base, tag, mask));
    }
}
```

The `uint64` specialization of `integer::mask_add_clear`.

[aligned_address_word_library.md](https://github.com/clicklang/click/blob/master/mdtests/aligned_address_word_library.md) checks this theorem.

### `integer::uint64_add_distinct`

```click
theorem uint64_add_distinct(base: uint64, a: uint64, b: uint64) {
    requires a != b;
    ensures ((base + a) as uint64) != ((base + b) as uint64) by {
        apply(integer::add_distinct(base, a, b));
    }
}
```

The `uint64` specialization of `integer::add_distinct`.

[aligned_address_word_library.md](https://github.com/clicklang/click/blob/master/mdtests/aligned_address_word_library.md) checks this theorem.

### `integer::uint64_add_subtract_cancel`

```click
theorem uint64_add_subtract_cancel(a: uint64, b: uint64) {
    ensures ((((a + b) as uint64) - a) as uint64) == b by {
        apply(integer::add_sub_cancel(a, b));
    }
}
```

The `uint64` specialization that subtracts the first addend from the sum.

[aligned_address_word_library.md](https://github.com/clicklang/click/blob/master/mdtests/aligned_address_word_library.md) checks this theorem.

### `integer::uint64_or_add_low`

```click
axiom uint64_or_add_low(base: uint64, tag: uint64, bits: uint64, mask: uint64) {
    requires (mask & (mask + 1u64)) == 0u64;
    requires (base & mask) == 0u64;
    requires (bits & mask) == bits;
    ensures ((base + tag) | bits) == ((base + (tag | bits)) as uint64);
}
```

**Axiom:** trusted, not proved.

### `integer::uint64_mask_subset`

```click
theorem uint64_mask_subset(base: uint64, large: uint64, small: uint64) {
    requires (base & large) == 0u64;
    requires (large & small) == small;
    ensures (base & small) == 0u64 by {
        apply(integer::mask_subset(base, large, small));
    }
}
```

The `uint64` specialization of `integer::mask_subset`.

[aligned_address_word_library.md](https://github.com/clicklang/click/blob/master/mdtests/aligned_address_word_library.md) checks this theorem.

### `integer::uint64_or_masked`

```click
theorem uint64_or_masked(base: uint64, tag: uint64, mask: uint64) {
    requires (base & mask) == 0u64;
    ensures (base | (tag & mask)) == ((base + (tag & mask)) as uint64) by {
        apply(integer::or_masked(base, tag, mask));
    }
}
```

The `uint64` specialization of `integer::or_masked`.

[aligned_address_word_library.md](https://github.com/clicklang/click/blob/master/mdtests/aligned_address_word_library.md) checks this theorem.

### `integer::uint8_pointer_add_address_int32`

```click
axiom uint8_pointer_add_address_int32(p: uint8*, index: int32) {
    ensures address(p + index) == ((address(p) + (index as uint64) * 1u64) as uint64);
}
```

**Axiom:** trusted, not proved.

### `integer::uint8_pointer_add_address_int64`

```click
axiom uint8_pointer_add_address_int64(p: uint8*, index: int64) {
    ensures address(p + index) == ((address(p) + (index as uint64) * 1u64) as uint64);
}
```

**Axiom:** trusted, not proved.

### `integer::uint8_pointer_add_address_uint64`

```click
axiom uint8_pointer_add_address_uint64(p: uint8*, index: uint64) {
    ensures address(p + index) == ((address(p) + index * 1u64) as uint64);
}
```

**Axiom:** trusted, not proved. A `size_t` index such as `p + n` with `size_t n`.

### `integer::uint8_pointer_distance_of_offset_uint64`

```click
axiom uint8_pointer_distance_of_offset_uint64(p: uint8*, q: uint8*, k: uint64) {
    requires p != 0 and q != 0;
    requires same_allocation(p, q);
    requires q == p + k;
    requires k <= 9223372036854775807u64;
    ensures defined(q - p);
    ensures to_integer(q - p) == to_integer(k);
}
```

**Axiom:** trusted, not proved. Two byte pointers into one allocation, one
formed from the other by an offset, are that offset apart (C11 6.5.6p9). The
offset must fit in `ptrdiff_t`, since the signed difference never equals a
larger one.
It also gives `defined(q - p)`: a later subtraction of the pair needs no
other bound on the distance.

### `integer::int8_pointer_add_address_int32`

```click
axiom int8_pointer_add_address_int32(p: int8*, index: int32) {
    ensures address(p + index) == ((address(p) + (index as uint64) * 1u64) as uint64);
}
```

**Axiom:** trusted, not proved.

### `integer::int8_pointer_add_address_int64`

```click
axiom int8_pointer_add_address_int64(p: int8*, index: int64) {
    ensures address(p + index) == ((address(p) + (index as uint64) * 1u64) as uint64);
}
```

**Axiom:** trusted, not proved.

### `integer::int8_pointer_add_address_uint64`

```click
axiom int8_pointer_add_address_uint64(p: int8*, index: uint64) {
    ensures address(p + index) == ((address(p) + index * 1u64) as uint64);
}
```

**Axiom:** trusted, not proved. A `size_t` index such as `p + n` with `size_t n`.

### `integer::uint16_pointer_add_address_int32`

```click
axiom uint16_pointer_add_address_int32(p: uint16*, index: int32) {
    ensures address(p + index) == ((address(p) + (index as uint64) * 2u64) as uint64);
}
```

**Axiom:** trusted, not proved.

### `integer::uint16_pointer_add_address_int64`

```click
axiom uint16_pointer_add_address_int64(p: uint16*, index: int64) {
    ensures address(p + index) == ((address(p) + (index as uint64) * 2u64) as uint64);
}
```

**Axiom:** trusted, not proved.

### `integer::uint16_pointer_add_address_uint64`

```click
axiom uint16_pointer_add_address_uint64(p: uint16*, index: uint64) {
    ensures address(p + index) == ((address(p) + index * 2u64) as uint64);
}
```

**Axiom:** trusted, not proved. A `size_t` index such as `p + n` with `size_t n`.

### `integer::int16_pointer_add_address_int32`

```click
axiom int16_pointer_add_address_int32(p: int16*, index: int32) {
    ensures address(p + index) == ((address(p) + (index as uint64) * 2u64) as uint64);
}
```

**Axiom:** trusted, not proved.

### `integer::int16_pointer_add_address_int64`

```click
axiom int16_pointer_add_address_int64(p: int16*, index: int64) {
    ensures address(p + index) == ((address(p) + (index as uint64) * 2u64) as uint64);
}
```

**Axiom:** trusted, not proved.

### `integer::int16_pointer_add_address_uint64`

```click
axiom int16_pointer_add_address_uint64(p: int16*, index: uint64) {
    ensures address(p + index) == ((address(p) + index * 2u64) as uint64);
}
```

**Axiom:** trusted, not proved. A `size_t` index such as `p + n` with `size_t n`.

### `integer::uint32_pointer_add_address_int32`

```click
axiom uint32_pointer_add_address_int32(p: uint32*, index: int32) {
    ensures address(p + index) == ((address(p) + (index as uint64) * 4u64) as uint64);
}
```

**Axiom:** trusted, not proved.

### `integer::uint32_pointer_add_address_int64`

```click
axiom uint32_pointer_add_address_int64(p: uint32*, index: int64) {
    ensures address(p + index) == ((address(p) + (index as uint64) * 4u64) as uint64);
}
```

**Axiom:** trusted, not proved.

### `integer::uint32_pointer_add_address_uint64`

```click
axiom uint32_pointer_add_address_uint64(p: uint32*, index: uint64) {
    ensures address(p + index) == ((address(p) + index * 4u64) as uint64);
}
```

**Axiom:** trusted, not proved. A `size_t` index such as `p + n` with `size_t n`.

### `integer::int32_pointer_add_address_int32`

```click
axiom int32_pointer_add_address_int32(p: int32*, index: int32) {
    ensures address(p + index) == ((address(p) + (index as uint64) * 4u64) as uint64);
}
```

**Axiom:** trusted, not proved.

### `integer::int32_pointer_add_address_int64`

```click
axiom int32_pointer_add_address_int64(p: int32*, index: int64) {
    ensures address(p + index) == ((address(p) + (index as uint64) * 4u64) as uint64);
}
```

**Axiom:** trusted, not proved.

### `integer::int32_pointer_add_address_uint64`

```click
axiom int32_pointer_add_address_uint64(p: int32*, index: uint64) {
    ensures address(p + index) == ((address(p) + index * 4u64) as uint64);
}
```

**Axiom:** trusted, not proved. A `size_t` index such as `p + n` with `size_t n`.

### `integer::uint64_pointer_add_address_int32`

```click
axiom uint64_pointer_add_address_int32(p: uint64*, index: int32) {
    ensures address(p + index) == ((address(p) + (index as uint64) * 8u64) as uint64);
}
```

**Axiom:** trusted, not proved.

### `integer::uint64_pointer_add_address_int64`

```click
axiom uint64_pointer_add_address_int64(p: uint64*, index: int64) {
    ensures address(p + index) == ((address(p) + (index as uint64) * 8u64) as uint64);
}
```

**Axiom:** trusted, not proved.

### `integer::uint64_pointer_add_address_uint64`

```click
axiom uint64_pointer_add_address_uint64(p: uint64*, index: uint64) {
    ensures address(p + index) == ((address(p) + index * 8u64) as uint64);
}
```

**Axiom:** trusted, not proved. A `size_t` index such as `p + n` with `size_t n`.

### `integer::int64_pointer_add_address_int32`

```click
axiom int64_pointer_add_address_int32(p: int64*, index: int32) {
    ensures address(p + index) == ((address(p) + (index as uint64) * 8u64) as uint64);
}
```

**Axiom:** trusted, not proved.

### `integer::int64_pointer_add_address_int64`

```click
axiom int64_pointer_add_address_int64(p: int64*, index: int64) {
    ensures address(p + index) == ((address(p) + (index as uint64) * 8u64) as uint64);
}
```

**Axiom:** trusted, not proved.

### `integer::int64_pointer_add_address_uint64`

```click
axiom int64_pointer_add_address_uint64(p: int64*, index: uint64) {
    ensures address(p + index) == ((address(p) + index * 8u64) as uint64);
}
```

**Axiom:** trusted, not proved. A `size_t` index such as `p + n` with `size_t n`.

### `integer::float32_pointer_add_address_int32`

```click
axiom float32_pointer_add_address_int32(p: float*, index: int32) {
    ensures address(p + index) == ((address(p) + (index as uint64) * 4u64) as uint64);
}
```

**Axiom:** trusted, not proved.

### `integer::float32_pointer_add_address_int64`

```click
axiom float32_pointer_add_address_int64(p: float*, index: int64) {
    ensures address(p + index) == ((address(p) + (index as uint64) * 4u64) as uint64);
}
```

**Axiom:** trusted, not proved.

### `integer::float32_pointer_add_address_uint64`

```click
axiom float32_pointer_add_address_uint64(p: float*, index: uint64) {
    ensures address(p + index) == ((address(p) + index * 4u64) as uint64);
}
```

**Axiom:** trusted, not proved. A `size_t` index such as `p + n` with `size_t n`.

### `integer::float64_pointer_add_address_int32`

```click
axiom float64_pointer_add_address_int32(p: double*, index: int32) {
    ensures address(p + index) == ((address(p) + (index as uint64) * 8u64) as uint64);
}
```

**Axiom:** trusted, not proved.

### `integer::float64_pointer_add_address_int64`

```click
axiom float64_pointer_add_address_int64(p: double*, index: int64) {
    ensures address(p + index) == ((address(p) + (index as uint64) * 8u64) as uint64);
}
```

**Axiom:** trusted, not proved.

### `integer::float64_pointer_add_address_uint64`

```click
axiom float64_pointer_add_address_uint64(p: double*, index: uint64) {
    ensures address(p + index) == ((address(p) + index * 8u64) as uint64);
}
```

**Axiom:** trusted, not proved. A `size_t` index such as `p + n` with `size_t n`.

### `integer::nonnegative_remainder_from_reconstruction`

Recover a nonnegative dividend's remainder from a reconstruction with a
positive divisor and an explicit remainder range. This is a proved helper for
transporting a bounded residue through scalar addition.

```click
theorem nonnegative_remainder_from_reconstruction(n: Integer, d: Integer, q: Integer, r: Integer) {
    requires d != 0;
    requires 1 <= d;
    requires 0 <= n;
    requires 0 <= r;
    requires r <= d - 1;
    requires n == q * d + r;
    ensures truncating_remainder(n, d) == r by {
        apply(integer::nonnegative_quotient_from_remainder(n, d, q, r));
        apply(integer::truncation_identity(n, d));
        have n == q * d + truncating_remainder(n, d) by close();
        have n == truncating_remainder(n, d) + q * d by {
            apply(integer::sum_commute(n, q * d, truncating_remainder(n, d)));
        }
        have n == r + q * d by {
            apply(integer::sum_commute(n, q * d, r));
        }
        apply(integer::sum_difference(n, truncating_remainder(n, d), q * d));
        apply(integer::sum_difference(n, r, q * d));
        close();
    }
}
```

**Verified use:** [`signed_interval_remainder_reconstruction.md`](https://github.com/clicklang/click/blob/master/mdtests/signed_interval_remainder_reconstruction.md).

### Pointer offset tests

The pointer translation axioms and addition associativity theorems below
share two checks. See the scalar-width strict replay matrix in [`pointer_offsets.rs`](https://github.com/clicklang/click/blob/master/src/surface/proof/smart_closures/pointer_offsets.rs) and representative named applications in [`pointer_offset_explicit_bridge.md`](https://github.com/clicklang/click/blob/master/mdtests/pointer_offset_explicit_bridge.md).

### `integer::uint8_pointer_translate_int32`

```click
axiom uint8_pointer_translate_int32(p: uint8*, q: uint8*, a: int32, b: int32, c: int32, d: int32) {
    requires p + a == q + b;
    requires to_integer(c) - to_integer(a) == to_integer(d) - to_integer(b);
    ensures p + c == q + d;
}
```

**Axiom:** trusted, not proved; both the pointer relation and exact Integer displacement equation are required.

**Verified use:** [pointer offset tests](#pointer-offset-tests).

### `integer::uint8_pointer_add_associate_int32`

```click
theorem uint8_pointer_add_associate_int32(p: uint8*, i: int32, j: int32) {
    requires defined(i + j);
    ensures (p + i) + j == p + (i + j) by {
        apply(integer::int32_add_to_integer(i, j));
        have (p + i) + 0 == p + i by close();
        have to_integer(j) - 0 == to_integer(i + j) - to_integer(i) by {
            rewrite(to_integer(i + j), to_integer(i) + to_integer(j));
            close();
        }
        apply(integer::uint8_pointer_translate_int32(p + i, p, 0, i, j, i + j));
    }
}
```

**Proved:** from pointer translation and the corresponding addition observation theorem.

**Verified use:** [pointer offset tests](#pointer-offset-tests).

### `integer::uint8_pointer_translate_uint64`

```click
axiom uint8_pointer_translate_uint64(p: uint8*, q: uint8*, a: uint64, b: uint64, c: uint64, d: uint64) {
    requires p + a == q + b;
    requires to_integer(c) - to_integer(a) == to_integer(d) - to_integer(b);
    ensures p + c == q + d;
}
```

**Axiom:** trusted, not proved; both the pointer relation and exact Integer displacement equation are required.

**Verified use:** [pointer offset tests](#pointer-offset-tests).

### `integer::uint8_pointer_add_associate_uint64`

```click
theorem uint8_pointer_add_associate_uint64(p: uint8*, i: uint64, j: uint64) {
    requires to_integer(i) + to_integer(j) <= 18446744073709551615;
    ensures (p + i) + j == p + (i + j) by {
        apply(integer::uint64_add_to_integer(i, j));
        have (p + i) + 0u64 == p + i by close();
        have to_integer(j) - 0 == to_integer(i + j) - to_integer(i) by {
            rewrite(to_integer(i + j), to_integer(i) + to_integer(j));
            close();
        }
        apply(integer::uint8_pointer_translate_uint64(p + i, p, 0u64, i, j, i + j));
    }
}
```

**Proved:** from pointer translation and the corresponding addition observation theorem.

**Verified use:** [pointer offset tests](#pointer-offset-tests).

### `integer::int8_pointer_translate_int32`

```click
axiom int8_pointer_translate_int32(p: int8*, q: int8*, a: int32, b: int32, c: int32, d: int32) {
    requires p + a == q + b;
    requires to_integer(c) - to_integer(a) == to_integer(d) - to_integer(b);
    ensures p + c == q + d;
}
```

**Axiom:** trusted, not proved; both the pointer relation and exact Integer displacement equation are required.

**Verified use:** [pointer offset tests](#pointer-offset-tests).

### `integer::int8_pointer_add_associate_int32`

```click
theorem int8_pointer_add_associate_int32(p: int8*, i: int32, j: int32) {
    requires defined(i + j);
    ensures (p + i) + j == p + (i + j) by {
        apply(integer::int32_add_to_integer(i, j));
        have (p + i) + 0 == p + i by close();
        have to_integer(j) - 0 == to_integer(i + j) - to_integer(i) by {
            rewrite(to_integer(i + j), to_integer(i) + to_integer(j));
            close();
        }
        apply(integer::int8_pointer_translate_int32(p + i, p, 0, i, j, i + j));
    }
}
```

**Proved:** from pointer translation and the corresponding addition observation theorem.

**Verified use:** [pointer offset tests](#pointer-offset-tests).

### `integer::int8_pointer_translate_uint64`

```click
axiom int8_pointer_translate_uint64(p: int8*, q: int8*, a: uint64, b: uint64, c: uint64, d: uint64) {
    requires p + a == q + b;
    requires to_integer(c) - to_integer(a) == to_integer(d) - to_integer(b);
    ensures p + c == q + d;
}
```

**Axiom:** trusted, not proved; both the pointer relation and exact Integer displacement equation are required.

**Verified use:** [pointer offset tests](#pointer-offset-tests).

### `integer::int8_pointer_add_associate_uint64`

```click
theorem int8_pointer_add_associate_uint64(p: int8*, i: uint64, j: uint64) {
    requires to_integer(i) + to_integer(j) <= 18446744073709551615;
    ensures (p + i) + j == p + (i + j) by {
        apply(integer::uint64_add_to_integer(i, j));
        have (p + i) + 0u64 == p + i by close();
        have to_integer(j) - 0 == to_integer(i + j) - to_integer(i) by {
            rewrite(to_integer(i + j), to_integer(i) + to_integer(j));
            close();
        }
        apply(integer::int8_pointer_translate_uint64(p + i, p, 0u64, i, j, i + j));
    }
}
```

**Proved:** from pointer translation and the corresponding addition observation theorem.

**Verified use:** [pointer offset tests](#pointer-offset-tests).

### `integer::uint16_pointer_translate_int32`

```click
axiom uint16_pointer_translate_int32(p: uint16*, q: uint16*, a: int32, b: int32, c: int32, d: int32) {
    requires p + a == q + b;
    requires to_integer(c) - to_integer(a) == to_integer(d) - to_integer(b);
    ensures p + c == q + d;
}
```

**Axiom:** trusted, not proved; both the pointer relation and exact Integer displacement equation are required.

**Verified use:** [pointer offset tests](#pointer-offset-tests).

### `integer::uint16_pointer_add_associate_int32`

```click
theorem uint16_pointer_add_associate_int32(p: uint16*, i: int32, j: int32) {
    requires defined(i + j);
    ensures (p + i) + j == p + (i + j) by {
        apply(integer::int32_add_to_integer(i, j));
        have (p + i) + 0 == p + i by close();
        have to_integer(j) - 0 == to_integer(i + j) - to_integer(i) by {
            rewrite(to_integer(i + j), to_integer(i) + to_integer(j));
            close();
        }
        apply(integer::uint16_pointer_translate_int32(p + i, p, 0, i, j, i + j));
    }
}
```

**Proved:** from pointer translation and the corresponding addition observation theorem.

**Verified use:** [pointer offset tests](#pointer-offset-tests).

### `integer::uint16_pointer_translate_uint64`

```click
axiom uint16_pointer_translate_uint64(p: uint16*, q: uint16*, a: uint64, b: uint64, c: uint64, d: uint64) {
    requires p + a == q + b;
    requires to_integer(c) - to_integer(a) == to_integer(d) - to_integer(b);
    ensures p + c == q + d;
}
```

**Axiom:** trusted, not proved; both the pointer relation and exact Integer displacement equation are required.

**Verified use:** [pointer offset tests](#pointer-offset-tests).

### `integer::uint16_pointer_add_associate_uint64`

```click
theorem uint16_pointer_add_associate_uint64(p: uint16*, i: uint64, j: uint64) {
    requires to_integer(i) + to_integer(j) <= 18446744073709551615;
    ensures (p + i) + j == p + (i + j) by {
        apply(integer::uint64_add_to_integer(i, j));
        have (p + i) + 0u64 == p + i by close();
        have to_integer(j) - 0 == to_integer(i + j) - to_integer(i) by {
            rewrite(to_integer(i + j), to_integer(i) + to_integer(j));
            close();
        }
        apply(integer::uint16_pointer_translate_uint64(p + i, p, 0u64, i, j, i + j));
    }
}
```

**Proved:** from pointer translation and the corresponding addition observation theorem.

**Verified use:** [pointer offset tests](#pointer-offset-tests).

### `integer::int16_pointer_translate_int32`

```click
axiom int16_pointer_translate_int32(p: int16*, q: int16*, a: int32, b: int32, c: int32, d: int32) {
    requires p + a == q + b;
    requires to_integer(c) - to_integer(a) == to_integer(d) - to_integer(b);
    ensures p + c == q + d;
}
```

**Axiom:** trusted, not proved; both the pointer relation and exact Integer displacement equation are required.

**Verified use:** [pointer offset tests](#pointer-offset-tests).

### `integer::int16_pointer_add_associate_int32`

```click
theorem int16_pointer_add_associate_int32(p: int16*, i: int32, j: int32) {
    requires defined(i + j);
    ensures (p + i) + j == p + (i + j) by {
        apply(integer::int32_add_to_integer(i, j));
        have (p + i) + 0 == p + i by close();
        have to_integer(j) - 0 == to_integer(i + j) - to_integer(i) by {
            rewrite(to_integer(i + j), to_integer(i) + to_integer(j));
            close();
        }
        apply(integer::int16_pointer_translate_int32(p + i, p, 0, i, j, i + j));
    }
}
```

**Proved:** from pointer translation and the corresponding addition observation theorem.

**Verified use:** [pointer offset tests](#pointer-offset-tests).

### `integer::int16_pointer_translate_uint64`

```click
axiom int16_pointer_translate_uint64(p: int16*, q: int16*, a: uint64, b: uint64, c: uint64, d: uint64) {
    requires p + a == q + b;
    requires to_integer(c) - to_integer(a) == to_integer(d) - to_integer(b);
    ensures p + c == q + d;
}
```

**Axiom:** trusted, not proved; both the pointer relation and exact Integer displacement equation are required.

**Verified use:** [pointer offset tests](#pointer-offset-tests).

### `integer::int16_pointer_add_associate_uint64`

```click
theorem int16_pointer_add_associate_uint64(p: int16*, i: uint64, j: uint64) {
    requires to_integer(i) + to_integer(j) <= 18446744073709551615;
    ensures (p + i) + j == p + (i + j) by {
        apply(integer::uint64_add_to_integer(i, j));
        have (p + i) + 0u64 == p + i by close();
        have to_integer(j) - 0 == to_integer(i + j) - to_integer(i) by {
            rewrite(to_integer(i + j), to_integer(i) + to_integer(j));
            close();
        }
        apply(integer::int16_pointer_translate_uint64(p + i, p, 0u64, i, j, i + j));
    }
}
```

**Proved:** from pointer translation and the corresponding addition observation theorem.

**Verified use:** [pointer offset tests](#pointer-offset-tests).

### `integer::uint32_pointer_translate_int32`

```click
axiom uint32_pointer_translate_int32(p: uint32*, q: uint32*, a: int32, b: int32, c: int32, d: int32) {
    requires p + a == q + b;
    requires to_integer(c) - to_integer(a) == to_integer(d) - to_integer(b);
    ensures p + c == q + d;
}
```

**Axiom:** trusted, not proved; both the pointer relation and exact Integer displacement equation are required.

**Verified use:** [pointer offset tests](#pointer-offset-tests).

### `integer::uint32_pointer_add_associate_int32`

```click
theorem uint32_pointer_add_associate_int32(p: uint32*, i: int32, j: int32) {
    requires defined(i + j);
    ensures (p + i) + j == p + (i + j) by {
        apply(integer::int32_add_to_integer(i, j));
        have (p + i) + 0 == p + i by close();
        have to_integer(j) - 0 == to_integer(i + j) - to_integer(i) by {
            rewrite(to_integer(i + j), to_integer(i) + to_integer(j));
            close();
        }
        apply(integer::uint32_pointer_translate_int32(p + i, p, 0, i, j, i + j));
    }
}
```

**Proved:** from pointer translation and the corresponding addition observation theorem.

**Verified use:** [pointer offset tests](#pointer-offset-tests).

### `integer::uint32_pointer_translate_uint64`

```click
axiom uint32_pointer_translate_uint64(p: uint32*, q: uint32*, a: uint64, b: uint64, c: uint64, d: uint64) {
    requires p + a == q + b;
    requires to_integer(c) - to_integer(a) == to_integer(d) - to_integer(b);
    ensures p + c == q + d;
}
```

**Axiom:** trusted, not proved; both the pointer relation and exact Integer displacement equation are required.

**Verified use:** [pointer offset tests](#pointer-offset-tests).

### `integer::uint32_pointer_add_associate_uint64`

```click
theorem uint32_pointer_add_associate_uint64(p: uint32*, i: uint64, j: uint64) {
    requires to_integer(i) + to_integer(j) <= 18446744073709551615;
    ensures (p + i) + j == p + (i + j) by {
        apply(integer::uint64_add_to_integer(i, j));
        have (p + i) + 0u64 == p + i by close();
        have to_integer(j) - 0 == to_integer(i + j) - to_integer(i) by {
            rewrite(to_integer(i + j), to_integer(i) + to_integer(j));
            close();
        }
        apply(integer::uint32_pointer_translate_uint64(p + i, p, 0u64, i, j, i + j));
    }
}
```

**Proved:** from pointer translation and the corresponding addition observation theorem.

**Verified use:** [pointer offset tests](#pointer-offset-tests).

### `integer::int32_pointer_translate_int32`

```click
axiom int32_pointer_translate_int32(p: int32*, q: int32*, a: int32, b: int32, c: int32, d: int32) {
    requires p + a == q + b;
    requires to_integer(c) - to_integer(a) == to_integer(d) - to_integer(b);
    ensures p + c == q + d;
}
```

**Axiom:** trusted, not proved; both the pointer relation and exact Integer displacement equation are required.

**Verified use:** [pointer offset tests](#pointer-offset-tests).

### `integer::int32_pointer_add_associate_int32`

```click
theorem int32_pointer_add_associate_int32(p: int32*, i: int32, j: int32) {
    requires defined(i + j);
    ensures (p + i) + j == p + (i + j) by {
        apply(integer::int32_add_to_integer(i, j));
        have (p + i) + 0 == p + i by close();
        have to_integer(j) - 0 == to_integer(i + j) - to_integer(i) by {
            rewrite(to_integer(i + j), to_integer(i) + to_integer(j));
            close();
        }
        apply(integer::int32_pointer_translate_int32(p + i, p, 0, i, j, i + j));
    }
}
```

**Proved:** from pointer translation and the corresponding addition observation theorem.

**Verified use:** [pointer offset tests](#pointer-offset-tests).

### `integer::int32_pointer_translate_uint64`

```click
axiom int32_pointer_translate_uint64(p: int32*, q: int32*, a: uint64, b: uint64, c: uint64, d: uint64) {
    requires p + a == q + b;
    requires to_integer(c) - to_integer(a) == to_integer(d) - to_integer(b);
    ensures p + c == q + d;
}
```

**Axiom:** trusted, not proved; both the pointer relation and exact Integer displacement equation are required.

**Verified use:** [pointer offset tests](#pointer-offset-tests).

### `integer::int32_pointer_add_associate_uint64`

```click
theorem int32_pointer_add_associate_uint64(p: int32*, i: uint64, j: uint64) {
    requires to_integer(i) + to_integer(j) <= 18446744073709551615;
    ensures (p + i) + j == p + (i + j) by {
        apply(integer::uint64_add_to_integer(i, j));
        have (p + i) + 0u64 == p + i by close();
        have to_integer(j) - 0 == to_integer(i + j) - to_integer(i) by {
            rewrite(to_integer(i + j), to_integer(i) + to_integer(j));
            close();
        }
        apply(integer::int32_pointer_translate_uint64(p + i, p, 0u64, i, j, i + j));
    }
}
```

**Proved:** from pointer translation and the corresponding addition observation theorem.

**Verified use:** [pointer offset tests](#pointer-offset-tests).

### `integer::uint64_pointer_translate_int32`

```click
axiom uint64_pointer_translate_int32(p: uint64*, q: uint64*, a: int32, b: int32, c: int32, d: int32) {
    requires p + a == q + b;
    requires to_integer(c) - to_integer(a) == to_integer(d) - to_integer(b);
    ensures p + c == q + d;
}
```

**Axiom:** trusted, not proved; both the pointer relation and exact Integer displacement equation are required.

**Verified use:** [pointer offset tests](#pointer-offset-tests).

### `integer::uint64_pointer_add_associate_int32`

```click
theorem uint64_pointer_add_associate_int32(p: uint64*, i: int32, j: int32) {
    requires defined(i + j);
    ensures (p + i) + j == p + (i + j) by {
        apply(integer::int32_add_to_integer(i, j));
        have (p + i) + 0 == p + i by close();
        have to_integer(j) - 0 == to_integer(i + j) - to_integer(i) by {
            rewrite(to_integer(i + j), to_integer(i) + to_integer(j));
            close();
        }
        apply(integer::uint64_pointer_translate_int32(p + i, p, 0, i, j, i + j));
    }
}
```

**Proved:** from pointer translation and the corresponding addition observation theorem.

**Verified use:** [pointer offset tests](#pointer-offset-tests).

### `integer::uint64_pointer_translate_uint64`

```click
axiom uint64_pointer_translate_uint64(p: uint64*, q: uint64*, a: uint64, b: uint64, c: uint64, d: uint64) {
    requires p + a == q + b;
    requires to_integer(c) - to_integer(a) == to_integer(d) - to_integer(b);
    ensures p + c == q + d;
}
```

**Axiom:** trusted, not proved; both the pointer relation and exact Integer displacement equation are required.

**Verified use:** [pointer offset tests](#pointer-offset-tests).

### `integer::uint64_pointer_add_associate_uint64`

```click
theorem uint64_pointer_add_associate_uint64(p: uint64*, i: uint64, j: uint64) {
    requires to_integer(i) + to_integer(j) <= 18446744073709551615;
    ensures (p + i) + j == p + (i + j) by {
        apply(integer::uint64_add_to_integer(i, j));
        have (p + i) + 0u64 == p + i by close();
        have to_integer(j) - 0 == to_integer(i + j) - to_integer(i) by {
            rewrite(to_integer(i + j), to_integer(i) + to_integer(j));
            close();
        }
        apply(integer::uint64_pointer_translate_uint64(p + i, p, 0u64, i, j, i + j));
    }
}
```

**Proved:** from pointer translation and the corresponding addition observation theorem.

**Verified use:** [pointer offset tests](#pointer-offset-tests).

### `integer::int64_pointer_translate_int32`

```click
axiom int64_pointer_translate_int32(p: int64*, q: int64*, a: int32, b: int32, c: int32, d: int32) {
    requires p + a == q + b;
    requires to_integer(c) - to_integer(a) == to_integer(d) - to_integer(b);
    ensures p + c == q + d;
}
```

**Axiom:** trusted, not proved; both the pointer relation and exact Integer displacement equation are required.

**Verified use:** [pointer offset tests](#pointer-offset-tests).

### `integer::int64_pointer_add_associate_int32`

```click
theorem int64_pointer_add_associate_int32(p: int64*, i: int32, j: int32) {
    requires defined(i + j);
    ensures (p + i) + j == p + (i + j) by {
        apply(integer::int32_add_to_integer(i, j));
        have (p + i) + 0 == p + i by close();
        have to_integer(j) - 0 == to_integer(i + j) - to_integer(i) by {
            rewrite(to_integer(i + j), to_integer(i) + to_integer(j));
            close();
        }
        apply(integer::int64_pointer_translate_int32(p + i, p, 0, i, j, i + j));
    }
}
```

**Proved:** from pointer translation and the corresponding addition observation theorem.

**Verified use:** [pointer offset tests](#pointer-offset-tests).

### `integer::int64_pointer_translate_uint64`

```click
axiom int64_pointer_translate_uint64(p: int64*, q: int64*, a: uint64, b: uint64, c: uint64, d: uint64) {
    requires p + a == q + b;
    requires to_integer(c) - to_integer(a) == to_integer(d) - to_integer(b);
    ensures p + c == q + d;
}
```

**Axiom:** trusted, not proved; both the pointer relation and exact Integer displacement equation are required.

**Verified use:** [pointer offset tests](#pointer-offset-tests).

### `integer::int64_pointer_add_associate_uint64`

```click
theorem int64_pointer_add_associate_uint64(p: int64*, i: uint64, j: uint64) {
    requires to_integer(i) + to_integer(j) <= 18446744073709551615;
    ensures (p + i) + j == p + (i + j) by {
        apply(integer::uint64_add_to_integer(i, j));
        have (p + i) + 0u64 == p + i by close();
        have to_integer(j) - 0 == to_integer(i + j) - to_integer(i) by {
            rewrite(to_integer(i + j), to_integer(i) + to_integer(j));
            close();
        }
        apply(integer::int64_pointer_translate_uint64(p + i, p, 0u64, i, j, i + j));
    }
}
```

**Proved:** from pointer translation and the corresponding addition observation theorem.

**Verified use:** [pointer offset tests](#pointer-offset-tests).

### `integer::float32_pointer_translate_int32`

```click
axiom float32_pointer_translate_int32(p: float*, q: float*, a: int32, b: int32, c: int32, d: int32) {
    requires p + a == q + b;
    requires to_integer(c) - to_integer(a) == to_integer(d) - to_integer(b);
    ensures p + c == q + d;
}
```

**Axiom:** trusted, not proved; both the pointer relation and exact Integer displacement equation are required.

**Verified use:** [pointer offset tests](#pointer-offset-tests).

### `integer::float32_pointer_add_associate_int32`

```click
theorem float32_pointer_add_associate_int32(p: float*, i: int32, j: int32) {
    requires defined(i + j);
    ensures (p + i) + j == p + (i + j) by {
        apply(integer::int32_add_to_integer(i, j));
        have (p + i) + 0 == p + i by close();
        have to_integer(j) - 0 == to_integer(i + j) - to_integer(i) by {
            rewrite(to_integer(i + j), to_integer(i) + to_integer(j));
            close();
        }
        apply(integer::float32_pointer_translate_int32(p + i, p, 0, i, j, i + j));
    }
}
```

**Proved:** from pointer translation and the corresponding addition observation theorem.

**Verified use:** [pointer offset tests](#pointer-offset-tests).

### `integer::float32_pointer_translate_uint64`

```click
axiom float32_pointer_translate_uint64(p: float*, q: float*, a: uint64, b: uint64, c: uint64, d: uint64) {
    requires p + a == q + b;
    requires to_integer(c) - to_integer(a) == to_integer(d) - to_integer(b);
    ensures p + c == q + d;
}
```

**Axiom:** trusted, not proved; both the pointer relation and exact Integer displacement equation are required.

**Verified use:** [pointer offset tests](#pointer-offset-tests).

### `integer::float32_pointer_add_associate_uint64`

```click
theorem float32_pointer_add_associate_uint64(p: float*, i: uint64, j: uint64) {
    requires to_integer(i) + to_integer(j) <= 18446744073709551615;
    ensures (p + i) + j == p + (i + j) by {
        apply(integer::uint64_add_to_integer(i, j));
        have (p + i) + 0u64 == p + i by close();
        have to_integer(j) - 0 == to_integer(i + j) - to_integer(i) by {
            rewrite(to_integer(i + j), to_integer(i) + to_integer(j));
            close();
        }
        apply(integer::float32_pointer_translate_uint64(p + i, p, 0u64, i, j, i + j));
    }
}
```

**Proved:** from pointer translation and the corresponding addition observation theorem.

**Verified use:** [pointer offset tests](#pointer-offset-tests).

### `integer::float64_pointer_translate_int32`

```click
axiom float64_pointer_translate_int32(p: double*, q: double*, a: int32, b: int32, c: int32, d: int32) {
    requires p + a == q + b;
    requires to_integer(c) - to_integer(a) == to_integer(d) - to_integer(b);
    ensures p + c == q + d;
}
```

**Axiom:** trusted, not proved; both the pointer relation and exact Integer displacement equation are required.

**Verified use:** [pointer offset tests](#pointer-offset-tests).

### `integer::float64_pointer_add_associate_int32`

```click
theorem float64_pointer_add_associate_int32(p: double*, i: int32, j: int32) {
    requires defined(i + j);
    ensures (p + i) + j == p + (i + j) by {
        apply(integer::int32_add_to_integer(i, j));
        have (p + i) + 0 == p + i by close();
        have to_integer(j) - 0 == to_integer(i + j) - to_integer(i) by {
            rewrite(to_integer(i + j), to_integer(i) + to_integer(j));
            close();
        }
        apply(integer::float64_pointer_translate_int32(p + i, p, 0, i, j, i + j));
    }
}
```

**Proved:** from pointer translation and the corresponding addition observation theorem.

**Verified use:** [pointer offset tests](#pointer-offset-tests).

### `integer::float64_pointer_translate_uint64`

```click
axiom float64_pointer_translate_uint64(p: double*, q: double*, a: uint64, b: uint64, c: uint64, d: uint64) {
    requires p + a == q + b;
    requires to_integer(c) - to_integer(a) == to_integer(d) - to_integer(b);
    ensures p + c == q + d;
}
```

**Axiom:** trusted, not proved; both the pointer relation and exact Integer displacement equation are required.

**Verified use:** [pointer offset tests](#pointer-offset-tests).

### `integer::float64_pointer_add_associate_uint64`

```click
theorem float64_pointer_add_associate_uint64(p: double*, i: uint64, j: uint64) {
    requires to_integer(i) + to_integer(j) <= 18446744073709551615;
    ensures (p + i) + j == p + (i + j) by {
        apply(integer::uint64_add_to_integer(i, j));
        have (p + i) + 0u64 == p + i by close();
        have to_integer(j) - 0 == to_integer(i + j) - to_integer(i) by {
            rewrite(to_integer(i + j), to_integer(i) + to_integer(j));
            close();
        }
        apply(integer::float64_pointer_translate_uint64(p + i, p, 0u64, i, j, i + j));
    }
}
```

**Proved:** from pointer translation and the corresponding addition observation theorem.

**Verified use:** [pointer offset tests](#pointer-offset-tests).

These declarations define `&` bit by bit and derive the low-mask laws from that definition by induction on the mask width.

### `integer::uint64_and_bits`

```click
axiom uint64_and_bits(a: uint64, b: uint64) {
    ensures to_integer(a & b) == 2 * to_integer((a / 2u64) & (b / 2u64)) + to_integer(a % 2u64) * to_integer(b % 2u64);
}
```

**Axiom:** trusted, not proved. It defines `&` bit by bit: the low bit of `a & b` is the product of the operands' low bits, and the remaining bits are the `&` of the halved operands. The modular oracle in [`address_words.rs`](https://github.com/clicklang/click/blob/master/src/surface/proof/smart_closures/address_words.rs) checks it with the other word laws.

**Verified use:** [`a_low_bit_mask_keeps_a_small_value_and_reduces_any_value.md`](https://github.com/clicklang/click/blob/master/mdtests/a_low_bit_mask_keeps_a_small_value_and_reduces_any_value.md).

### `integer::power_of_two`

```click
function power_of_two(k: int32) -> Integer
    decreases k
{
    if k <= 0 { 1 } else { 2 * integer::power_of_two(k - 1) }
}
```

**Meaning:** 2^k for `k >= 0`, and 1 below. It evaluates at a constant `k`, so `close()` proves `integer::power_of_two(7) == 128`.

**Kind:** function. Parameter types and the result type are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate.

### `integer::uint64_shift_down`

```click
function uint64_shift_down(x: uint64, k: int32) -> Integer
    decreases k
{
    if k <= 0 { to_integer(x) } else { integer::uint64_shift_down(x / 2u64, k - 1) }
}
```

**Meaning:** `x` divided by 2^k, rounding down, for `k >= 0`. It is total, so the low-mask induction can state it under its quantifiers.

**Kind:** function. Parameter types and the result type are normative in the declaration above.

**Verified use:** [`mdtests/stdlib_every_symbol.md`](https://github.com/clicklang/click/blob/master/mdtests/stdlib_every_symbol.md) exercises this symbol and is checked by the ordinary mdtest gate.

### `integer::power_of_two_positive`

```click
theorem power_of_two_positive(k: int32) {
    requires k >= 0;
    ensures 1 <= integer::power_of_two(k) by {
        let ih = induct(k);
        if k <= 0 {
            reveal(integer::power_of_two(k));
            close();
        } else {
            have 0 < k by { close(); }
            apply(integer::int32_sub_one_nonneg_of_pos(k));
            apply(integer::int32_sub_one_lt_of_pos(k));
            apply(ih(k - 1));
            reveal(integer::power_of_two(k));
            close();
        }
    }
}
```

**Proved:** by induction on `k`.

**Verified use:** [`a_low_bit_mask_keeps_a_small_value_and_reduces_any_value.md`](https://github.com/clicklang/click/blob/master/mdtests/a_low_bit_mask_keeps_a_small_value_and_reduces_any_value.md).

### `integer::uint64_and_low_mask_reassemble`

```click
theorem uint64_and_low_mask_reassemble(a: Integer, h: Integer, b: Integer, t: Integer, y: Integer, x: Integer) {
    requires a == 2 * h + b;
    requires h + t == y;
    requires x == y * 2 + b;
    ensures a + 2 * t == x by { close(); }
}
```

**Proved:** by `close()`; the Integer arithmetic step of the low-mask induction.

**Verified use:** [`a_low_bit_mask_keeps_a_small_value_and_reduces_any_value.md`](https://github.com/clicklang/click/blob/master/mdtests/a_low_bit_mask_keeps_a_small_value_and_reduces_any_value.md).

### `integer::uint64_and_low_mask_bound`

```click
theorem uint64_and_low_mask_bound(a: Integer, h: Integer, b: Integer, p: Integer) {
    requires a == 2 * h + b;
    requires h <= p - 1;
    requires b <= 1;
    ensures a <= 2 * p - 1 by { close(); }
}
```

**Proved:** by `close()`; the Integer bound step of the low-mask induction.

**Verified use:** [`a_low_bit_mask_keeps_a_small_value_and_reduces_any_value.md`](https://github.com/clicklang/click/blob/master/mdtests/a_low_bit_mask_keeps_a_small_value_and_reduces_any_value.md).

### `integer::uint64_and_low_mask_bit`

```click
theorem uint64_and_low_mask_bit(k: int32, j: int32, x: uint64, m: uint64) {
    requires j >= 0;
    requires j == k - 1;
    requires k >= 1;
    requires to_integer(m) == integer::power_of_two(k) - 1;
    requires to_integer(m / 2u64) == integer::power_of_two(j) - 1 implies to_integer((x / 2u64) & (m / 2u64)) + integer::power_of_two(j) * integer::uint64_shift_down(x / 2u64, j) == to_integer(x / 2u64) and to_integer((x / 2u64) & (m / 2u64)) <= integer::power_of_two(j) - 1;
    ensures to_integer(x & m) + integer::power_of_two(k) * integer::uint64_shift_down(x, k) == to_integer(x) and to_integer(x & m) <= integer::power_of_two(k) - 1 by {
        have not (k <= 0) by { close(); }
        have k - 1 == j by { close(); }
        have integer::power_of_two(k - 1) == integer::power_of_two(j) by { close(); }
        reveal(integer::power_of_two(k));
        have integer::power_of_two(k) == 2 * integer::power_of_two(j) by { close(); }
        have integer::uint64_shift_down(x / 2u64, k - 1) == integer::uint64_shift_down(x / 2u64, j) by { close(); }
        reveal(integer::uint64_shift_down(x, k));
        have integer::uint64_shift_down(x, k) == integer::uint64_shift_down(x / 2u64, j) by { close(); }
        have to_integer(m) == (integer::power_of_two(j) - 1) * 2 + 1 by { close(); }
        apply(integer::nonnegative_remainder_from_reconstruction(to_integer(m), 2, integer::power_of_two(j) - 1, 1));
        apply(integer::nonnegative_quotient_from_remainder(to_integer(m), 2, integer::power_of_two(j) - 1, 1));
        apply(integer::uint64_remainder_to_integer(m, 2u64));
        apply(integer::uint64_divide_to_integer(m, 2u64));
        have to_integer(m % 2u64) == 1 by { close(); }
        have to_integer(m / 2u64) == integer::power_of_two(j) - 1 by { close(); }
        have to_integer((x / 2u64) & (m / 2u64)) + integer::power_of_two(j) * integer::uint64_shift_down(x / 2u64, j) == to_integer(x / 2u64) by { close(); }
        have to_integer((x / 2u64) & (m / 2u64)) <= integer::power_of_two(j) - 1 by { close(); }
        apply(integer::uint64_and_bits(x, m));
        have to_integer(x & m) == 2 * to_integer((x / 2u64) & (m / 2u64)) + to_integer(x % 2u64) by { close(); }
        apply(integer::uint64_divide_to_integer(x, 2u64));
        apply(integer::uint64_remainder_to_integer(x, 2u64));
        apply(integer::truncation_identity(to_integer(x), 2));
        have to_integer(x) == to_integer(x / 2u64) * 2 + to_integer(x % 2u64) by { close(); }
        apply(integer::positive_divisor_remainder_upper(to_integer(x), 2));
        have to_integer(x % 2u64) <= 1 by { close(); }
        have integer::power_of_two(k) * integer::uint64_shift_down(x, k) == 2 * (integer::power_of_two(j) * integer::uint64_shift_down(x / 2u64, j)) by {
            rewrite(integer::power_of_two(k), 2 * integer::power_of_two(j));
            rewrite(integer::uint64_shift_down(x, k), integer::uint64_shift_down(x / 2u64, j));
            apply(integer::multiply_associative(2, integer::power_of_two(j), integer::uint64_shift_down(x / 2u64, j)));
        }
        apply(integer::uint64_and_low_mask_reassemble(to_integer(x & m), to_integer((x / 2u64) & (m / 2u64)), to_integer(x % 2u64), integer::power_of_two(j) * integer::uint64_shift_down(x / 2u64, j), to_integer(x / 2u64), to_integer(x)));
        apply(integer::uint64_and_low_mask_bound(to_integer(x & m), to_integer((x / 2u64) & (m / 2u64)), to_integer(x % 2u64), integer::power_of_two(j)));
        have to_integer(x & m) + integer::power_of_two(k) * integer::uint64_shift_down(x, k) == to_integer(x) by { rewrite(integer::power_of_two(k) * integer::uint64_shift_down(x, k), 2 * (integer::power_of_two(j) * integer::uint64_shift_down(x / 2u64, j))); }
        have to_integer(x & m) <= integer::power_of_two(k) - 1 by { rewrite(integer::power_of_two(k), 2 * integer::power_of_two(j)); }
    }
}
```

**Proved:** from `integer::uint64_and_bits` and the division laws; one element of the low-mask induction step.

**Verified use:** [`a_low_bit_mask_keeps_a_small_value_and_reduces_any_value.md`](https://github.com/clicklang/click/blob/master/mdtests/a_low_bit_mask_keeps_a_small_value_and_reduces_any_value.md).

### `integer::uint64_and_low_mask_step`

```click
theorem uint64_and_low_mask_step(k: int32, j: int32) {
    requires j >= 0;
    requires j == k - 1;
    requires k >= 1;
    requires forall (x: uint64) { forall (m: uint64) { to_integer(m) == integer::power_of_two(j) - 1 implies to_integer(x & m) + integer::power_of_two(j) * integer::uint64_shift_down(x, j) == to_integer(x) and to_integer(x & m) <= integer::power_of_two(j) - 1 } };
    ensures forall (x: uint64) { forall (m: uint64) { to_integer(m) == integer::power_of_two(k) - 1 implies to_integer(x & m) + integer::power_of_two(k) * integer::uint64_shift_down(x, k) == to_integer(x) and to_integer(x & m) <= integer::power_of_two(k) - 1 } } by {
        intro(x) { intro(m) { intro() {
            instantiate(forall (x: uint64) { forall (m: uint64) { to_integer(m) == integer::power_of_two(j) - 1 implies to_integer(x & m) + integer::power_of_two(j) * integer::uint64_shift_down(x, j) == to_integer(x) and to_integer(x & m) <= integer::power_of_two(j) - 1 } }, x / 2u64, m / 2u64);
            apply(integer::uint64_and_low_mask_bit(k, j, x, m));
        } } }
    }
}
```

**Proved:** by instantiating the hypothesis at the halved operands and applying `integer::uint64_and_low_mask_bit`.

**Verified use:** [`a_low_bit_mask_keeps_a_small_value_and_reduces_any_value.md`](https://github.com/clicklang/click/blob/master/mdtests/a_low_bit_mask_keeps_a_small_value_and_reduces_any_value.md).

### `integer::uint64_and_low_mask_base`

```click
theorem uint64_and_low_mask_base(k: int32, x: uint64, m: uint64) {
    requires k <= 0;
    requires to_integer(m) == integer::power_of_two(k) - 1;
    ensures to_integer(x & m) + integer::power_of_two(k) * integer::uint64_shift_down(x, k) == to_integer(x) and to_integer(x & m) <= integer::power_of_two(k) - 1 by {
        reveal(integer::power_of_two(k));
        reveal(integer::uint64_shift_down(x, k));
        have m == 0u64 by { close(); }
        apply(integer::uint64_and_zero(x));
        close();
    }
}
```

**Proved:** a zero-width mask is `0`, by `integer::uint64_and_zero`.

**Verified use:** [`a_low_bit_mask_keeps_a_small_value_and_reduces_any_value.md`](https://github.com/clicklang/click/blob/master/mdtests/a_low_bit_mask_keeps_a_small_value_and_reduces_any_value.md).

### `integer::uint64_and_low_mask_split`

```click
theorem uint64_and_low_mask_split(k: int32) {
    requires k >= 0;
    ensures forall (x: uint64) { forall (m: uint64) { to_integer(m) == integer::power_of_two(k) - 1 implies to_integer(x & m) + integer::power_of_two(k) * integer::uint64_shift_down(x, k) == to_integer(x) and to_integer(x & m) <= integer::power_of_two(k) - 1 } } by {
        let ih = induct(k);
        if k <= 0 {
            intro(x) { intro(m) { intro() {
                apply(integer::uint64_and_low_mask_base(k, x, m));
            } } }
        } else {
            have 0 < k by { close(); }
            apply(integer::int32_sub_one_nonneg_of_pos(k));
            apply(integer::int32_sub_one_lt_of_pos(k));
            apply(ih(k - 1));
            apply(integer::uint64_and_low_mask_step(k, k - 1));
            close();
        }
    }
}
```

**Proved:** by induction on `k` from the base and step theorems. It splits `x` into its low `k` bits, `x & m`, and `uint64_shift_down(x, k)`.

**Verified use:** [`a_low_bit_mask_keeps_a_small_value_and_reduces_any_value.md`](https://github.com/clicklang/click/blob/master/mdtests/a_low_bit_mask_keeps_a_small_value_and_reduces_any_value.md).

### `integer::uint64_and_low_mask`

```click
theorem uint64_and_low_mask(x: uint64, m: uint64, k: int32) {
    requires k >= 0;
    requires to_integer(m) == integer::power_of_two(k) - 1;
    ensures 1 <= integer::power_of_two(k) and to_integer(x & m) == truncating_remainder(to_integer(x), integer::power_of_two(k)) by {
        apply(integer::power_of_two_positive(k));
        apply(integer::uint64_and_low_mask_split(k));
        instantiate(forall (x: uint64) { forall (m: uint64) { to_integer(m) == integer::power_of_two(k) - 1 implies to_integer(x & m) + integer::power_of_two(k) * integer::uint64_shift_down(x, k) == to_integer(x) and to_integer(x & m) <= integer::power_of_two(k) - 1 } }, x, m);
        have to_integer(x) == integer::uint64_shift_down(x, k) * integer::power_of_two(k) + to_integer(x & m) by { close(); }
        apply(integer::nonnegative_remainder_from_reconstruction(to_integer(x), integer::power_of_two(k), integer::uint64_shift_down(x, k), to_integer(x & m)));
        close();
    }
}
```

**Proved:** from `integer::uint64_and_low_mask_split` and `integer::nonnegative_remainder_from_reconstruction`. `x & m` is `x` mod 2^k when `m` is 2^k - 1.

**Verified use:** [`a_low_bit_mask_keeps_a_small_value_and_reduces_any_value.md`](https://github.com/clicklang/click/blob/master/mdtests/a_low_bit_mask_keeps_a_small_value_and_reduces_any_value.md).

### `integer::uint64_and_low_mask_keep`

```click
theorem uint64_and_low_mask_keep(x: uint64, m: uint64, k: int32) {
    requires k >= 0;
    requires to_integer(m) == integer::power_of_two(k) - 1;
    requires to_integer(x) < integer::power_of_two(k);
    ensures (x & m) == x by {
        apply(integer::uint64_and_low_mask(x, m, k));
        have to_integer(x) == 0 * integer::power_of_two(k) + to_integer(x) by { close(); }
        apply(integer::nonnegative_remainder_from_reconstruction(to_integer(x), integer::power_of_two(k), 0, to_integer(x)));
        have to_integer(x & m) == to_integer(x) by { close(); }
        close();
    }
}
```

**Proved:** from `integer::uint64_and_low_mask`. A value below 2^k is unchanged by the mask 2^k - 1.

**Verified use:** [`a_low_bit_mask_keeps_a_small_value_and_reduces_any_value.md`](https://github.com/clicklang/click/blob/master/mdtests/a_low_bit_mask_keeps_a_small_value_and_reduces_any_value.md).

These declarations define `|` bit by bit and derive from that definition, by induction on `k`, that `|` adds a value below 2^k to a multiple of 2^k.

### `integer::uint64_or_bits`

```click
axiom uint64_or_bits(a: uint64, b: uint64) {
    ensures to_integer(a | b) == 2 * to_integer((a / 2u64) | (b / 2u64)) + to_integer(a % 2u64) + to_integer(b % 2u64) - to_integer(a % 2u64) * to_integer(b % 2u64);
}
```

**Axiom:** trusted, not proved. It defines `|` bit by bit: the low bit of `a | b` is `p + q - p * q` for the operands' low bits `p` and `q`, and the remaining bits are the `|` of the halved operands. The modular oracle in [`address_words.rs`](https://github.com/clicklang/click/blob/master/src/surface/proof/smart_closures/address_words.rs) checks it with the other word laws.

**Verified use:** [`an_or_of_a_multiple_and_a_smaller_value_is_their_sum.md`](https://github.com/clicklang/click/blob/master/mdtests/an_or_of_a_multiple_and_a_smaller_value_is_their_sum.md).

### `integer::uint64_or_low_bits_bit`

```click
theorem uint64_or_low_bits_bit(k: int32, j: int32, x: uint64, y: uint64, q: Integer) {
    requires j >= 0;
    requires j == k - 1;
    requires k >= 1;
    requires to_integer(y) <= integer::power_of_two(k) - 1;
    requires to_integer(x) == integer::power_of_two(k) * q;
    requires to_integer(y / 2u64) <= integer::power_of_two(j) - 1 and to_integer(x / 2u64) == integer::power_of_two(j) * q implies to_integer((x / 2u64) | (y / 2u64)) == to_integer(x / 2u64) + to_integer(y / 2u64);
    ensures to_integer(x | y) == to_integer(x) + to_integer(y) by {
        have not (k <= 0) by { close(); }
        have k - 1 == j by { close(); }
        have integer::power_of_two(k - 1) == integer::power_of_two(j) by { close(); }
        reveal(integer::power_of_two(k));
        have integer::power_of_two(k) == 2 * integer::power_of_two(j) by { close(); }
        apply(integer::power_of_two_positive(j));
        have integer::power_of_two(k) * q == (2 * integer::power_of_two(j)) * q by {
            rewrite(integer::power_of_two(k), 2 * integer::power_of_two(j));
        }
        have (2 * integer::power_of_two(j)) * q == (integer::power_of_two(j) * q) * 2 + 0 by { close(); }
        have to_integer(x) == (integer::power_of_two(j) * q) * 2 + 0 by { close(); }
        apply(integer::nonnegative_remainder_from_reconstruction(to_integer(x), 2, integer::power_of_two(j) * q, 0));
        apply(integer::nonnegative_quotient_from_remainder(to_integer(x), 2, integer::power_of_two(j) * q, 0));
        apply(integer::uint64_remainder_to_integer(x, 2u64));
        apply(integer::uint64_divide_to_integer(x, 2u64));
        have to_integer(x % 2u64) == 0 by { close(); }
        have to_integer(x / 2u64) == integer::power_of_two(j) * q by { close(); }
        apply(integer::uint64_remainder_to_integer(y, 2u64));
        apply(integer::uint64_divide_to_integer(y, 2u64));
        apply(integer::truncation_identity(to_integer(y), 2));
        have to_integer(y) == to_integer(y / 2u64) * 2 + to_integer(y % 2u64) by { close(); }
        // Halving y gives a value below the next smaller power of two.
        have to_integer(y / 2u64) <= integer::power_of_two(j) - 1 by {
            have 0 < integer::power_of_two(j) by { deduce(1 <= integer::power_of_two(j)); }
            have to_integer(y) < integer::power_of_two(j) * 2 by {
                deduce(to_integer(y) <= integer::power_of_two(k) - 1,
                    integer::power_of_two(k) == 2 * integer::power_of_two(j));
            }
            apply(integer::positive_divisor_quotient_strict_upper(to_integer(y), 2, integer::power_of_two(j)));
            apply(integer::le_sub_one_of_lt(truncating_quotient(to_integer(y), 2), integer::power_of_two(j)));
            rewrite(to_integer(y / 2u64), truncating_quotient(to_integer(y), 2));
        }
        have to_integer((x / 2u64) | (y / 2u64)) == to_integer(x / 2u64) + to_integer(y / 2u64) by { close(); }
        apply(integer::uint64_or_bits(x, y));
        have to_integer(x) == to_integer(x / 2u64) * 2 by { close(); }
        // The low bit of x is zero. Use the induction hypothesis for the high bits.
        rewrite(to_integer(x | y), 2 * to_integer((x / 2u64) | (y / 2u64)) + to_integer(x % 2u64)
            + to_integer(y % 2u64) - to_integer(x % 2u64) * to_integer(y % 2u64));
        rewrite(to_integer(x % 2u64), 0);
        rewrite(to_integer((x / 2u64) | (y / 2u64)), to_integer(x / 2u64) + to_integer(y / 2u64));
        rewrite(to_integer(x), to_integer(x / 2u64) * 2);
        rewrite(to_integer(y), to_integer(y / 2u64) * 2 + to_integer(y % 2u64));
        close();
    }
}
```

**Proved:** from `integer::uint64_or_bits` and the division laws; one element of the induction step.

**Verified use:** [`an_or_of_a_multiple_and_a_smaller_value_is_their_sum.md`](https://github.com/clicklang/click/blob/master/mdtests/an_or_of_a_multiple_and_a_smaller_value_is_their_sum.md).

### `integer::uint64_or_low_bits_step`

```click
theorem uint64_or_low_bits_step(k: int32, j: int32) {
    requires j >= 0;
    requires j == k - 1;
    requires k >= 1;
    requires forall (x: uint64) { forall (y: uint64) { forall (q: Integer) { to_integer(y) <= integer::power_of_two(j) - 1 and to_integer(x) == integer::power_of_two(j) * q implies to_integer(x | y) == to_integer(x) + to_integer(y) } } };
    ensures forall (x: uint64) { forall (y: uint64) { forall (q: Integer) { to_integer(y) <= integer::power_of_two(k) - 1 and to_integer(x) == integer::power_of_two(k) * q implies to_integer(x | y) == to_integer(x) + to_integer(y) } } } by {
        intro(x) { intro(y) { intro(q) { intro() {
            instantiate(forall (x: uint64) { forall (y: uint64) { forall (q: Integer) { to_integer(y) <= integer::power_of_two(j) - 1 and to_integer(x) == integer::power_of_two(j) * q implies to_integer(x | y) == to_integer(x) + to_integer(y) } } }, x / 2u64, y / 2u64, q);
            apply(integer::uint64_or_low_bits_bit(k, j, x, y, q));
        } } } }
    }
}
```

**Proved:** from `integer::uint64_or_low_bits_bit`, by instantiating the hypothesis at the halved operands.

**Verified use:** [`an_or_of_a_multiple_and_a_smaller_value_is_their_sum.md`](https://github.com/clicklang/click/blob/master/mdtests/an_or_of_a_multiple_and_a_smaller_value_is_their_sum.md).

### `integer::uint64_or_low_bits_base`

```click
theorem uint64_or_low_bits_base(k: int32, x: uint64, y: uint64) {
    requires k <= 0;
    requires to_integer(y) <= integer::power_of_two(k) - 1;
    ensures to_integer(x | y) == to_integer(x) + to_integer(y) by {
        reveal(integer::power_of_two(k));
        have integer::power_of_two(k) == 1 by { close(); }
        have to_integer(y) <= 0 by { close(); }
        have to_integer(y) == 0 by { close(); }
        have y == 0u64 by { close(); }
        apply(integer::uint64_or_zero(x));
        close();
    }
}
```

**Proved:** from `integer::uint64_or_zero`; at `k <= 0` the low operand is `0`.

**Verified use:** [`an_or_of_a_multiple_and_a_smaller_value_is_their_sum.md`](https://github.com/clicklang/click/blob/master/mdtests/an_or_of_a_multiple_and_a_smaller_value_is_their_sum.md).

### `integer::uint64_or_low_bits_split`

```click
theorem uint64_or_low_bits_split(k: int32) {
    requires k >= 0;
    ensures forall (x: uint64) { forall (y: uint64) { forall (q: Integer) { to_integer(y) <= integer::power_of_two(k) - 1 and to_integer(x) == integer::power_of_two(k) * q implies to_integer(x | y) == to_integer(x) + to_integer(y) } } } by {
        let ih = induct(k);
        if k <= 0 {
            intro(x) { intro(y) { intro(q) { intro() {
                apply(integer::uint64_or_low_bits_base(k, x, y));
            } } } }
        } else {
            have 0 < k by { close(); }
            apply(integer::int32_sub_one_nonneg_of_pos(k));
            apply(integer::int32_sub_one_lt_of_pos(k));
            apply(ih(k - 1));
            apply(integer::uint64_or_low_bits_step(k, k - 1));
            close();
        }
    }
}
```

**Proved:** by induction on `k` from `integer::uint64_or_low_bits_base` and `integer::uint64_or_low_bits_step`.

**Verified use:** [`an_or_of_a_multiple_and_a_smaller_value_is_their_sum.md`](https://github.com/clicklang/click/blob/master/mdtests/an_or_of_a_multiple_and_a_smaller_value_is_their_sum.md).

### `integer::uint64_or_low_bits`

```click
theorem uint64_or_low_bits(x: uint64, y: uint64, k: int32, q: Integer) {
    requires k >= 0;
    requires to_integer(y) < integer::power_of_two(k);
    requires to_integer(x) == integer::power_of_two(k) * q;
    ensures to_integer(x | y) == to_integer(x) + to_integer(y) by {
        apply(integer::uint64_or_low_bits_split(k));
        instantiate(forall (x: uint64) { forall (y: uint64) { forall (q: Integer) { to_integer(y) <= integer::power_of_two(k) - 1 and to_integer(x) == integer::power_of_two(k) * q implies to_integer(x | y) == to_integer(x) + to_integer(y) } } }, x, y, q);
        have to_integer(y) <= integer::power_of_two(k) - 1 by { close(); }
        have to_integer(y) <= integer::power_of_two(k) - 1 and to_integer(x) == integer::power_of_two(k) * q by { close(); }
        close();
    }
}
```

**Proved:** from `integer::uint64_or_low_bits_split`. `x | y` is `x + y` when `x` is a multiple of 2^k and `y` is below 2^k.

**Verified use:** [`an_or_of_a_multiple_and_a_smaller_value_is_their_sum.md`](https://github.com/clicklang/click/blob/master/mdtests/an_or_of_a_multiple_and_a_smaller_value_is_their_sum.md).

These declarations give `uint32` operands the `uint64` `|` and `&` laws and state C's unsigned shifts as multiplication and division by powers of two.

### `integer::uint32_or_widen`

```click
axiom uint32_or_widen(a: uint32, b: uint32) {
    ensures ((a | b) as uint64) == ((a as uint64) | (b as uint64));
}
```

**Axiom:** trusted, not proved. A `uint32` `|` is the `uint64` `|` of the zero-extended words, so the `uint64` bit laws apply to `uint32` operands.

**Verified use:** [`shifts_are_power_of_two_products_and_quotients.md`](https://github.com/clicklang/click/blob/master/mdtests/shifts_are_power_of_two_products_and_quotients.md).

### `integer::uint32_or_low_bits`

```click
theorem uint32_or_low_bits(x: uint32, y: uint32, k: int32, q: Integer) {
    requires k >= 0;
    requires to_integer(y) < integer::power_of_two(k);
    requires to_integer(x) == integer::power_of_two(k) * q;
    ensures to_integer(x | y) == to_integer(x) + to_integer(y) by {
        apply(integer::uint32_or_widen(x, y));
        apply(integer::uint64_or_low_bits(x as uint64, y as uint64, k, q));
        close();
    }
}
```

**Proved:** from `integer::uint32_or_widen` and `integer::uint64_or_low_bits`. `x | y` is `x + y` when `x` is a multiple of 2^k and `y` is below 2^k.

**Verified use:** [`shifts_are_power_of_two_products_and_quotients.md`](https://github.com/clicklang/click/blob/master/mdtests/shifts_are_power_of_two_products_and_quotients.md).

### `integer::uint32_and_widen`

```click
axiom uint32_and_widen(a: uint32, b: uint32) {
    ensures ((a & b) as uint64) == ((a as uint64) & (b as uint64));
}
```

**Axiom:** trusted, not proved. A `uint32` `&` is the `uint64` `&` of the zero-extended words, so the `uint64` bit laws apply to `uint32` operands.

**Verified use:** [`shifts_are_power_of_two_products_and_quotients.md`](https://github.com/clicklang/click/blob/master/mdtests/shifts_are_power_of_two_products_and_quotients.md).

### `integer::uint32_and_low_mask`

```click
theorem uint32_and_low_mask(x: uint32, m: uint32, k: int32) {
    requires k >= 0;
    requires to_integer(m) == integer::power_of_two(k) - 1;
    ensures 1 <= integer::power_of_two(k) and to_integer(x & m) == truncating_remainder(to_integer(x), integer::power_of_two(k)) by {
        apply(integer::uint32_and_widen(x, m));
        apply(integer::uint64_and_low_mask(x as uint64, m as uint64, k));
        close();
    }
}
```

**Proved:** from `integer::uint32_and_widen` and `integer::uint64_and_low_mask`. `x & m` is `x` modulo 2^k when `m` is 2^k - 1.

**Verified use:** [`shifts_are_power_of_two_products_and_quotients.md`](https://github.com/clicklang/click/blob/master/mdtests/shifts_are_power_of_two_products_and_quotients.md).

### `integer::uint32_shift_left_bits`

```click
axiom uint32_shift_left_bits(x: uint32, k: int32) {
    requires 0 <= k and k < 32;
    ensures to_integer(x << k) == truncating_remainder(to_integer(x) * integer::power_of_two(k), 4294967296);
}
```

**Axiom:** trusted, not proved. It restates C: `x << k` is x * 2^k reduced modulo 2^32. The shift oracle in [`address_words.rs`](https://github.com/clicklang/click/blob/master/src/surface/proof/smart_closures/address_words.rs) checks it against native shifts for every admitted count.

**Verified use:** [`shifts_are_power_of_two_products_and_quotients.md`](https://github.com/clicklang/click/blob/master/mdtests/shifts_are_power_of_two_products_and_quotients.md).

### `integer::uint32_shift_right_bits`

```click
axiom uint32_shift_right_bits(x: uint32, k: int32) {
    requires 0 <= k and k < 32;
    ensures 1 <= integer::power_of_two(k) and to_integer(x >> k) == truncating_quotient(to_integer(x), integer::power_of_two(k));
}
```

**Axiom:** trusted, not proved. It restates C: `x >> k` is the quotient x / 2^k. The shift oracle in [`address_words.rs`](https://github.com/clicklang/click/blob/master/src/surface/proof/smart_closures/address_words.rs) checks it against native shifts for every admitted count.

### `integer::uint64_shift_left_bits`

```click
axiom uint64_shift_left_bits(x: uint64, k: int32) {
    requires 0 <= k and k < 64;
    ensures to_integer(x << k) == truncating_remainder(to_integer(x) * integer::power_of_two(k), 18446744073709551616);
}
```

**Axiom:** trusted, not proved. It restates C: `x << k` is x * 2^k reduced modulo 2^64. The shift oracle in [`address_words.rs`](https://github.com/clicklang/click/blob/master/src/surface/proof/smart_closures/address_words.rs) checks it against native shifts for every admitted count.

### `integer::uint64_shift_right_bits`

```click
axiom uint64_shift_right_bits(x: uint64, k: int32) {
    requires 0 <= k and k < 64;
    ensures 1 <= integer::power_of_two(k) and to_integer(x >> k) == truncating_quotient(to_integer(x), integer::power_of_two(k));
}
```

**Axiom:** trusted, not proved. It restates C: `x >> k` is the quotient x / 2^k. The shift oracle in [`address_words.rs`](https://github.com/clicklang/click/blob/master/src/surface/proof/smart_closures/address_words.rs) checks it against native shifts for every admitted count.

**Verified use:** [`shifts_are_power_of_two_products_and_quotients.md`](https://github.com/clicklang/click/blob/master/mdtests/shifts_are_power_of_two_products_and_quotients.md).

### `integer::uint32_shift_left_exact`

```click
theorem uint32_shift_left_exact(x: uint32, k: int32) {
    requires 0 <= k and k < 32;
    requires to_integer(x) * integer::power_of_two(k) < 4294967296;
    ensures to_integer(x << k) == to_integer(x) * integer::power_of_two(k) by {
        apply(integer::uint32_shift_left_bits(x, k));
        apply(integer::power_of_two_positive(k));
        apply(integer::multiply_order_nonnegative(0, to_integer(x), integer::power_of_two(k)));
        apply(integer::nonnegative_remainder_from_reconstruction(to_integer(x) * integer::power_of_two(k), 4294967296, 0, to_integer(x) * integer::power_of_two(k)));
        close();
    }
}
```

**Proved:** from `integer::uint32_shift_left_bits`. When x * 2^k fits in 32 bits, `x << k` is exactly x * 2^k.

**Verified use:** [`shifts_are_power_of_two_products_and_quotients.md`](https://github.com/clicklang/click/blob/master/mdtests/shifts_are_power_of_two_products_and_quotients.md).

### `integer::uint64_shift_left_exact`

```click
theorem uint64_shift_left_exact(x: uint64, k: int32) {
    requires 0 <= k and k < 64;
    requires to_integer(x) * integer::power_of_two(k) < 18446744073709551616;
    ensures to_integer(x << k) == to_integer(x) * integer::power_of_two(k) by {
        apply(integer::uint64_shift_left_bits(x, k));
        apply(integer::power_of_two_positive(k));
        apply(integer::multiply_order_nonnegative(0, to_integer(x), integer::power_of_two(k)));
        apply(integer::nonnegative_remainder_from_reconstruction(to_integer(x) * integer::power_of_two(k), 18446744073709551616, 0, to_integer(x) * integer::power_of_two(k)));
        close();
    }
}
```

**Proved:** from `integer::uint64_shift_left_bits`. When x * 2^k fits in 64 bits, `x << k` is exactly x * 2^k.

### `integer::uint64_large_is_negative`

```click
theorem uint64_large_is_negative(d: uint64) {
    requires d > 9223372036854775807u64;
    ensures (d as int64) < 0i64 by { close(); }
}
```

**Proved:** automatically. A word above the signed maximum reads as a negative `int64`.

### `integer::uint64_nonnegative_signed_bound`

```click
theorem uint64_nonnegative_signed_bound(d: uint64) {
    requires 0i64 <= (d as int64);
    ensures d <= 9223372036854775807u64 by {
        if d <= 9223372036854775807u64 {
            close();
        } else {
            have d > 9223372036854775807u64 by { close(); }
            apply(integer::uint64_large_is_negative(d));
            have false by { deduce((d as int64) < 0i64, 0i64 <= (d as int64)); }
            close();
        }
    }
}
```

**Proved:** from `integer::uint64_large_is_negative`. A word whose signed reading is nonnegative is at most the signed maximum.

### `integer::uint64_signed_step`

```click
theorem uint64_signed_step(d: uint64, k: uint64) {
    requires k <= d;
    requires d <= 9223372036854775807u64;
    ensures to_integer(((d - k) as uint64) as int64) == to_integer(d as int64) - to_integer(k) by {
        have to_integer((d - k) as uint64) == to_integer(d) - to_integer(k) by { close(); }
        have to_integer(((d - k) as uint64) as int64) == to_integer((d - k) as uint64) by { close(); }
        have to_integer(d as int64) == to_integer(d) by { close(); }
        close();
    }
}
```

**Proved:** automatically. Subtracting `k <= d` from a word that fits `int64` subtracts `k` from its signed reading.

### `integer::uint64_subtract_sum`

```click
theorem uint64_subtract_sum(a: uint64, b: uint64, c: uint64, k: uint64) {
    requires c == ((b + k) as uint64);
    ensures ((a - c) as uint64) == ((((a - b) as uint64) - k) as uint64) by { close(); }
}
```

**Proved:** automatically. Subtracting `b + k` is subtracting `b` and then `k`, modulo 2^64.

### `integer::uint8_pointer_distance_after_step`

```click
theorem uint8_pointer_distance_after_step(p: uint8*, e: uint8*, k: uint64) {
    requires defined(e - p);
    requires defined(e - (p + k));
    requires to_integer(k) <= to_integer(e - p);
    ensures to_integer(e - (p + k)) == to_integer(e - p) - to_integer(k) by {
        apply(integer::uint8_pointer_add_address_uint64(p, k));
        apply(integer::uint64_nonnegative_signed_bound((address(e) - address(p)) as uint64));
        have to_integer(((address(e) - address(p)) as uint64) as int64)
            == to_integer((address(e) - address(p)) as uint64) by { close(); }
        apply(integer::uint64_signed_step((address(e) - address(p)) as uint64, k));
        apply(integer::uint64_subtract_sum(address(e), address(p), address(p + k), k));
        close();
    }
}
```

**Proved:** from `integer::uint64_signed_step` and `integer::uint64_subtract_sum`. Moving the lower pointer up by `k` bytes shortens the distance by `k`. Use it after `p += k` in a loop bounded by `e - p`.

## Floating-point order

[`library/float_order.click`](https://github.com/clicklang/click/blob/master/library/float_order.click) provides
axioms for IEEE comparisons, rounding and arithmetic bounds.
For transitivity, the two true premises exclude
NaN from every operand. Infinities and signed zeros obey the same laws.
Use these with an explicitly stated intermediate endpoint.

### `float_order::float32_le_le`

```click
axiom float32_le_le(a: float, b: float, c: float) {
    requires a <= b;
    requires b <= c;
    ensures a <= c;
}
```

### `float_order::float32_le_lt`

```click
axiom float32_le_lt(a: float, b: float, c: float) {
    requires a <= b;
    requires b < c;
    ensures a < c;
}
```

### `float_order::float32_lt_le`

```click
axiom float32_lt_le(a: float, b: float, c: float) {
    requires a < b;
    requires b <= c;
    ensures a < c;
}
```

### `float_order::float64_le_le`

```click
axiom float64_le_le(a: double, b: double, c: double) {
    requires a <= b;
    requires b <= c;
    ensures a <= c;
}
```

### `float_order::float64_le_lt`

```click
axiom float64_le_lt(a: double, b: double, c: double) {
    requires a <= b;
    requires b < c;
    ensures a < c;
}
```

### `float_order::float64_lt_le`

```click
axiom float64_lt_le(a: double, b: double, c: double) {
    requires a < b;
    requires b <= c;
    ensures a < c;
}
```

Rounded addition bounds take two ordered inputs and two finite endpoints. The
endpoint sum and the operand sum round at the precision of the law.

### `float_order::float32_add_lower`

```click
axiom float32_add_lower(x: float, y: float, a: float, b: float) {
    requires x >= a;
    requires y >= b;
    requires isfinite(a);
    requires isfinite(b);
    ensures x + y >= a + b;
}
```

### `float_order::float32_add_upper`

```click
axiom float32_add_upper(x: float, y: float, a: float, b: float) {
    requires x <= a;
    requires y <= b;
    requires isfinite(a);
    requires isfinite(b);
    ensures x + y <= a + b;
}
```

### `float_order::float64_add_lower`

```click
axiom float64_add_lower(x: double, y: double, a: double, b: double) {
    requires x >= a;
    requires y >= b;
    requires isfinite(a);
    requires isfinite(b);
    ensures x + y >= a + b;
}
```

### `float_order::float64_add_upper`

```click
axiom float64_add_upper(x: double, y: double, a: double, b: double) {
    requires x <= a;
    requires y <= b;
    requires isfinite(a);
    requires isfinite(b);
    ensures x + y <= a + b;
}
```

A finite positive factor preserves non-strict float32 bounds through rounded multiplication.

### `float_order::float32_scale_lower`

```click
axiom float32_scale_lower(factor: float, x: float, bound: float) {
    requires x >= bound;
    requires isfinite(factor);
    requires float32_from_bits(0) < factor;
    ensures factor * x >= factor * bound;
}
```

### `float_order::float32_scale_upper`

```click
axiom float32_scale_upper(factor: float, x: float, bound: float) {
    requires x <= bound;
    requires isfinite(factor);
    requires float32_from_bits(0) < factor;
    ensures factor * x <= factor * bound;
}
```

### `float_order::float32_scale_right_lower`

```click
axiom float32_scale_right_lower(factor: float, x: float, bound: float) {
    requires x >= bound;
    requires isfinite(factor);
    requires float32_from_bits(0) < factor;
    ensures x * factor >= bound * factor;
}
```

### `float_order::float32_scale_right_upper`

```click
axiom float32_scale_right_upper(factor: float, x: float, bound: float) {
    requires x <= bound;
    requires isfinite(factor);
    requires float32_from_bits(0) < factor;
    ensures x * factor <= bound * factor;
}
```

Rounded subtraction requires opposite bound directions for its two operands.
Both endpoints are finite, and each difference rounds at the stated precision.

### `float_order::float32_sub_lower`

```click
axiom float32_sub_lower(x: float, y: float, a: float, b: float) {
    requires x >= a;
    requires y <= b;
    requires isfinite(a);
    requires isfinite(b);
    ensures x - y >= a - b;
}
```

### `float_order::float32_sub_upper`

```click
axiom float32_sub_upper(x: float, y: float, a: float, b: float) {
    requires x <= a;
    requires y >= b;
    requires isfinite(a);
    requires isfinite(b);
    ensures x - y <= a - b;
}
```

### `float_order::float64_sub_lower`

```click
axiom float64_sub_lower(x: double, y: double, a: double, b: double) {
    requires x >= a;
    requires y <= b;
    requires isfinite(a);
    requires isfinite(b);
    ensures x - y >= a - b;
}
```

### `float_order::float64_sub_upper`

```click
axiom float64_sub_upper(x: double, y: double, a: double, b: double) {
    requires x <= a;
    requires y >= b;
    requires isfinite(a);
    requires isfinite(b);
    ensures x - y <= a - b;
}
```

### `float_order::float64_narrow_le`

Rounding from `double` to `float` preserves a true non-strict order.

```click
axiom float64_narrow_le(a: double, b: double) {
    requires a <= b;
    ensures (a as float) <= (b as float);
}
```

### `float_order::float64_narrow_lt`

Distinct double values can round to the same float. A strict input order
therefore gives an inclusive bound on the result.

```click
axiom float64_narrow_lt(a: double, b: double) {
    requires a < b;
    ensures (a as float) <= (b as float);
}
```

A true strict IEEE comparison also gives non-strict order.

### `float_order::float32_lt_to_le`

```click
axiom float32_lt_to_le(a: float, b: float) {
    requires a < b;
    ensures a <= b;
}
```

### `float_order::float64_lt_to_le`

```click
axiom float64_lt_to_le(a: double, b: double) {
    requires a < b;
    ensures a <= b;
}
```

Positive lower endpoints bound a rounded product from below. With two finite
operand intervals, any bound on all four rounded corners also bounds the product.

### `float_order::float32_positive_product_lower`

```click
axiom float32_positive_product_lower(x: float, y: float, a: float, b: float) {
    requires x >= a;
    requires y >= b;
    requires isfinite(a);
    requires isfinite(b);
    requires float32_from_bits(0) < a;
    requires float32_from_bits(0) < b;
    ensures x * y >= a * b;
}
```

### `float_order::float32_product_lower`

```click
axiom float32_product_lower(x: float, y: float, a: float, b: float, c: float, d: float, bound: float) {
    requires x >= a;
    requires y >= b;
    requires x <= c;
    requires y <= d;
    requires isfinite(a);
    requires isfinite(b);
    requires isfinite(c);
    requires isfinite(d);
    requires bound <= a * b;
    requires bound <= a * d;
    requires bound <= c * b;
    requires bound <= c * d;
    ensures x * y >= bound;
}
```

### `float_order::float32_product_upper`

```click
axiom float32_product_upper(x: float, y: float, a: float, b: float, c: float, d: float, bound: float) {
    requires x >= a;
    requires y >= b;
    requires x <= c;
    requires y <= d;
    requires isfinite(a);
    requires isfinite(b);
    requires isfinite(c);
    requires isfinite(d);
    requires a * b <= bound;
    requires a * d <= bound;
    requires c * b <= bound;
    requires c * d <= bound;
    ensures x * y <= bound;
}
```

### `float_order::float64_positive_product_lower`

```click
axiom float64_positive_product_lower(x: double, y: double, a: double, b: double) {
    requires x >= a;
    requires y >= b;
    requires isfinite(a);
    requires isfinite(b);
    requires float64_from_bits(0u64) < a;
    requires float64_from_bits(0u64) < b;
    ensures x * y >= a * b;
}
```

### `float_order::float64_product_lower`

```click
axiom float64_product_lower(x: double, y: double, a: double, b: double, c: double, d: double, bound: double) {
    requires x >= a;
    requires y >= b;
    requires x <= c;
    requires y <= d;
    requires isfinite(a);
    requires isfinite(b);
    requires isfinite(c);
    requires isfinite(d);
    requires bound <= a * b;
    requires bound <= a * d;
    requires bound <= c * b;
    requires bound <= c * d;
    ensures x * y >= bound;
}
```

### `float_order::float64_product_upper`

```click
axiom float64_product_upper(x: double, y: double, a: double, b: double, c: double, d: double, bound: double) {
    requires x >= a;
    requires y >= b;
    requires x <= c;
    requires y <= d;
    requires isfinite(a);
    requires isfinite(b);
    requires isfinite(c);
    requires isfinite(d);
    requires a * b <= bound;
    requires a * d <= bound;
    requires c * b <= bound;
    requires c * d <= bound;
    ensures x * y <= bound;
}
```

A positive finite numerator divided by an ordered positive divisor gives
a nonnegative result. Increasing the divisor weakens the upper bound,
including when the divisor is positive infinity.
For two finite operand ranges, the quotient bound uses all four
rounded endpoint combinations. The divisor range must stay on one side
of zero.

### `float_order::float32_reciprocal_lower`

```click
axiom float32_reciprocal_lower(n: float, y: float, b: float) {
    requires isfinite(n);
    requires float32_from_bits(0) < n;
    requires float32_from_bits(0) < b;
    requires b <= y;
    ensures n / y >= float32_from_bits(0);
}
```

### `float_order::float32_reciprocal_upper`

```click
axiom float32_reciprocal_upper(n: float, y: float, b: float) {
    requires isfinite(n);
    requires float32_from_bits(0) < n;
    requires float32_from_bits(0) < b;
    requires b <= y;
    ensures n / y <= n / b;
}
```

### `float_order::float32_quotient_lower`

```click
axiom float32_quotient_lower(x: float, y: float, a: float, b: float, c: float, d: float, bound: float) {
    requires x >= a;
    requires y >= b;
    requires x <= c;
    requires y <= d;
    requires isfinite(a);
    requires isfinite(b);
    requires isfinite(c);
    requires isfinite(d);
    requires float32_from_bits(0) < b or d < float32_from_bits(0);
    requires bound <= a / b;
    requires bound <= a / d;
    requires bound <= c / b;
    requires bound <= c / d;
    ensures x / y >= bound;
}
```

### `float_order::float32_quotient_upper`

```click
axiom float32_quotient_upper(x: float, y: float, a: float, b: float, c: float, d: float, bound: float) {
    requires x >= a;
    requires y >= b;
    requires x <= c;
    requires y <= d;
    requires isfinite(a);
    requires isfinite(b);
    requires isfinite(c);
    requires isfinite(d);
    requires float32_from_bits(0) < b or d < float32_from_bits(0);
    requires a / b <= bound;
    requires a / d <= bound;
    requires c / b <= bound;
    requires c / d <= bound;
    ensures x / y <= bound;
}
```

### `float_order::float64_reciprocal_lower`

```click
axiom float64_reciprocal_lower(n: double, y: double, b: double) {
    requires isfinite(n);
    requires float64_from_bits(0) < n;
    requires float64_from_bits(0) < b;
    requires b <= y;
    ensures n / y >= float64_from_bits(0);
}
```

### `float_order::float64_reciprocal_upper`

```click
axiom float64_reciprocal_upper(n: double, y: double, b: double) {
    requires isfinite(n);
    requires float64_from_bits(0) < n;
    requires float64_from_bits(0) < b;
    requires b <= y;
    ensures n / y <= n / b;
}
```

### `float_order::float64_quotient_lower`

```click
axiom float64_quotient_lower(x: double, y: double, a: double, b: double, c: double, d: double, bound: double) {
    requires x >= a;
    requires y >= b;
    requires x <= c;
    requires y <= d;
    requires isfinite(a);
    requires isfinite(b);
    requires isfinite(c);
    requires isfinite(d);
    requires float64_from_bits(0) < b or d < float64_from_bits(0);
    requires bound <= a / b;
    requires bound <= a / d;
    requires bound <= c / b;
    requires bound <= c / d;
    ensures x / y >= bound;
}
```

### `float_order::float64_quotient_upper`

```click
axiom float64_quotient_upper(x: double, y: double, a: double, b: double, c: double, d: double, bound: double) {
    requires x >= a;
    requires y >= b;
    requires x <= c;
    requires y <= d;
    requires isfinite(a);
    requires isfinite(b);
    requires isfinite(c);
    requires isfinite(d);
    requires float64_from_bits(0) < b or d < float64_from_bits(0);
    requires a / b <= bound;
    requires a / d <= bound;
    requires c / b <= bound;
    requires c / d <= bound;
    ensures x / y <= bound;
}
```

A finite numerator and a one-sided divisor bound give a reciprocal range
between zero and the rounded quotient at that endpoint. A strict positive
comparison against either signed zero supplies the least positive
representable bound.

### `float_order::float32_bounded_reciprocal_lower`

```click
axiom float32_bounded_reciprocal_lower(n: float, y: float, b: float, bound: float) {
    requires isfinite(n);
    requires (float32_from_bits(0) < b and b <= y) or (b < float32_from_bits(0) and y <= b);
    requires bound <= float32_from_bits(0);
    requires bound <= n / b;
    ensures n / y >= bound;
}
```

### `float_order::float32_bounded_reciprocal_upper`

```click
axiom float32_bounded_reciprocal_upper(n: float, y: float, b: float, bound: float) {
    requires isfinite(n);
    requires (float32_from_bits(0) < b and b <= y) or (b < float32_from_bits(0) and y <= b);
    requires float32_from_bits(0) <= bound;
    requires n / b <= bound;
    ensures n / y <= bound;
}
```

### `float_order::float32_strictly_positive_minimum`

```click
axiom float32_strictly_positive_minimum(z: float, y: float) {
    requires ieee_eq(z, float32_from_bits(0));
    requires z < y;
    ensures float32_from_bits(1) <= y;
}
```

### `float_order::float64_bounded_reciprocal_lower`

```click
axiom float64_bounded_reciprocal_lower(n: double, y: double, b: double, bound: double) {
    requires isfinite(n);
    requires (float64_from_bits(0u64) < b and b <= y) or (b < float64_from_bits(0u64) and y <= b);
    requires bound <= float64_from_bits(0u64);
    requires bound <= n / b;
    ensures n / y >= bound;
}
```

### `float_order::float64_bounded_reciprocal_upper`

```click
axiom float64_bounded_reciprocal_upper(n: double, y: double, b: double, bound: double) {
    requires isfinite(n);
    requires (float64_from_bits(0u64) < b and b <= y) or (b < float64_from_bits(0u64) and y <= b);
    requires float64_from_bits(0u64) <= bound;
    requires n / b <= bound;
    ensures n / y <= bound;
}
```

### `float_order::float64_strictly_positive_minimum`

```click
axiom float64_strictly_positive_minimum(z: double, y: double) {
    requires ieee_eq(z, float64_from_bits(0u64));
    requires z < y;
    ensures float64_from_bits(1u64) <= y;
}
```

Two finite endpoints bound all operand values to finite numbers. A square
is nonnegative and its upper bound is the larger rounded endpoint square.

### `float_order::float32_finite_between`

```click
axiom float32_finite_between(x: float, lo: float, hi: float) {
    requires x >= lo;
    requires x <= hi;
    requires isfinite(lo);
    requires isfinite(hi);
    ensures isfinite(x);
}
```

### `float_order::float32_square_interval`

```click
axiom float32_square_interval(x: float, lo: float, hi: float, upper: float) {
    requires x >= lo;
    requires x <= hi;
    requires isfinite(lo);
    requires isfinite(hi);
    requires lo * lo <= upper;
    requires hi * hi <= upper;
    ensures x * x >= float32_from_bits(0);
    ensures x * x <= upper;
}
```

### `float_order::float64_finite_between`

```click
axiom float64_finite_between(x: double, lo: double, hi: double) {
    requires x >= lo;
    requires x <= hi;
    requires isfinite(lo);
    requires isfinite(hi);
    ensures isfinite(x);
}
```

### `float_order::float64_square_interval`

```click
axiom float64_square_interval(x: double, lo: double, hi: double, upper: double) {
    requires x >= lo;
    requires x <= hi;
    requires isfinite(lo);
    requires isfinite(hi);
    requires lo * lo <= upper;
    requires hi * hi <= upper;
    ensures x * x >= float64_from_bits(0u64);
    ensures x * x <= upper;
}
```

### `float_order::int32_to_float32_le`

Rounding signed integers to float32 preserves non-strict order. Two distinct
integers may round to the same float32 value.

```click
axiom int32_to_float32_le(a: int32, b: int32) {
    requires to_integer(a) <= to_integer(b);
    ensures (a as float) <= (b as float);
}
```

### `float_order::int8_to_float32_le`

Conversion from `int8` to `float` preserves non-strict order.

```click
axiom int8_to_float32_le(a: int8, b: int8) {
    requires to_integer(a) <= to_integer(b);
    ensures (a as float) <= (b as float);
}
```

### `float_order::int8_to_float64_le`

Conversion from `int8` to `double` preserves non-strict order.

```click
axiom int8_to_float64_le(a: int8, b: int8) {
    requires to_integer(a) <= to_integer(b);
    ensures (a as double) <= (b as double);
}
```

### `float_order::uint8_to_float32_le`

Conversion from `uint8` to `float` preserves non-strict order.

```click
axiom uint8_to_float32_le(a: uint8, b: uint8) {
    requires to_integer(a) <= to_integer(b);
    ensures (a as float) <= (b as float);
}
```

### `float_order::uint8_to_float64_le`

Conversion from `uint8` to `double` preserves non-strict order.

```click
axiom uint8_to_float64_le(a: uint8, b: uint8) {
    requires to_integer(a) <= to_integer(b);
    ensures (a as double) <= (b as double);
}
```

### `float_order::int16_to_float32_le`

Conversion from `int16` to `float` preserves non-strict order.

```click
axiom int16_to_float32_le(a: int16, b: int16) {
    requires to_integer(a) <= to_integer(b);
    ensures (a as float) <= (b as float);
}
```

### `float_order::int16_to_float64_le`

Conversion from `int16` to `double` preserves non-strict order.

```click
axiom int16_to_float64_le(a: int16, b: int16) {
    requires to_integer(a) <= to_integer(b);
    ensures (a as double) <= (b as double);
}
```

### `float_order::uint16_to_float32_le`

Conversion from `uint16` to `float` preserves non-strict order.

```click
axiom uint16_to_float32_le(a: uint16, b: uint16) {
    requires to_integer(a) <= to_integer(b);
    ensures (a as float) <= (b as float);
}
```

### `float_order::uint16_to_float64_le`

Conversion from `uint16` to `double` preserves non-strict order.

```click
axiom uint16_to_float64_le(a: uint16, b: uint16) {
    requires to_integer(a) <= to_integer(b);
    ensures (a as double) <= (b as double);
}
```

### `float_order::int32_to_float64_le`

Conversion from `int32` to `double` preserves non-strict order.

```click
axiom int32_to_float64_le(a: int32, b: int32) {
    requires to_integer(a) <= to_integer(b);
    ensures (a as double) <= (b as double);
}
```

### `float_order::uint32_to_float32_le`

Conversion from `uint32` to `float` preserves non-strict order.

```click
axiom uint32_to_float32_le(a: uint32, b: uint32) {
    requires to_integer(a) <= to_integer(b);
    ensures (a as float) <= (b as float);
}
```

### `float_order::uint32_to_float64_le`

Conversion from `uint32` to `double` preserves non-strict order.

```click
axiom uint32_to_float64_le(a: uint32, b: uint32) {
    requires to_integer(a) <= to_integer(b);
    ensures (a as double) <= (b as double);
}
```

### `float_order::int64_to_float32_le`

Conversion from `int64` to `float` preserves non-strict order.

```click
axiom int64_to_float32_le(a: int64, b: int64) {
    requires to_integer(a) <= to_integer(b);
    ensures (a as float) <= (b as float);
}
```

### `float_order::int64_to_float64_le`

Conversion from `int64` to `double` preserves non-strict order.

```click
axiom int64_to_float64_le(a: int64, b: int64) {
    requires to_integer(a) <= to_integer(b);
    ensures (a as double) <= (b as double);
}
```

### `float_order::uint64_to_float32_le`

Conversion from `uint64` to `float` preserves non-strict order.

```click
axiom uint64_to_float32_le(a: uint64, b: uint64) {
    requires to_integer(a) <= to_integer(b);
    ensures (a as float) <= (b as float);
}
```

### `float_order::uint64_to_float64_le`

Conversion from `uint64` to `double` preserves non-strict order.

```click
axiom uint64_to_float64_le(a: uint64, b: uint64) {
    requires to_integer(a) <= to_integer(b);
    ensures (a as double) <= (b as double);
}
```

### `float_order::float32_divide_positive_lower`

Rounded division by a finite positive divisor preserves non-strict order.

```click
axiom float32_divide_positive_lower(divisor: float, x: float, bound: float) {
    requires x >= bound;
    requires isfinite(divisor);
    requires float32_from_bits(0) < divisor;
    ensures x / divisor >= bound / divisor;
}
```

### `float_order::float32_divide_positive_upper`

```click
axiom float32_divide_positive_upper(divisor: float, x: float, bound: float) {
    requires x <= bound;
    requires isfinite(divisor);
    requires float32_from_bits(0) < divisor;
    ensures x / divisor <= bound / divisor;
}
```

### `float_order::float32_divide_negative_lower`

Rounded division by a finite negative divisor reverses non-strict order.

```click
axiom float32_divide_negative_lower(divisor: float, x: float, bound: float) {
    requires x <= bound;
    requires isfinite(divisor);
    requires divisor < float32_from_bits(0);
    ensures x / divisor >= bound / divisor;
}
```

### `float_order::float32_divide_negative_upper`

```click
axiom float32_divide_negative_upper(divisor: float, x: float, bound: float) {
    requires x >= bound;
    requires isfinite(divisor);
    requires divisor < float32_from_bits(0);
    ensures x / divisor <= bound / divisor;
}
```

### `float_order::float64_divide_positive_lower`

```click
axiom float64_divide_positive_lower(divisor: double, x: double, bound: double) {
    requires x >= bound;
    requires isfinite(divisor);
    requires float64_from_bits(0u64) < divisor;
    ensures x / divisor >= bound / divisor;
}
```

### `float_order::float64_divide_positive_upper`

```click
axiom float64_divide_positive_upper(divisor: double, x: double, bound: double) {
    requires x <= bound;
    requires isfinite(divisor);
    requires float64_from_bits(0u64) < divisor;
    ensures x / divisor <= bound / divisor;
}
```

### `float_order::float64_divide_negative_lower`

```click
axiom float64_divide_negative_lower(divisor: double, x: double, bound: double) {
    requires x <= bound;
    requires isfinite(divisor);
    requires divisor < float64_from_bits(0u64);
    ensures x / divisor >= bound / divisor;
}
```

### `float_order::float64_divide_negative_upper`

```click
axiom float64_divide_negative_upper(divisor: double, x: double, bound: double) {
    requires x >= bound;
    requires isfinite(divisor);
    requires divisor < float64_from_bits(0u64);
    ensures x / divisor <= bound / divisor;
}
```

### `float_order::float32_scale_negative_lower`

```click
axiom float32_scale_negative_lower(factor: float, x: float, bound: float) {
    requires x <= bound;
    requires isfinite(factor);
    requires factor < float32_from_bits(0);
    ensures factor * x >= factor * bound;
}
```

### `float_order::float32_scale_negative_upper`

```click
axiom float32_scale_negative_upper(factor: float, x: float, bound: float) {
    requires x >= bound;
    requires isfinite(factor);
    requires factor < float32_from_bits(0);
    ensures factor * x <= factor * bound;
}
```

### `float_order::float32_scale_negative_right_lower`

```click
axiom float32_scale_negative_right_lower(factor: float, x: float, bound: float) {
    requires x <= bound;
    requires isfinite(factor);
    requires factor < float32_from_bits(0);
    ensures x * factor >= bound * factor;
}
```

### `float_order::float32_scale_negative_right_upper`

```click
axiom float32_scale_negative_right_upper(factor: float, x: float, bound: float) {
    requires x >= bound;
    requires isfinite(factor);
    requires factor < float32_from_bits(0);
    ensures x * factor <= bound * factor;
}
```

### `float_order::float64_scale_lower`

```click
axiom float64_scale_lower(factor: double, x: double, bound: double) {
    requires x >= bound;
    requires isfinite(factor);
    requires float64_from_bits(0u64) < factor;
    ensures factor * x >= factor * bound;
}
```

### `float_order::float64_scale_upper`

```click
axiom float64_scale_upper(factor: double, x: double, bound: double) {
    requires x <= bound;
    requires isfinite(factor);
    requires float64_from_bits(0u64) < factor;
    ensures factor * x <= factor * bound;
}
```

### `float_order::float64_scale_right_lower`

```click
axiom float64_scale_right_lower(factor: double, x: double, bound: double) {
    requires x >= bound;
    requires isfinite(factor);
    requires float64_from_bits(0u64) < factor;
    ensures x * factor >= bound * factor;
}
```

### `float_order::float64_scale_right_upper`

```click
axiom float64_scale_right_upper(factor: double, x: double, bound: double) {
    requires x <= bound;
    requires isfinite(factor);
    requires float64_from_bits(0u64) < factor;
    ensures x * factor <= bound * factor;
}
```

### `float_order::float64_scale_negative_lower`

```click
axiom float64_scale_negative_lower(factor: double, x: double, bound: double) {
    requires x <= bound;
    requires isfinite(factor);
    requires factor < float64_from_bits(0u64);
    ensures factor * x >= factor * bound;
}
```

### `float_order::float64_scale_negative_upper`

```click
axiom float64_scale_negative_upper(factor: double, x: double, bound: double) {
    requires x >= bound;
    requires isfinite(factor);
    requires factor < float64_from_bits(0u64);
    ensures factor * x <= factor * bound;
}
```

### `float_order::float64_scale_negative_right_lower`

```click
axiom float64_scale_negative_right_lower(factor: double, x: double, bound: double) {
    requires x <= bound;
    requires isfinite(factor);
    requires factor < float64_from_bits(0u64);
    ensures x * factor >= bound * factor;
}
```

### `float_order::float64_scale_negative_right_upper`

```click
axiom float64_scale_negative_right_upper(factor: double, x: double, bound: double) {
    requires x >= bound;
    requires isfinite(factor);
    requires factor < float64_from_bits(0u64);
    ensures x * factor <= bound * factor;
}
```

### `float_order::float32_add_finite_monotone`

```click
axiom float32_add_finite_monotone(c: float, a: float, b: float) {
    requires a <= b;
    requires isfinite(c);
    ensures a + c <= b + c and c + a <= c + b;
}
```

### `float_order::float64_add_finite_monotone`

```click
axiom float64_add_finite_monotone(c: double, a: double, b: double) {
    requires a <= b;
    requires isfinite(c);
    ensures a + c <= b + c and c + a <= c + b;
}
```

### `float_order::float32_subtract_finite_monotone`

```click
axiom float32_subtract_finite_monotone(c: float, a: float, b: float) {
    requires a <= b;
    requires isfinite(c);
    ensures a - c <= b - c and c - b <= c - a;
}
```

### `float_order::float64_subtract_finite_monotone`

```click
axiom float64_subtract_finite_monotone(c: double, a: double, b: double) {
    requires a <= b;
    requires isfinite(c);
    ensures a - c <= b - c and c - b <= c - a;
}
```

## Namespace and extension rules

Library functions, predicates and theorems have qualified names, such as
`click::integer::multiply_add`, so a user declaration may share a library
declaration's bare name; the file then writes the library's by its path. A
selective import of a name the file also declares is refused. Library types,
constructors and resources keep bare names, which a user definition can't
redefine. A C function contract can have the same name as a library pure
function when no user Click definition creates a conflict.

To add a public symbol:

1. Add its declaration to the `library/` module for its topic.
2. Add a focused mdtest that uses it from an ordinary sidecar.
3. Add its semantic entry here; the inventory and exact-declaration checks fail
   until this page agrees with the source.
4. Add general prover or kernel support only when the definition exposes a
   reusable reasoning gap. Don't hard-code a domain-specific library name into
   the kernel merely because it is useful.
