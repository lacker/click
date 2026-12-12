# A tactic's hand-back keeps the value it replaced

`bump` hands `m` back through `owns` with a new value. `m` keeps its
identity, but values are immutable: each application hides the value `m`
named before, and `shadowed(k, m)` still names it. No program point names
these values, since a tactic runs no C statement.

```c filename=shadowed_owns.c
void noop() { }
void user() {
    noop();
}
```

```click
import click::separation;
verifying "shadowed_owns.c";

resource account() {
    field total: Integer;
}

tactic make() {
    produces a: account();
    ensures a.total == 0;
} by {
    let a = fold(account(), { total: 0 });
}

tactic bump() {
    owns a: account();
    ensures a.total == old(a.total) + 1;
} by {
    unfold(a);
    let a = fold(account(), { total: old(a.total) + 1 });
}

void noop() {
    ensures 1 == 1;
}

void user() {
    produces m: account();
    ensures 1 == 1;
} by {
    let { a: m } = make();
    bump({ a: m });
    bump({ a: m });
    have m.total == shadowed(1, m).total + 1 by close();
    have shadowed(1, m).total == shadowed(2, m).total + 1 by close();
    have shadowed(2, m).total == 0 by close();
    apply(click::separation::contains_refl(shadowed(1, m)));
    have contains(shadowed(1, m), shadowed(1, m)) by close();
    step();
    step();
    close();
}
```

```expect
pass
```
