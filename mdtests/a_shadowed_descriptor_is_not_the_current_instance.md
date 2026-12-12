# A shadowed descriptor keeps its earlier value

Both versions have the same binder and resource family. Reflexivity on the
current instance cannot establish containment of the earlier one.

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
    apply(click::separation::contains_refl(m));
    have contains(m, shadowed(1, m)) by close();
    step();
    step();
    close();
}
```

```expect
fail: could not establish `contains(m, shadowed(1, m))`
```
