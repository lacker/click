# An implication invariant keeps its antecedent in an expanded maintain

The last two invariants are themselves implications. At the back edge each
member is its clause guarded by the clauses declared before it, and the guards
are right-nested implications as well. The bundle closure introduces only that
guard prefix, which it counts from the bundle's declared clauses, so the
member's own `i == 2 implies ...` is closed whole.

`click expand` on the `maintain` block writes one `have` per member as its
clause is written. It used to introduce the clause's antecedent too and wrote
`have to_integer(x) * 1000 < 1000000000`, which does not replay without the
antecedent.

```c filename=an_implication_invariant_keeps_its_antecedent_in_an_expanded_maintain.c
unsigned long f(unsigned long x) {
    int i = 0;
    while (x >= 1000 && i < 2) {
        x = x / 1000;
        i++;
    }
    return x;
}
```

```click
verifying "an_implication_invariant_keeps_its_antecedent_in_an_expanded_maintain.c";

uint64 f(uint64 x) {
    requires x < 1000000000u64;
    ensures result < 1000000000u64;
} by {
    step_until(loop(0).entry);
    loop {
        decreases x;
        invariant 0 <= i and i <= 2;
        invariant to_integer(x) < 1000000000;
        invariant i == 1 implies to_integer(x) * 1000 < 1000000000;
        invariant i == 2 implies to_integer(x) * 1000000 < 1000000000;
        initialize by close();
        maintain by {
            mark head;
            step_until(loop.back_edge);
            have i == 1 implies to_integer(x) * 1000 < 1000000000;
            have i == 2 implies to_integer(x) * 1000000 < 1000000000 by {
                intro() {
                    have at(head, i) == 1;
                    have to_integer(at(head, x)) * 1000 < 1000000000;
                    have to_integer(x) * 1000 <= to_integer(at(head, x));
                    have to_integer(x) * 1000000 < 1000000000 by { deduce(to_integer(at(head, x)) * 1000 < 1000000000, to_integer(x) * 1000 <= to_integer(at(head, x))); }
                    close();
                }
            }
        }
    }
    step_until(function.exit);
}
```

```expect
pass
```
