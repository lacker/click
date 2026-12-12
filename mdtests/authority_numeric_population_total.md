# Numeric population births retain their exact total

The original C is retained. This sidecar selects the numeric caller, which
births three and four members under authority and proves the original total.
The symbolic overflow caller is covered by its original negative fixture.

```c filename=a_population_count_is_not_a_wrapped_total.c
void mint_n(int32* o, int32 n) {
}

void wraps_its_population(int32* o, int32 k) {
    mint_n(o, k);
    mint_n(o, k);
}

void counts_a_total_it_can_state(int32* o) {
    mint_n(o, 3);
    mint_n(o, 4);
}
```

```click
authorized resource tok(o: int32*) {
}

verifying "a_population_count_is_not_a_wrapped_total.c";

void mint_n(int32* o, int32 n) {
    owns authority(tok(o));
    requires 0 < n;
    requires defined(count(tok(o)) + n);
    produces n of tok(o);
    ensures count(tok(o)) == old(count(tok(o))) + n;
} by {
    create(n of tok(o));
}

void counts_a_total_it_can_state(int32* o) {
    owns authority(tok(o));
    requires count(tok(o)) == 0;
    produces 3 of tok(o);
    produces 4 of tok(o);

    ensures count(tok(o)) == 7;
}
```

```expect
pass
```
