# Exact facts cannot authorize a third spend of two batches

Two billion-member batches authorize two spends. A third spend has no
remaining custody, despite the exact fact pinning its symbolic quantity.

```c filename=exact_batches.c
void mint_n(int32* o, int32 n) {}
void spend_n(int32* o, int32 n) {}
void run(int32* o, int32 k) {
    mint_n(o, k);
    mint_n(o, k);
    spend_n(o, k);
    spend_n(o, k);
    spend_n(o, k);
}
```

```click
authorized resource tok(o: int32*) {}
verifying "exact_batches.c";
void mint_n(int32* o, int32 n) {
    owns authority(tok(o));
    requires 0 < n;
    requires defined(count(tok(o)) + n);
    produces n of tok(o);
    ensures count(tok(o)) == old(count(tok(o))) + n;
} by { create(n of tok(o)); }
void spend_n(int32* o, int32 n) {
    owns authority(tok(o));
    requires 0 < n;
    consumes n of tok(o);
    ensures count(tok(o)) == old(count(tok(o))) - n;
} by { destroy(n of tok(o)); }
void run(int32* o, int32 k) {
    owns authority(tok(o));
    requires count(tok(o)) == 0;
    requires k == 1000000000;
    produces k of tok(o);
    ensures count(tok(o)) == k;
}
```

```expect
fail: population call transfer refused: fewer members of the population are held than the transition moves
```
