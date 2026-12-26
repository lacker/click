# A projected type captures the input argument before the parameter changes

The replacement owns the cell originally named by `p`. Its field comes from
the store, even though the last statement changes the pointer.

```c filename=projected_argument.c
void clear(int *p, int *q) { *p = 0; p = q; }
```

```click
verifying "projected_argument.c";

resource cell(p: int32*) {
    field n: int32;
    owns *p;
    fact *p == n;
}

void clear(int32* p, int32* q) {
    requires p != q;
    consumes before: cell(p);
    produces after: type_of(before);
    ensures after.n == 0;
} by {
    unfold(before);
    step();
    let after = fold(cell(p), { n: 0 });
    step();
    step();
    close();
}
```

```expect
pass
```
