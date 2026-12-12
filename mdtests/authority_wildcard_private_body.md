# Each wildcard member owns a disjoint private memory body

Two slots occupy different cells of one backing allocation. Updating the first
preserves membership and the second cell's value.

```c filename=wildcard_private_body.c
int32 lifecycle() {
    int32 pool = 0;
    int32* p = malloc(8);
    if (p == 0) return 0;
    p[0] = 1;
    p[1] = 2;
    p[0] = 7;
    int32 result = p[0] + p[1];
    free(p);
    return result;
}
```

```click
authorized resource slot(pool: int32*, p: int32*) { owns p[0..1]; }
verifying "wildcard_private_body.c";
int32 lifecycle() { ensures result == 0 or result == 9; } by {
    step(); step(); step(); step();
    branch { true => { step_until(function.exit); close(); } false => {} }
    step(); step();
    create(authority(slot(&pool, _)));
    create(slot(&pool, p));
    create(slot(&pool, p + 1));
    have count(slot(&pool, _)) == 2;
    with(slot(&pool, p)) { step(); }
    have count(slot(&pool, _)) == 2;
    with(slot(&pool, p)) {
        with(slot(&pool, p + 1)) { step(); step(); }
    }
    destroy(slot(&pool, p));
    destroy(slot(&pool, p + 1));
    destroy(authority(slot(&pool, _)));
}
```

```expect
pass
```
