# Two members cannot package the same owned memory

```c filename=wildcard_private_overlap.c
void lifecycle() {
    int32 pool = 0;
    int32* p = malloc(4);
    if (p == 0) return;
    free(p);
}
```

```click
authorized resource slot(pool: int32*, p: int32*, tag: int32) { owns p[0..1]; }
verifying "wildcard_private_overlap.c";
void lifecycle() { ensures 1 == 1; } by {
    step(); step(); step(); step();
    branch { true => { step_until(function.exit); close(); } false => {} }
    create(authority(slot(&pool, _, _)));
    create(slot(&pool, p, 1));
    create(slot(&pool, p, 2));
    destroy(slot(&pool, p, 1));
    destroy(authority(slot(&pool, _, _)));
    step_until(function.exit); close();
}
```

```expect
fail: Requires the private body of slot(p)
```
