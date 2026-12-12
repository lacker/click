# A helper borrows a wildcard authority and one concrete member

The caller retains a second member. The helper returns both inputs and
preserves an arbitrary population total, rather than equating it to the
number of members it receives.

```c filename=wildcard_helper_borrow.c
void inspect(int32* pool, int32* member) {}
void lifecycle() {
    int32 pool = 0;
    int32 first = 0;
    int32 second = 0;
    inspect(&pool, &first);
}
```

```click
authorized resource slot(pool: int32*, member: int32*) {}
verifying "wildcard_helper_borrow.c";
void inspect(int32* pool, int32* member) {
    owns authority(slot(pool, _));
    owns slot(pool, member);
    ensures count(slot(pool, _)) == old(count(slot(pool, _)));
}
void lifecycle() { ensures 1 == 1; } by {
    step(); step(); step(); step(); step(); step();
    create(authority(slot(&pool, _)));
    create(slot(&pool, &first));
    create(slot(&pool, &second));
    step();
    have count(slot(&pool, _)) == 2;
    destroy(slot(&pool, &first));
    destroy(slot(&pool, &second));
    destroy(authority(slot(&pool, _)));
}
```

```expect
pass
```
