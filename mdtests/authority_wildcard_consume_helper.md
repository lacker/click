# A helper consumes one concrete member under wildcard authority

The helper receives an arbitrary population total, not just its one member.
The caller retains two members and proves the count falls from three to two.

```c filename=wildcard_consume_helper.c
void release(int32* pool, int32* member) {}
void lifecycle() {
    int32 pool = 0;
    int32 first = 0;
    int32 second = 0;
    int32 third = 0;
    release(&pool, &third);
}
```

```click
authorized resource slot(pool: int32*, member: int32*) {}
verifying "wildcard_consume_helper.c";
void release(int32* pool, int32* member) {
    owns authority(slot(pool, _));
    consumes slot(pool, member);
    ensures count(slot(pool, _)) == old(count(slot(pool, _))) - 1;
} by {
    destroy(slot(pool, member));
}
void lifecycle() { ensures 1 == 1; } by {
    step(); step(); step(); step(); step(); step(); step(); step();
    create(authority(slot(&pool, _)));
    create(slot(&pool, &first));
    create(slot(&pool, &second));
    create(slot(&pool, &third));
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
