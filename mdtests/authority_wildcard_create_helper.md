# A helper creates one member in an existing wildcard population

The caller retains two other members. Helper entry has an arbitrary total,
and the produced member increases it by one.

```c filename=wildcard_create_helper.c
void issue(int32* pool, int32* member) {}
void lifecycle() {
    int32 pool = 0;
    int32 first = 0;
    int32 second = 0;
    int32 third = 0;
    issue(&pool, &third);
}
```

```click
authorized resource slot(pool: int32*, member: int32*) {}
verifying "wildcard_create_helper.c";
void issue(int32* pool, int32* member) {
    owns authority(slot(pool, _));
    requires defined(count(slot(pool, _)) + 1);
    produces slot(pool, member);
    ensures count(slot(pool, _)) == old(count(slot(pool, _))) + 1;
} by {
    create(slot(pool, member));
}
void lifecycle() { ensures 1 == 1; } by {
    step(); step(); step(); step(); step(); step(); step(); step();
    create(authority(slot(&pool, _)));
    create(slot(&pool, &first));
    create(slot(&pool, &second));
    step();
    have count(slot(&pool, _)) == 3;
    destroy(slot(&pool, &first));
    destroy(slot(&pool, &second));
    destroy(slot(&pool, &third));
    destroy(authority(slot(&pool, _)));
}
```

```expect
pass
```
