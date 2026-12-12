# A nested helper creates a three-argument member

```c filename=wildcard_create_nested.c
void issue(int32* pool, int32* member, int32 tag) {}
void forward(int32* pool, int32* member, int32 tag) { issue(pool, member, tag); }
void lifecycle() {
    int32 pool = 0;
    int32 first = 0;
    int32 second = 0;
    int32 third = 0;
    forward(&pool, &third, 30);
}
```

```click
authorized resource slot(pool: int32*, member: int32*, tag: int32) {}
verifying "wildcard_create_nested.c";
void issue(int32* pool, int32* member, int32 tag) {
    owns authority(slot(pool, _, _));
    requires defined(count(slot(pool, _, _)) + 1);
    produces slot(pool, member, tag);
    ensures count(slot(pool, _, _)) == old(count(slot(pool, _, _))) + 1;
} by { create(slot(pool, member, tag)); }
void forward(int32* pool, int32* member, int32 tag) {
    owns authority(slot(pool, _, _));
    requires defined(count(slot(pool, _, _)) + 1);
    produces slot(pool, member, tag);
    ensures count(slot(pool, _, _)) == old(count(slot(pool, _, _))) + 1;
}
void lifecycle() { ensures 1 == 1; } by {
    step(); step(); step(); step(); step(); step(); step(); step();
    create(authority(slot(&pool, _, _)));
    create(slot(&pool, &first, 10));
    create(slot(&pool, &second, 20));
    step();
    have count(slot(&pool, _, _)) == 3;
    destroy(slot(&pool, &first, 10));
    destroy(slot(&pool, &second, 20));
    destroy(slot(&pool, &third, 30));
    destroy(authority(slot(&pool, _, _)));
}
```

```expect
pass
```
