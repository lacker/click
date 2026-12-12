# Nested helpers preserve a three-argument member and wildcard total

```c filename=wildcard_helper_nested.c
void inspect(int32* pool, int32* member, int32 tag) {}
void forward(int32* pool, int32* member, int32 tag) {
    inspect(pool, member, tag);
}
void lifecycle() {
    int32 pool = 0;
    int32 first = 0;
    int32 second = 0;
    forward(&pool, &first, 10);
}
```

```click
authorized resource slot(pool: int32*, member: int32*, tag: int32) {}
verifying "wildcard_helper_nested.c";
void inspect(int32* pool, int32* member, int32 tag) {
    owns authority(slot(pool, _, _));
    owns slot(pool, member, tag);
    ensures count(slot(pool, _, _)) == old(count(slot(pool, _, _)));
}
void forward(int32* pool, int32* member, int32 tag) {
    owns authority(slot(pool, _, _));
    owns slot(pool, member, tag);
    ensures count(slot(pool, _, _)) == old(count(slot(pool, _, _)));
}
void lifecycle() { ensures 1 == 1; } by {
    step(); step(); step(); step(); step(); step();
    create(authority(slot(&pool, _, _)));
    create(slot(&pool, &first, 10));
    create(slot(&pool, &second, 20));
    step();
    have count(slot(&pool, _, _)) == 2;
    destroy(slot(&pool, &first, 10));
    destroy(slot(&pool, &second, 20));
    destroy(authority(slot(&pool, _, _)));
}
```

```expect
pass
```
