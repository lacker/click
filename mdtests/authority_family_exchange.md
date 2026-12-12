# Checkout exchanges members of two authority-governed families

The caller keeps another capacity slot and another checked-out object. A
helper consumes one slot and packages supplied object ownership into a member.

```c filename=family_exchange.c
struct payload { int32 value; };
void checkout(int32* pool, struct payload* p) {}
int32 lifecycle(struct payload* first, struct payload* second) {
    int32 pool = 0;
    first->value = 1;
    second->value = 2;
    checkout(&pool, first);
    int32 result = first->value + second->value;
    return result;
}
```

```click
authorized resource capacity(pool: int32*) {}
authorized resource item(pool: int32*, p: struct payload*) { owns *p; }
verifying "family_exchange.c";
void checkout(int32* pool, struct payload* p) {
    owns authority(capacity(pool));
    owns authority(item(pool, _));
    consumes capacity(pool);
    consumes *p;
    requires defined(count(item(pool, _)) + 1);
    produces item(pool, p);
    ensures p->value == old(p->value);
    ensures count(capacity(pool)) == old(count(capacity(pool))) - 1;
    ensures count(item(pool, _)) == old(count(item(pool, _))) + 1;
} by {
    destroy(capacity(pool));
    create(item(pool, p));
}
int32 lifecycle(struct payload* first, struct payload* second) {
    owns *first;
    owns *second;
    ensures result == 3;
} by {
    step(); step(); step(); step();
    create(authority(capacity(&pool)));
    create(authority(item(&pool, _)));
    create(capacity(&pool));
    create(capacity(&pool));
    create(item(&pool, second));
    step();
    have count(capacity(&pool)) == 1;
    have count(item(&pool, _)) == 2;
    with(item(&pool, first)) { with(item(&pool, second)) { step(); step(); } }
    destroy(capacity(&pool));
    destroy(item(&pool, first));
    destroy(item(&pool, second));
    destroy(authority(capacity(&pool)));
    destroy(authority(item(&pool, _)));
}
```

```expect
pass
```
