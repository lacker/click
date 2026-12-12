# Pool control rejects wrong counter

```c filename=pool_control.c
struct pool { int32 checked_out; int32 capacity; };
struct payload { int32 value; };
void checkout(struct pool* pool, struct payload* p) {
    pool->checked_out = pool->checked_out + 2;
}
```

```click
authorized resource slot(pool: struct pool*) {}
authorized resource item(pool: struct pool*, p: struct payload*) { owns *p; }
resource control(pool: struct pool*) {
    owns *pool;
    owns authority(slot(pool));
    owns authority(item(pool, _));
    fact 0 <= pool->checked_out;
    fact pool->checked_out == count(item(pool, _));
    fact pool->capacity == pool->checked_out + count(slot(pool));
}
verifying "pool_control.c";
void checkout(struct pool* pool, struct payload* p) {
    owns control(pool);
    requires pool->checked_out < 2147483646;
    consumes slot(pool);
    consumes *p;
    produces item(pool, p);
    ensures count(slot(pool)) == old(count(slot(pool))) - 1;
    ensures count(item(pool, _)) == old(count(item(pool, _))) + 1;
    ensures to_integer(pool->checked_out) == to_integer(old(pool->checked_out) + 1);
    ensures pool->capacity == old(pool->capacity);
} by {
    with(control(pool)) {
        have 1 <= count(slot(pool)) by close();
        destroy(slot(pool));
        step();
        create(item(pool, p));
    }
}

```

```expect
fail: Requires to_integer(pool->checked_out) == to_integer(count(item(pool, _)))
```
