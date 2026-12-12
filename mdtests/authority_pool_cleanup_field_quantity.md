# A field-valued cleanup quantity consumes a concrete owned batch

Cleanup is the unchanged bounded-pool implementation. The caller owns two
concrete slots while the helper requests its field-valued entry capacity.
Checked equality must let those spellings describe the same batch without
creating member rights.

```c filename=pool_destroy.c
struct pool {
    int32 checked_out;
    int32 capacity;
};

void pool_destroy(struct pool* pool) {
    pool->capacity = 0;
}
```

```c filename=payload.c
struct object { int32 value; };
```

```c filename=cleanup_helper.c
struct pool { int32 checked_out; int32 capacity; };
void pool_destroy(struct pool* pool);
void fixed(struct pool* pool) { pool_destroy(pool); }
```

```click
authorized resource pool_slot(pool: struct pool*) {}
authorized resource pool_object(pool: struct pool*, object: struct object*) { owns *object; }
resource pool_control(pool: struct pool*) {
    owns *pool;
    owns authority(pool_slot(pool));
    owns authority(pool_object(pool, _));
    fact 0 <= pool->checked_out;
    fact to_integer(pool->checked_out) == to_integer(count(pool_object(pool, _)));
    fact to_integer(pool->capacity) == to_integer(pool->checked_out + count(pool_slot(pool)));
}
predicate valid_pool(pool: struct pool*, objects: int32, slots: int32) {
    0 <= pool->checked_out and
    to_integer(pool->checked_out) == to_integer(objects) and
    to_integer(pool->capacity) == to_integer(pool->checked_out + slots)
}
verifying "pool_destroy.c";
verifying "payload.c";
verifying "cleanup_helper.c";
void pool_destroy(struct pool* pool) {
    consumes pool_control(pool);
    consumes pool->capacity of pool_slot(pool);
    requires pool->checked_out == 0;
    produces *pool;
    ensures pool->checked_out == 0;
    ensures pool->capacity == 0;
    ensures to_integer(count(pool_slot(pool))) == 0;
    ensures to_integer(count(pool_object(pool, _))) == 0;
    ensures valid_pool(pool, count(pool_object(pool, _)), count(pool_slot(pool)));
} by {
    unfold(pool_control(pool));
    have to_integer(count(pool_object(pool, _))) == 0;
    have to_integer(pool->capacity) == to_integer(count(pool_slot(pool)));
    destroy(pool->capacity of pool_slot(pool));
    have to_integer(count(pool_slot(pool))) == 0;
    step();
    destroy(authority(pool_slot(pool)));
    destroy(authority(pool_object(pool, _)));
    step_until(function.exit); reveal(valid_pool(pool, count(pool_object(pool, _)), count(pool_slot(pool)))); close();
}
void fixed(struct pool* pool) {
    consumes pool_control(pool);
    consumes 2 of pool_slot(pool);
    requires pool->checked_out == 0;
    requires pool->capacity == 2;
    produces *pool;
    ensures pool->checked_out == 0;
    ensures pool->capacity == 0;
    ensures to_integer(count(pool_slot(pool))) == 0;
    ensures to_integer(count(pool_object(pool, _))) == 0;
    ensures valid_pool(pool, count(pool_object(pool, _)), count(pool_slot(pool)));
} by {
    unfold(pool_control(pool));
    have to_integer(pool->capacity) == to_integer(count(pool_slot(pool)));
    have to_integer(count(pool_object(pool, _))) == 0;
    fold(pool_control(pool));
    step_until(function.exit); reveal(valid_pool(pool, count(pool_object(pool, _)), count(pool_slot(pool)))); close();
}

```

```expect
pass
```
