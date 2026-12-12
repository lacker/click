# Cleanup consumes a complete symbolic batch through an ordinary helper

This reduced single-population fixture checks call effects independently of
bounded-pool cleanup's additional empty population. The entry size is arbitrary.

```c filename=cleanup.c
struct pool { int32 capacity; };
void cleanup(struct pool* pool) { pool->capacity = 0; }
void forward(struct pool* pool) { cleanup(pool); }
void nested(struct pool* pool) { forward(pool); }
void empty(struct pool* pool) { cleanup(pool); }
```

```click
authorized resource slot(pool: struct pool*) {}
resource control(pool: struct pool*) {
    owns *pool;
    owns authority(slot(pool));
    fact 0 <= pool->capacity;
    fact to_integer(pool->capacity) == to_integer(count(slot(pool)));
}
verifying "cleanup.c";
void cleanup(struct pool* pool) {
    consumes control(pool);
    consumes pool->capacity of slot(pool);
    produces *pool;
    ensures pool->capacity == 0;
    ensures to_integer(count(slot(pool))) == 0;
} by {
    unfold(control(pool));
    destroy(pool->capacity of slot(pool));
    have to_integer(count(slot(pool))) == 0;
    step();
    destroy(authority(slot(pool)));
}
void forward(struct pool* pool) {
    consumes control(pool);
    consumes pool->capacity of slot(pool);
    produces *pool;
    ensures pool->capacity == 0;
    ensures to_integer(count(slot(pool))) == 0;
}
void nested(struct pool* pool) {
    consumes control(pool);
    consumes pool->capacity of slot(pool);
    produces *pool;
    ensures pool->capacity == 0;
    ensures to_integer(count(slot(pool))) == 0;
}
void empty(struct pool* pool) {
    consumes control(pool);
    consumes 0 of slot(pool);
    requires pool->capacity == 0;
    produces *pool;
    ensures pool->capacity == 0;
    ensures to_integer(count(slot(pool))) == 0;
}
```

```expect
pass
```
