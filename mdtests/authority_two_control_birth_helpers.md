# Return two independently initialized population controls

The initialization C is unchanged from the bounded-pool example. The small
forwarding caller consumes two storage controls and returns both initialized
controls plus one new slot for each. Each population keeps its own authority,
count, and custody checks. No authority is created in either helper.

```c filename=pool_init.c
struct pool {
    int32 checked_out;
    int32 capacity;
};

void pool_init(struct pool* pool, int32 capacity) {
    pool->checked_out = 0;
    pool->capacity = capacity;
}
```

```c filename=pair.c
struct pool { int32 checked_out; int32 capacity; };
void pool_init(struct pool* pool, int32 capacity);
void initialize_pair(struct pool* source, struct pool* destination) {
    pool_init(source, 1);
    pool_init(destination, 1);
}
```

```c filename=forward.c
struct pool { int32 checked_out; int32 capacity; };
void initialize_pair(struct pool* source, struct pool* destination);
void forward(struct pool* source, struct pool* destination) {
    initialize_pair(source, destination);
}
```

```click
authorized resource pool_slot(pool: struct pool*) {}
authorized resource pool_object(pool: struct pool*, object: int32*) {}
resource pool_storage(pool: struct pool*) {
    owns *pool;
    owns authority(pool_slot(pool));
    owns authority(pool_object(pool, _));
}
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
verifying "pool_init.c";
verifying "pair.c";
verifying "forward.c";
void pool_init(struct pool* pool, int32 capacity) {
    consumes pool_storage(pool);
    requires 0 <= capacity;
    requires to_integer(count(pool_slot(pool))) == 0;
    requires to_integer(count(pool_object(pool, _))) == 0;
    produces pool_control(pool);
    produces capacity of pool_slot(pool);
    ensures pool->capacity == capacity;
    ensures pool->checked_out == 0;
    ensures to_integer(count(pool_object(pool, _))) == 0;
    ensures valid_pool(pool, count(pool_object(pool, _)), count(pool_slot(pool)));
} by {
    unfold(pool_storage(pool));
    step(); step();
    create(capacity of pool_slot(pool));
    fold(pool_control(pool));
    step_until(function.exit); reveal(valid_pool(pool, count(pool_object(pool, _)), count(pool_slot(pool)))); close();
}
void initialize_pair(struct pool* source, struct pool* destination) {
    requires source != destination;
    consumes pool_storage(source);
    consumes pool_storage(destination);
    requires to_integer(count(pool_slot(source))) == 0;
    requires to_integer(count(pool_slot(destination))) == 0;
    requires to_integer(count(pool_object(source, _))) == 0;
    requires to_integer(count(pool_object(destination, _))) == 0;
    produces pool_control(source);
    produces pool_control(destination);
    produces pool_slot(source);
    produces pool_slot(destination);
    ensures source->capacity == 1;
    ensures destination->capacity == 1;
    ensures to_integer(count(pool_slot(source))) == 1;
    ensures to_integer(count(pool_slot(destination))) == 1;
} by {
    step();
    with(pool_control(source)) {
        have separate(memory(*source), memory(*destination)) by close();
        step();
    }
}
void forward(struct pool* source, struct pool* destination) {
    requires source != destination;
    consumes pool_storage(source);
    consumes pool_storage(destination);
    requires to_integer(count(pool_slot(source))) == 0;
    requires to_integer(count(pool_slot(destination))) == 0;
    requires to_integer(count(pool_object(source, _))) == 0;
    requires to_integer(count(pool_object(destination, _))) == 0;
    produces pool_control(source);
    produces pool_control(destination);
    produces pool_slot(source);
    produces pool_slot(destination);
    ensures source->capacity == 1;
    ensures destination->capacity == 1;
    ensures to_integer(count(pool_slot(source))) == 1;
    ensures to_integer(count(pool_slot(destination))) == 1;
}
```

```expect
pass
```
