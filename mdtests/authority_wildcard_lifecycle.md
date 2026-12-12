# One authority governs the members of one pool

A field-free family has a concrete storage anchor and a wildcard member
argument. Creating and consuming two different members updates the same total;
empty retirement closes the population.

```c filename=wildcard_lifecycle.c
void lifecycle() {
    int32 pool = 0;
    int32 first = 0;
    int32 second = 0;
}
```

```click
authorized resource slot(pool: int32*, member: int32*) {}
verifying "wildcard_lifecycle.c";
void lifecycle() { ensures 1 == 1; } by {
    step(); step(); step(); step(); step(); step();
    create(authority(slot(&pool, _)));
    have count(slot(&pool, _)) == 0;
    create(slot(&pool, &first));
    create(slot(&pool, &second));
    have count(slot(&pool, _)) == 2;
    destroy(slot(&pool, &first));
    have count(slot(&pool, _)) == 1;
    destroy(slot(&pool, &second));
    have count(slot(&pool, _)) == 0;
    destroy(authority(slot(&pool, _)));
}
```

```expect
pass
```
