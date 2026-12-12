# Equal empty members retain their multiplicity

```c filename=exact_count_multiplicity.c
void lifecycle() { int32 pool = 0; }
```

```click
authorized resource slot(pool: int32*, key: int32) {}
verifying "exact_count_multiplicity.c";
void lifecycle() { ensures 1 == 1; } by {
    step(); step();
    create(authority(slot(&pool, _)));
    create(slot(&pool, 7));
    create(slot(&pool, 7));
    create(slot(&pool, 8));
    have count(slot(&pool, 7)) == 2;
    have count(slot(&pool, 8)) == 1;
    have count(slot(&pool, _)) == 3;
    destroy(slot(&pool, 7));
    have count(slot(&pool, 7)) == 1;
    have count(slot(&pool, 8)) == 1;
    destroy(slot(&pool, 7));
    destroy(slot(&pool, 8));
    destroy(authority(slot(&pool, _)));
    have count(slot(&pool, 7)) == 0;
}
```

```expect
pass
```
