# Authority cannot be retired while members remain.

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
    have count(slot(&pool, _)) == 0 by close();
    create(slot(&pool, &first));
    create(slot(&pool, &second));
    destroy(authority(slot(&pool, _)));
    destroy(slot(&pool, &first));
    have count(slot(&pool, _)) == 1 by close();
    destroy(slot(&pool, &second));
    have count(slot(&pool, _)) == 0 by close();
    destroy(authority(slot(&pool, _)));
}
```

```expect
fail: members of the population are still outstanding, so its authority cannot be retired
```
