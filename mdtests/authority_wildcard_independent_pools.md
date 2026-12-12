# Independent pools keep independent aggregate totals

```c filename=independent_pools.c
void independent() {
    int32 left = 0;
    int32 right = 0;
    int32 member = 0;
}
```

```click
authorized resource slot(pool: int32*, member: int32*) {}
verifying "independent_pools.c";
void independent() { ensures 1 == 1; } by {
    step(); step(); step(); step(); step(); step();
    create(authority(slot(&left, _)));
    create(authority(slot(&right, _)));
    create(slot(&left, &member));
    create(slot(&right, &member));
    have count(slot(&left, _)) == 1;
    have count(slot(&right, _)) == 1;
    destroy(slot(&left, &member));
    have count(slot(&left, _)) == 0;
    have count(slot(&right, _)) == 1;
    destroy(authority(slot(&left, _)));
    destroy(slot(&right, &member));
    destroy(authority(slot(&right, _)));
}
```

```expect
pass
```
