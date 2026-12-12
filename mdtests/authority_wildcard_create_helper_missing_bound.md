# Arbitrary entry totals require a checked count bound before creation

```c filename=wildcard_create_missing_bound.c
void issue(int32* pool, int32* member) {}
```

```click
authorized resource slot(pool: int32*, member: int32*) {}
verifying "wildcard_create_missing_bound.c";
void issue(int32* pool, int32* member) {
    owns authority(slot(pool, _));
    produces slot(pool, member);
} by {
    create(slot(pool, member));
}
```

```expect
fail: Requires defined(count(slot(pool, _)) + 1)
```
