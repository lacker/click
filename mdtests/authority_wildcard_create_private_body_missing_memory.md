# Authority cannot supply a member's missing private memory at a helper call

```c filename=wildcard_create_private_body_missing_memory.c
void issue(int32* pool, int32* p) { p[0] = 7; }
void caller(int32* pool, int32* p) { issue(pool, p); }
```

```click
authorized resource slot(pool: int32*, p: int32*) { owns p[0..1]; }
verifying "wildcard_create_private_body_missing_memory.c";
void issue(int32* pool, int32* p) {
    owns authority(slot(pool, _));
    consumes p[0..1];
    requires defined(count(slot(pool, _)) + 1);
    produces slot(pool, p);
} by { step(); create(slot(pool, p)); }
void caller(int32* pool, int32* p) {
    owns authority(slot(pool, _));
    requires defined(count(slot(pool, _)) + 1);
    produces slot(pool, p);
}
```

```expect
fail: missing resource fact `owns p[0]`
```
