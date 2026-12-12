# Opening a member does not discharge the obligation to restore its body

```c filename=restore.c
int32 update(int32* pool, int32* p) { p[0] = 7; return 7; }
```

```click
authorized resource slot(pool: int32*, p: int32*) { owns p[0..1]; }
verifying "restore.c";
int32 update(int32* pool, int32* p) {
    owns slot(pool, p);
    ensures result == 7;
} by { unfold(slot(pool, p)); step(); }
```

```expect
fail: an opened resource body must be restored with fold
```
