# Folding a named member requires an existing opening even with authority

```c filename=fresh.c
int32 run() { int32 pool = 0; return 0; }
```

```click
authorized resource ticket(pool: int32*) { field serial: int32; }
verifying "fresh.c";
int32 run() { ensures result == 0; } by {
    step(); step();
    create(authority(ticket(&pool)));
    let first = fold(ticket(&pool), { serial: 1 });
}
```

```expect
fail: use `create(...)` for a new member
```
