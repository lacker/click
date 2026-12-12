# Creating a member identifies missing fields at the create tactic

```c filename=fresh.c
int32 run() { int32 pool = 0; return 0; }
```

```click
authorized resource ticket(pool: int32*) { field serial: int32; }
verifying "fresh.c";
int32 run() { ensures result == 0; } by {
    step(); step();
    create(authority(ticket(&pool)));
    let first = create(ticket(&pool), {});
}
```

```expect
fail: create must explicitly supply every resource field
```
