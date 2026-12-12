# Named members block authority retirement

```c filename=field_family.c
int32 run() { int32 pool = 0; return 0; }
```

```click
authorized resource ticket(pool: int32*) { field serial: int32; }
verifying "field_family.c";
int32 run() { ensures result == 0; } by {
    step(); step();
    create(authority(ticket(&pool)));
    let first = create(ticket(&pool), { serial: 1 });
    destroy(authority(ticket(&pool)));
}
```

```expect
fail: members of the population are still outstanding, so its authority cannot be retired
```
