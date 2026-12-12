# Named member ownership cannot consume a member under a closed control

```c filename=field_family.c
int32 run() { int32 pool = 0; return 0; }
```

```click
authorized resource ticket(pool: int32*) { field serial: int32; }
resource control(pool: int32*) { owns authority(ticket(pool)); }
verifying "field_family.c";
int32 run() { ensures result == 0; } by {
    step(); step();
    create(authority(ticket(&pool)));
    let first = create(ticket(&pool), { serial: 1 });
    fold(control(&pool));
    destroy(first);
}
```

```expect
fail: Requires owns authority(ticket(...))
```
