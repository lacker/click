# Creating a named member requires authority even when authority is established later

```c filename=field_family.c
int32 run() { int32 pool = 0; return 0; }
```

```click
authorized resource ticket(pool: int32*) { field serial: int32; }
verifying "field_family.c";
int32 run() { ensures result == 0; } by {
    step(); step();
    let first = create(ticket(&pool), { serial: 1 });
    create(authority(ticket(&pool)));
}
```

```expect
fail: Requires owns authority(ticket(...))
```
