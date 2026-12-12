# Count two separately identified members with equal family arguments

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
    have count(ticket(&pool)) == 0;
    let first = create(ticket(&pool), { serial: 1 });
    let second = create(ticket(&pool), { serial: 2 });
    have count(ticket(&pool)) == 2;
    have first.serial == 1;
    have second.serial == 2;
    fold(control(&pool));
    unfold(control(&pool));
    have count(ticket(&pool)) == 2;
    destroy(first);
    have count(ticket(&pool)) == 1;
    have second.serial == 2;
    destroy(second);
    have count(ticket(&pool)) == 0;
    destroy(authority(ticket(&pool)));
}
```

```expect
pass
```
