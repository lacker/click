# A preserving import keeps distinct identities with equal family arguments

```c filename=helper.c
void preserve(int32* pool) {}
int32 run() { int32 pool = 0; preserve(&pool); return 0; }
```

```click
authorized resource ticket(pool: int32*) { field serial: int32; }
verifying "helper.c";
void preserve(int32* pool) {
    owns authority(ticket(pool));
    owns left: ticket(pool);
    owns right: ticket(pool);
    ensures left.serial == old(left.serial);
    ensures right.serial == old(right.serial);
    ensures count(ticket(pool)) == old(count(ticket(pool)));
}
int32 run() { ensures result == 0; } by {
    step(); step();
    create(authority(ticket(&pool)));
    let first = create(ticket(&pool), { serial: 1 });
    let second = create(ticket(&pool), { serial: 2 });
    step(preserve, { left: first, right: second });
    have first.serial == 1;
    have second.serial == 2;
    have count(ticket(&pool)) == 2;
    destroy(first); destroy(second);
    destroy(authority(ticket(&pool)));
}
```

```expect
pass
```
