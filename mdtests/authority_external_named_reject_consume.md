# An external authority contract cannot spend a named occurrence

```c filename=helper.c
extern void preserve(int32* pool);
int32 run() { int32 pool = 0; preserve(&pool); return 0; }
```

```click
authorized resource ticket(pool: int32*) { field serial: int32; }
verifying "helper.c";
extern void preserve(int32* pool) {
    owns authority(ticket(pool));
    consumes member: ticket(pool);
    ensures count(ticket(pool)) == old(count(ticket(pool))) - 1;
}
int32 run() { ensures result == 0; } by {
    step(); step();
    create(authority(ticket(&pool)));
    let first = create(ticket(&pool), { serial: 1 });
    step(preserve, { member: first });
    have first.serial == 1 by close();
    have count(ticket(&pool)) == 1 by close();
    destroy(first);
    destroy(authority(ticket(&pool)));
}
```

```expect
fail: its assumed contract changes a population or mutex resource
```
