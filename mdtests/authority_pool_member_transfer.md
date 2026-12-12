# Scalar allocation ownership transfers between populations

The declaration supplies ownership of the scalar cell. A member packages that
ownership, moves between populations, and returns it before scope exit.

```c filename=authority_pool_member_transfer.c
void move_slot() {
    int32 source = 0;
    int32 destination = 0;
    int32 cell = 0;
    cell = 1;
}
```

```click
verifying "authority_pool_member_transfer.c";
authorized resource slot(pool: int32*, cell: int32*) {
    field label: int32;
    owns cell[0..1];
}
void move_slot() { ensures 1 == 1; } by {
    step();
    step();
    step();
    step();
    step();
    step();
    create(authority(slot(&source, _)));
    create(authority(slot(&destination, _)));
    let original = create(slot(&source, &cell), { label: 42 });
    have count(slot(&source, _)) == 1 by close();
    have count(slot(&destination, _)) == 0 by close();
    destroy(original);
    let moved = create(slot(&destination, &cell), { label: original.label });
    have moved.label == 42 by close();
    have count(slot(&source, _)) == 0 by close();
    have count(slot(&destination, _)) == 1 by close();
    destroy(moved);
    destroy(authority(slot(&source, _)));
    destroy(authority(slot(&destination, _)));
}
```

```expect
pass
```
