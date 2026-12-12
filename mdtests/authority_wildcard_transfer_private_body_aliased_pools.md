# A helper moves private membership between two pool authorities

The caller retains a member in each pool. Moving the third member changes
both totals and preserves its private memory and the retained members.

```c filename=wildcard_transfer_private_body.c
void move(int32* source, int32* destination, int32* p) {}
int32 lifecycle() {
    int32 source = 0;
    int32 destination = 0;
    int32* p = malloc(12);
    if (p == 0) return 0;
    p[0] = 1;
    p[1] = 2;
    p[2] = 3;
    move(&source, &source, p);
    int32 result = p[0] + p[1] + p[2];
    free(p);
    return result;
}
```

```click
authorized resource slot(pool: int32*, p: int32*) { owns p[0..1]; }
verifying "wildcard_transfer_private_body.c";
void move(int32* source, int32* destination, int32* p) {
    requires source != destination;
    owns authority(slot(source, _));
    owns authority(slot(destination, _));
    consumes slot(source, p);
    requires defined(count(slot(destination, _)) + 1);
    produces slot(destination, p);
    ensures p[0] == old(p[0]);
    ensures count(slot(source, _)) == old(count(slot(source, _))) - 1;
    ensures count(slot(destination, _)) == old(count(slot(destination, _))) + 1;
} by {
    destroy(slot(source, p));
    create(slot(destination, p));
    step_until(function.exit); close();
}
int32 lifecycle() { ensures result == 0 or result == 6; } by {
    step(); step(); step(); step(); step(); step();
    branch { true => { step_until(function.exit); close(); } false => {} }
    step(); step(); step();
    create(authority(slot(&source, _)));
    create(authority(slot(&destination, _)));
    create(slot(&source, p));
    create(slot(&source, p + 1));
    create(slot(&destination, p + 2));
    step();
    have count(slot(&source, _)) == 1 by close();
    have count(slot(&destination, _)) == 2 by close();
    with(slot(&destination, p)) {
        with(slot(&source, p + 1)) {
            with(slot(&destination, p + 2)) { step(); step(); }
        }
    }
    destroy(slot(&destination, p));
    destroy(slot(&source, p + 1));
    destroy(slot(&destination, p + 2));
    destroy(authority(slot(&source, _)));
    destroy(authority(slot(&destination, _)));
    step_until(function.exit); close();
}
```

```expect
fail: duplicate resource fact `owns authority(slot(&source, _))`
```
