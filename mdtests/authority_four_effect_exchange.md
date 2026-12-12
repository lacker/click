# Four authenticated unit effects move an object and exchange pool slots

This reduced fixture isolates the member transfers needed by the original pool
transfer. The empty helper changes only proof ownership. A caller retains a
source object and a destination slot while a second object moves between pools.
Concrete counter updates and control restoration are a separate integration
slice against the unchanged pool C.

```c filename=four_effect_exchange.c
void move(int32* source, int32* destination, int32* p) {}
int32 lifecycle() {
    int32 source = 0;
    int32 destination = 0;
    int32* p = malloc(8);
    if (p == 0) return 0;
    p[0] = 7;
    p[1] = 11;
    move(&source, &destination, p);
    int32 result = p[0] + p[1];
    free(p);
    return result;
}
```

```click
authorized resource slot(pool: int32*) {}
authorized resource item(pool: int32*, p: int32*) { owns p[0..1]; }
verifying "four_effect_exchange.c";
void move(int32* source, int32* destination, int32* p) {
    requires source != destination;
    owns authority(slot(source));
    owns authority(slot(destination));
    owns authority(item(source, _));
    owns authority(item(destination, _));
    consumes item(source, p);
    consumes slot(destination);
    requires defined(count(slot(source)) + 1);
    requires defined(count(item(destination, _)) + 1);
    produces item(destination, p);
    produces slot(source);
    ensures p[0] == old(p[0]);
    ensures to_integer(count(item(source, _))) == to_integer(old(count(item(source, _))) - 1);
    ensures to_integer(count(item(destination, _))) == to_integer(old(count(item(destination, _))) + 1);
    ensures to_integer(count(slot(source))) == to_integer(old(count(slot(source))) + 1);
    ensures to_integer(count(slot(destination))) == to_integer(old(count(slot(destination))) - 1);
} by {
    destroy(item(source, p));
    destroy(slot(destination));
    create(item(destination, p));
    create(slot(source));
    step_until(function.exit); close();
}
int32 lifecycle() { ensures result == 0 or result == 18; } by {
    step(); step(); step(); step(); step(); step();
    branch { true => { step_until(function.exit); close(); } false => {} }
    step(); step();
    create(authority(slot(&source)));
    create(authority(slot(&destination)));
    create(authority(item(&source, _)));
    create(authority(item(&destination, _)));
    create(slot(&destination)); create(slot(&destination));
    create(item(&source, p)); create(item(&source, p + 1));
    step();
    have to_integer(count(item(&source, _))) == 1;
    have to_integer(count(item(&destination, _))) == 1;
    have to_integer(count(slot(&source))) == 1;
    have to_integer(count(slot(&destination))) == 1;
    with(item(&destination, p)) { with(item(&source, p + 1)) { step(); step(); } }
    destroy(item(&destination, p)); destroy(item(&source, p + 1));
    destroy(slot(&source)); destroy(slot(&destination));
    destroy(authority(slot(&source)));
    destroy(authority(slot(&destination)));
    destroy(authority(item(&source, _)));
    destroy(authority(item(&destination, _)));
    step_until(function.exit); close();
}
```

```expect
pass
```
