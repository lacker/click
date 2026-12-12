# Reject invalid cross-pool transfer: wrong_total

```c filename=transfer_wrong_total.c
void move(int32* source, int32* destination, int32* p) {}
```

```click
authorized resource slot(pool: int32*, p: int32*) { owns p[0..1]; }
verifying "transfer_wrong_total.c";
void move(int32* source, int32* destination, int32* p) {
    requires source != destination;
    owns authority(slot(source, _));
    owns authority(slot(destination, _));
    consumes slot(source, p);
    requires defined(count(slot(destination, _)) + 1);
    produces slot(destination, p);
    ensures p[0] == old(p[0]);
    ensures count(slot(source, _)) == old(count(slot(source, _))) - 1;
    ensures count(slot(destination, _)) == old(count(slot(destination, _))) + 2;
} by {
    destroy(slot(source, p));
    create(slot(destination, p));
}
```

```expect
fail: ensures to_integer(count(slot(destination, _))) == (to_integer(old(count(slot(destination, _)))) + 2)
```
