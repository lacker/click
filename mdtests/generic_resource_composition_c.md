# A C cell transfers its nested ticket

Opening the cell gives the function permission to read the integer and
a separate ticket for its option type. The caller gets both permissions
back separately. The C spelling `int` selects the `int32` instance.

```c filename=nested.c
int get(int* p) { return *p; }
```

```click
verifying "nested.c";

abstract resource ticket<A>();
resource cells<T: Copy>(p: T*) {
    owns *p;
    owns ticket<Option<T>>();
}

int get(int* p) {
    consumes cells<int>(p);
    produces ticket<Option<int32>>();
    produces *p;
    ensures result == old(*p);
} by {
    unfold(cells<int32>(p));
    step();
    close();
}
```

```expect
pass
```
