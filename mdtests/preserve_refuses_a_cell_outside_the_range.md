# Preserve refuses a cell beyond the separated range

```c filename=clear.c
void clear(int *p, int *q) {
    *q = 0;
}
```

```click
verifying "clear.c";

void clear(int *p, int *q) {
    views p[0..3];
    owns *q;
    requires separate(memory(p[0..2]), memory(*q));
    requires defined(p[2]);
    ensures p[2] == old(p[2]);
} by {
    step();
    have separate(statement(0).footprint, memory(p[0..2])) by {
        deduce(separate(memory(p[0..2]), memory(*q)));
    }
    have p[2] == at(statement(0).entry, p[2]) by {
        preserve(memory(p[0..2]), statement(0));
    }
}
```

```expect
fail: preserve requires the int32 cell the goal reads to lie within the separated range
```
