# An owned range can move under a fresh name at a verified call

A preserving call returns its original input. A consuming and producing call
returns the range under a new binder. The caller selects it by that binder.

```c filename=named_memory.c
void clear(int *p) { *p = 0; }
void keep(int *p) {}
void caller(int *p) { clear(p); keep(p); }
```

```click
verifying "named_memory.c";

void clear(int *p) {
    consumes prior: *p;
    produces updated: type_of(prior);
}
void keep(int *p) {
    owns bytes: *p;
}
void caller(int *p) {
    owns original: *p;
} by {
    let { updated: cleared } = step(clear, { prior: original });
    step(keep, { bytes: cleared });
    step();
    close();
}
```

```expect
pass
```
