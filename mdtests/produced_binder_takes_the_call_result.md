# A function's produced binder takes the instance a call produced

`set_and_get` consumes a `cell_at(c)` under `before` and produces one under
`after`. Each call consumes the only `cell_at` instance the caller holds and
produces a new one. A bare `step()` binds the produced instance as
`let { after: after } = step(write, { before: before })` would: the first
call consumed the instance the caller's `consumes` binder held, so the new
one takes the name of the caller's only `cell_at` `produces` binder, `after`,
and the proof reads `after.value` right after the first call. The second call
consumes the instance `after` holds, so its result keeps that name.

```c filename=produced_binder_takes_the_call_result.c
struct cell { int value; };

void write(struct cell *c, int v) {
    c->value = v;
}

int read(struct cell *c) {
    return c->value;
}

int set_and_get(struct cell *c, int x) {
    write(c, x);
    return read(c);
}
```

```click
verifying "produced_binder_takes_the_call_result.c";

resource cell_at(c: struct cell*) {
    field value: int32;
    owns c->value;
    fact c->value == value;
}

void write(struct cell* c, int32 v) {
    consumes before: cell_at(c);
    produces after: cell_at(c);
    ensures after.value == v;
} by {
    let {} = unfold(before);
    step_until(function.exit);
    let after = fold(cell_at(c), { value: v });
}

int32 read(struct cell* c) {
    consumes before: cell_at(c);
    produces after: cell_at(c);
    ensures result == old(before.value);
    ensures after.value == old(before.value);
} by {
    let {} = unfold(before);
    step_until(function.exit);
    let after = fold(cell_at(c), { value: old(before.value) });
}

int32 set_and_get(struct cell* c, int32 x) {
    consumes before: cell_at(c);
    produces after: cell_at(c);
    ensures result == x;
    ensures after.value == x;
} by {
    step();
    have after.value == x by close();
    step_until(function.exit);
}
```

```expect
pass
```
