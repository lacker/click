# A function's owned binder takes the instance a call produced

`set_and_get` owns a `cell_at(c)` under the name `cell`. Each call consumes
the instance `cell` holds and produces a new one. A bare `step()` binds the
produced instance as `let { after: cell } = step(write, { before: cell })`
would: the consumed instance was held under the owned binder `cell`, so the
new one takes that name, and the proof reads `cell.value` right after the
first call.

```c filename=owned_binder_takes_the_call_result.c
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
verifying "owned_binder_takes_the_call_result.c";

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
    owns cell: cell_at(c);
    ensures result == x;
    ensures cell.value == x;
} by {
    step();
    have cell.value == x by close();
    step_until(function.exit);
}
```

```expect
pass
```
