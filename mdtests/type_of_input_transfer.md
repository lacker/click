# A transfer takes a resource type from an earlier input

The output gets its own fields and ownership. A call forwards it under a
different name without repeating its family or arguments.

```c filename=type_of_input_transfer.c
struct slot { int value; };
void clear(struct slot *p) { p->value = 0; }
void forward(struct slot *s) { clear(s); }
```

```click
verifying "type_of_input_transfer.c";

resource cell(p: struct slot*) {
    field contents: int32;
    owns p->value;
    fact p->value == contents;
}

void clear(struct slot *p) {
    consumes before: cell(p);
    produces after: type_of(before);
} by {
    unfold(before);
    step_until(function.exit);
    let after = fold(cell(p), { contents: 0 });
    close();
}

void forward(struct slot *s) {
    consumes input: cell(s);
    produces output: type_of(input);
} by {
    let { after: output } = step(clear, { before: input });
    step();
    close();
}
```

```expect
pass
```
