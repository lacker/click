# A projected argument is read before the call changes the pointer cell

The caller passes a cell selected by a pointer in memory. The returned
resource still owns the previous target after the update.

```c filename=entry_load.c
struct cursor { int *at; };
void advance(struct cursor *s, int *next) { s->at = next; }
void forward(struct cursor *s, int *next) { advance(s, next); }
```

```click
verifying "entry_load.c";

resource cell(p: int32*) {
    field n: int32;
    owns *p;
    fact *p == n;
}

void advance(struct cursor *s, int32* next) {
    owns s->at;
    consumes before: cell(s->at);
    produces after: type_of(before);
    ensures s->at == next;
} by {
    unfold(before);
    let after = fold(cell(s->at), { n: *(s->at) });
    step();
    step();
    close();
}

void forward(struct cursor *s, int32* next) {
    owns s->at;
    consumes input: cell(s->at);
    produces output: cell(old(s->at));
    ensures s->at == next;
} by {
    let { after: output } = step(advance, { before: input });
    step();
    close();
}
```

```expect
pass
```
