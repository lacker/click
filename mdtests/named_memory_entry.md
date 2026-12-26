# A projected segment still refers to the original pointer

The address of the range comes from a load at entry. Changing the cursor
does not change the obligation to return that range or the caller's right
to update it.

```c filename=named_memory_entry.c
struct cursor { int *at; };
void advance(struct cursor *s, int *next) { s->at = next; }
void update(struct cursor *s, int *next) {
    int *prev = s->at;
    advance(s, next);
    *prev = 12;
}
```

```click
verifying "named_memory_entry.c";

void advance(struct cursor *s, int32* next) {
    owns s->at;
    consumes prior: *(s->at);
    produces updated: type_of(prior);
    ensures s->at == next;
}

void update(struct cursor *s, int32* next) {
    owns s->at;
    consumes original: *(s->at);
    produces returned: type_of(original);
    requires s->at != next;
    ensures s->at == next;
} by {
    step();
    step();
    let { updated: old_cell } = step(advance, { prior: original });
    have s->at == next by close();
    have separate(memory(*prev), memory(s->at)) by close();
    step();
    have s->at == next by close();
    step();
    close();
}
```

```expect
pass
```
