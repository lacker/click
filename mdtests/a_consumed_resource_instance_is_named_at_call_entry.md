# A consumed resource instance is named at call entry

After a call consumes a resource instance, the current state no longer holds
it. `at(statement(0).entry, name)` names the instance as it was held on entry, so a
separation stated there can be written and selected after the call.

```c filename=named.c
struct node { struct node *next; };
void touch(struct node *child) {}
void caller(struct node *child, int *slot) { touch(child); }
```

```click
import click::separation;
verifying "named.c";
resource box(p: struct node*) {
    field tag: int32;
    owns p->next;
}
void touch(struct node* child) {
    consumes b: box(child);
    produces c: box(child);
} by {
    unfold(b);
    let c = fold(box(child), { tag: 0 });
}
void caller(struct node* child, int32* slot) {
    consumes b: box(child);
    owns *slot;
    produces c: box(child);
} by {
    have separate(b, memory(*slot)) by { close(); }
    let { c: c } = step(touch, { b: b });
    have separate(at(statement(0).entry, b), memory(*slot)) by { close(); }
    apply(separation::separate_symm(at(statement(0).entry, b), memory(*slot)));
}
```

```expect
pass
```
