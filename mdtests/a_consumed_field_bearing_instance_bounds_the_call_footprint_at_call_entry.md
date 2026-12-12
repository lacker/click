# A consumed field-bearing instance bounds the call footprint at call entry

A call that consumes a resource instance with fields bounds its footprint by that instance. After the call the state no longer holds it, so the proof names it as `at(statement(0).entry, b)`.

```c filename=consuming.c
struct node { struct node *next; };
void touch(struct node *child) {}
void caller(struct node *child, int *slot) { touch(child); }
```

```click
import click::separation;
verifying "consuming.c";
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
    have contains(at(statement(0).entry, b), statement(0).footprint) by { close(); }
    apply(separation::contains_refl(memory(*slot)));
    apply(separation::separate_restrict(at(statement(0).entry, b), memory(*slot), statement(0).footprint, memory(*slot)));
    have *slot == at(statement(0).entry, *slot) by {
        preserve(memory(*slot), statement(0));
    }
}
```

```expect
pass
```
