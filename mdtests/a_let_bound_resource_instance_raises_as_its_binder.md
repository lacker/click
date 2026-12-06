# A let-bound resource instance raises as its binder

A resource instance a proof binds, such as the child `r` that
`let { rest: r } = unfold(t)` names, is spelled by that binder wherever a
fact or goal holds it, as a contract binder like `t` is. The raiser reads the
name from the path's proof scope, where the binding retained it; the newest
binding of a name is the one it lowers to (`docs/concepts/proof-scripts.md`).
Here the fact `separate(r, memory(p->value))` round-trips as written.

```c filename=a_let_bound_resource_instance_raises_as_its_binder.c
struct node {
    int32 value;
    struct node* next;
};

int32 head_value(struct node* p) {
    return p->value;
}
```

```click
verifying "a_let_bound_resource_instance_raises_as_its_binder.c";

resource cell_at(q: struct node*) {
    field v: int32;
    owns q->value;
    fact q->value == v;
}

resource list_at(p: struct node*) {
    owns p->value;
    owns p->next;
    owns rest: cell_at(p->next);
}

int32 head_value(struct node* p) {
    owns t: list_at(p);
} by {
    let { rest: r } = unfold(t);
    have separate(r, memory(p->value)) by close();
    step_until(function.exit);
    let t = fold(list_at(p), { rest: r });
    close();
}
```

```expect
pass
```
