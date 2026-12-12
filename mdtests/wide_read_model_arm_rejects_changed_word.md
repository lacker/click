# A later write cannot reuse the copied word from another model arm

```c filename=joined-pointer-detached-child.c
struct node { uint64 tag; struct node *right; struct node *left; };
void copy_tag(struct node *parent, struct node *sibling) { sibling->tag = parent->tag; parent->tag = 1; }
void inspect(struct node *parent, int32 side) {
    struct node *root = parent;
    struct node *sibling;
    while (true) {
        sibling = parent->right;
        if (side) sibling = parent->left;
        copy_tag(parent, sibling);
        if (side == 0) sibling->tag = 0;
        parent = sibling;
        break;
    }
}
```

```click
verifying "joined-pointer-detached-child.c";
spec enum Pair { At(struct node*) }
resource cell(p: struct node*) {
    field model: Pair;
    match model { Pair::At(identity) => {
        owns p->tag;
        fact p == identity;
    }, }
}
spec enum Parent { Left(struct node*, Pair), Right(struct node*, Pair) }
function parent_identity(m: Parent) -> struct node* {
    match m { Parent::Left(identity, sm) => identity, Parent::Right(identity, sm) => identity, }
}
function direction(m: Parent) -> int32 { match m { Parent::Left(identity, sm) => 1, Parent::Right(identity, sm) => 0, } }
resource parent_at(p: struct node*) {
    field model: Parent;
    match model {
        Parent::Left(identity, sm) => {
            owns identity->tag;
            owns identity->left; owns identity->right;
            owns c: cell(identity->left);
            fact c.model == sm;
        },
        Parent::Right(identity, sm) => {
            owns identity->tag;
            owns identity->left; owns identity->right;
            owns c: cell(identity->right);
            fact c.model == sm;
        },
    }
}
void copy_tag(struct node* parent, struct node* sibling) {
    owns parent->tag;
    owns sibling->tag;
    ensures sibling->tag == old(parent->tag);
    ensures parent->tag == 1;
}
void inspect(struct node* parent, int32 side) {
    consumes tree_context: parent_at(parent);
    requires parent == parent_identity(tree_context.model);
    requires side == direction(tree_context.model);
    ensures 1 == 1;
} by {
    step_until(loop(0).entry);
    loop {
        owns tree_context: parent_at(root);
        invariant parent == parent_identity(tree_context.model);
        invariant side == direction(tree_context.model);
        decreases 0;
        initialize by close();
        maintain by {
            match tree_context.model {
                Parent::Left(pid, sm) => {
                    have parent == parent_identity(Parent::Left(pid, sm)) by { rewrite(Parent::Left(pid, sm), tree_context.model); close(); }
                    have parent == pid by { reveal(parent_identity(Parent::Left(pid, sm))); close(); }
                    have side == direction(Parent::Left(pid, sm)) by { rewrite(Parent::Left(pid, sm), tree_context.model); close(); }
                    have side == 1 by { reveal(direction(Parent::Left(pid, sm))); close(); }
                    let { c: c } = unfold(tree_context);
                    let tag_inputs = region(4).entry;
            match c.model {
                Pair::At(model) => {
                    have Pair::At(model) == sm;
                    unfold(c);
                    step(); step(); step();
                    have sibling == model;
                    have parent->tag == at(tag_inputs, parent->tag);
                    let rotation = region(8).entry;
                    step(copy_tag);
                    step(); step();
                    have sibling->tag == at(rotation, parent->tag);
                    have model->tag == sibling->tag by { deduce(sibling == model); }
                    have model->tag == at(rotation, parent->tag) by { rewrite(model->tag, sibling->tag); close(); }
                    let child = fold(cell(sibling), {model: Pair::At(model)});
                    have child.model == sm by { rewrite(child.model, Pair::At(model)); close(); }
                    let tree_context = fold(parent_at(root), { model: Parent::Left(pid, sm), c: child });
                    step(); step();
                },
            }
                },
                Parent::Right(pid, sm) => {
                    have parent == parent_identity(Parent::Right(pid, sm)) by { rewrite(Parent::Right(pid, sm), tree_context.model); close(); }
                    have parent == pid by { reveal(parent_identity(Parent::Right(pid, sm))); close(); }
                    have side == direction(Parent::Right(pid, sm)) by { rewrite(Parent::Right(pid, sm), tree_context.model); close(); }
                    have side == 0 by { reveal(direction(Parent::Right(pid, sm))); close(); }
                    let { c: c } = unfold(tree_context);
                    let tag_inputs = region(4).entry;
            match c.model {
                Pair::At(model) => {
                    have Pair::At(model) == sm;
                    unfold(c);
                    step(); step();
                    have sibling == model;
                    have parent->tag == at(tag_inputs, parent->tag);
                    step(); // Finish the selected if continuation.
                    let rotation = region(8).entry;
                    step(copy_tag);
                    step(); step();
                    have sibling->tag == at(rotation, parent->tag);
                    have model->tag == sibling->tag by { deduce(sibling == model); }
                    have model->tag == at(rotation, parent->tag) by { rewrite(model->tag, sibling->tag); close(); }
                    let child = fold(cell(sibling), {model: Pair::At(model)});
                    have child.model == sm by { rewrite(child.model, Pair::At(model)); close(); }
                    let tree_context = fold(parent_at(root), { model: Parent::Right(pid, sm), c: child });
                    step(); step();
                },
            }
                },
            }
        }
    }
}
```

```expect
fail: could not establish `sibling->tag == at(statement(2).statement(2).entry, parent->tag)`
```
