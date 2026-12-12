# A changed cell cannot frame through an equal pointer spelling

```c filename=spelling.c
struct node { struct node *left; struct node *right; int tag; };
void roundtrip(struct node *p, struct node *q) { p->right = 0; }
```

```click
verifying "spelling.c";
spec enum Tree { Empty, Node(struct node*, Tree, Tree) }
resource tree(p: struct node*) {
    field model: Tree;
    match model {
        Tree::Empty => { fact p == 0; },
        Tree::Node(id, lm, rm) => {
            owns p->left;
            owns p->right;
            owns p->tag;
            owns left: tree(p->left);
            owns right: tree(p->right);
            fact p != 0;
            fact p == id;
            fact left.model == lm;
            fact right.model == rm;
        },
    }
}
void roundtrip(struct node* p, struct node* q) {
    owns t: tree(p);
    owns q->tag;
    requires t.model != Tree::Empty;
    requires p->right != 0;
    ensures t.model == old(t.model);
} by {
    match t.model {
        Tree::Empty => { close(); },
        Tree::Node(id, lm, rm) => {
            let { left: l, right: r } = unfold(t);
            let m = region(0).entry;
            step();
            have id->right == at(m, id->right);
            let t = fold(tree(p), { model: Tree::Node(id, lm, rm), left: l, right: r });
        },
    }
}
```

```expect
fail: could not establish `id->right == at(statement(0).entry, id->right)`
```
