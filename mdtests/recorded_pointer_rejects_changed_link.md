# A recorded pointer value cannot justify a changed link

The second link is assigned null rather than the old parent pointer. The
proof still establishes the copied pointer and receives the framed resources.
The attempt to establish the old parent link fails.

```c filename=changed_link.c
struct node { uint64 tag; struct node *right; struct node *left; };
void retarget(struct node *p, struct node *q, int32 *anchor) { q->tag = p->tag; p->tag = 1; }
void call(struct node *p, struct node *q, int32 *anchor) { p->right = q->left; q->left = 0; retarget(p, q, anchor); }
```

```click
verifying "changed_link.c";
import click::separation;
resource links(p: struct node*) {
    field model: int32;
    owns p->tag; owns p->left; owns p->right;
    fact p->left == 0;
}
resource cursor(p: struct node*, anchor: int32*) { field tag: int32; owns *anchor; }
void retarget(struct node* p, struct node* q, int32* anchor) {
    consumes a: cursor(p, anchor);
    owns p->tag;
    owns q->tag;
    produces b: cursor(q, anchor);
    ensures b.tag == old(a.tag);
    ensures q->tag == old(p->tag);
    ensures p->tag == 1;
} by {
    unfold(a);
    let b = fold(cursor(q, anchor), { tag: old(a.tag) });
}
void call(struct node* p, struct node* q, int32* anchor) {
    consumes c: cursor(p, anchor);
    consumes x: links(p);
    consumes y: links(q);
    produces p->tag; produces p->left; produces p->right;
    produces q->tag; produces q->left; produces q->right;
    produces *anchor;
    ensures p->left == 0;
} by {
    unfold(x); unfold(y);
    have separate(memory(p->left), memory(q->left)) by close();
    have separate(memory(p->right), memory(q->left)) by close();
    step(); let stored = region(1).entry; step();
    have p->left == 0;
    have separate(statement(1).footprint, at(stored, memory(p->right))) by close();
    have p->right == at(stored, p->right) by {
        preserve(at(stored, memory(p->right)), statement(1));
    }
    have at(stored, p->right) == 0 by { deduce(old(q->left) == 0); }
    have p->right == 0 by { close(); }
    let before = region(2).entry;
    have separate(memory(p->left), memory(p->tag)) by close();
    have separate(memory(p->left), memory(q->tag)) by close();
    have separate(memory(p->right), memory(p->tag)) by close();
    have separate(memory(p->right), memory(q->tag)) by close();
    with(c) {
        have separate(memory(p->left), memory(*anchor)) by close();
        have separate(memory(p->right), memory(*anchor)) by close();
    }
    let { b: c } = step(retarget, { a: c });
    have separate(at(before, c) * memory(p->tag) * memory(q->tag), memory(p->left)) by close();
    have contains(at(before, c) * memory(p->tag) * memory(q->tag), call(retarget, 0).footprint) by close();
    apply(separation::contains_refl(memory(p->left)));
    apply(separation::separate_restrict(at(before, c) * memory(p->tag) * memory(q->tag),
        memory(p->left), call(retarget, 0).footprint, memory(p->left)));
    have p->left == at(before, p->left) by {
        preserve(memory(p->left), call(retarget, 0));
    }
    have p->left == 0;
    have separate(at(before, c) * memory(p->tag) * memory(q->tag), memory(p->right)) by close();
    apply(separation::contains_refl(memory(p->right)));
    apply(separation::separate_restrict(at(before, c) * memory(p->tag) * memory(q->tag),
        memory(p->right), call(retarget, 0).footprint, memory(p->right)));
    have p->right == at(before, p->right) by {
        preserve(memory(p->right), call(retarget, 0));
    }
    have p->right == 0 by {
        deduce(p->right == at(before, p->right), at(before, p->right) == 0);
    }
    have q->left == p by { deduce(); }
    unfold(c);
}
```

```expect
fail: `deduce` could not prove the current goal from only its listed premises
```
