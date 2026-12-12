# A comparison at a point does not hide a changed current pointer

One arm overwrites the current read with null while its earlier value is
nonnull. The interface must reject that arm.

```c filename=probe.c
struct pair { struct pair *tag; int32 other; };
void put(struct pair *p, struct pair *q, int32 x) {
    struct pair *child = p->tag;
    if (x <= 0) { child->other = 0; } else { child->tag = 0; }
}
```

```click
verifying "probe.c";
void put(struct pair *p, struct pair *q, int32 x) {
    owns p->tag;
    requires p->tag == q;
    owns q->tag;
    owns q->other;
    requires q->tag != 0;
    ensures q->tag == old(q->tag);
} by {
    step(); step();
    let before = region(2).entry;
    branch ensuring {
        fact child->tag == at(before, child->tag);
    } {
        true => {
            step();
            have separate(statement(1).statement(0).footprint, memory(child->tag)) by { close(); }
            have child->tag == at(before, child->tag) by {
                preserve(memory(child->tag), statement(1).statement(0));
            }
        }
        false => {
            step();
        }
    }
}
```

```expect
fail: `branch ensuring` did not establish fact
```
