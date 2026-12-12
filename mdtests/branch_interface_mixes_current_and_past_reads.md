# An interface compares a current pointer read with a shared program point

Both arms write `child->other`. The interface compares the current tag with
its value before the split, when `child` was already bound.

```c filename=probe.c
struct pair { struct pair *tag; int32 other; };
void put(struct pair *p, struct pair *q, int32 x) {
    struct pair *child = p->tag;
    if (x <= 0) { child->other = 0; } else { child->other = 1; }
}
```

```click
verifying "probe.c";
void put(struct pair *p, struct pair *q, int32 x) {
    owns p->tag;
    requires p->tag == q;
    owns q->tag;
    owns q->other;
    ensures q->tag == old(q->tag);
} by {
    step(); step();
    let before = statement(1).entry;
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
            have separate(statement(1).statement(1).footprint, memory(child->tag)) by { close(); }
            have child->tag == at(before, child->tag) by {
                preserve(memory(child->tag), statement(1).statement(1));
            }
        }
    }
}
```

```expect
pass
```
