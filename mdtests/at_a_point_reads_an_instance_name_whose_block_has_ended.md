# `at` reads an instance name whose block has ended

An instance name bound inside a proof block names its instance only to the end
of that block (`a_block_bound_instance_name_ends_with_its_block.md`). Inside
`at(point, ...)`, a name is read in the scope it had at the point, so
`at(point, name.field)` may use a name that was in scope at `point` even after
its block has ended.

Here two `with` blocks each bind `kk`, to a different instance. Each statement exit reads
the `kk` that was in scope at that exit.

```c filename=at_a_point_reads_an_instance_name_whose_block_has_ended.c
void f(int *q, int *r, int *s, int *t) { *q = 3; *q = 4; }
```

```click
verifying "at_a_point_reads_an_instance_name_whose_block_has_ended.c";

resource cell(p: int32*) {
    field v: int32;
    owns p[0..1];
    fact p[0] == v;
}

resource box(q: int32*) {
    field v: int32;
    owns k: cell(q);
    fact k.v == v;
}

void f(int32* q, int32* r, int32* s, int32* t) {
    owns *q;
    owns b: box(r);
    owns d: box(s);
    owns e: box(t);
    requires d.v == 3;
    requires e.v == 5;
    ensures q[0] == 4;
} by {
    with(b) {
        let { k: kk } = unfold(d);
        step();
        let d = fold(box(s), { v: 3, k: kk });
    }
    with(b) {
        let { k: kk } = unfold(e);
        step();
        let e = fold(box(t), { v: 5, k: kk });
    }
    have at(statement(0).exit, kk.v) == 3 by { close(); }
    have at(statement(1).exit, kk.v) == 5 by { close(); }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
