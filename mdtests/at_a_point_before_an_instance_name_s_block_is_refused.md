# `at` before an instance name's block is refused

`at(point, name.field)` reads a name whose block has ended only at a point
inside that block, where the name was in scope
(`at_a_point_reads_an_instance_name_whose_block_has_ended.md`). At a point
taken before the block, `kk` named nothing, so the read is refused by name.

```c filename=at_a_point_before_an_instance_name_s_block_is_refused.c
void f(int *q, int *r, int *s) { *q = 4; }
```

```click
verifying "at_a_point_before_an_instance_name_s_block_is_refused.c";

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

void f(int32* q, int32* r, int32* s) {
    owns *q;
    owns b: box(r);
    owns d: box(s);
    requires d.v == 3;
    ensures q[0] == 4;
} by {
    let before = region(0).entry;
    with(b) {
        let { k: kk } = unfold(d);
        let d = fold(box(s), { v: 3, k: kk });
    }
    have at(before, kk.v) == 3 by { close(); }
    step_until(function.exit);
    close();
}
```

```expect
fail: the resource instance `kk` is not in scope at `statement(0).entry`
```
