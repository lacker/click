# A field-bearing external interface counts with explicit authority

```c filename=read_cell.c
int32 read_cell(int32* p);
int32 run() {
    int32* p = malloc(4);
    if (p == 0) return 0;
    p[0] = 7;
    read_cell(p);
    free(p);
    return 0;
}
```

```click
authorized resource cell(p: int32*) {
    field model: List<int32>;
    owns p[0..1];
}

verifying "read_cell.c";

extern int32 read_cell(int32* p) {
    owns authority(cell(p));
    owns member: cell(p);
    requires count(cell(p)) == 1;
    ensures member.model == old(member.model);
    ensures count(cell(p)) == old(count(cell(p)));
}

int32 run() { ensures result == 0; } by {
    step(); step();
    branch { true => { step_until(function.exit); close(); } false => {} }
    step();
    create(authority(cell(p)));
    let first = create(cell(p), { model: List<int32>::Cons(7, List<int32>::Nil) });
    step(read_cell, { member: first });
    have first.model == List<int32>::Cons(7, List<int32>::Nil);
    have count(cell(p)) == 1;
    destroy(first);
    destroy(authority(cell(p)));
}
```

```expect
pass
```
