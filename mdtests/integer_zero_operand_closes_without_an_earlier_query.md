# A bound minus an operand known to be zero is the bound itself

`requires a.value <= 2147483646 - b.value` and `requires b.value == 0` state
`a.value <= 2147483646`: the Integer identity `x - 0 == x` applies to an
operand whose class holds `0`, not only to a written `0`. Checking with no
search reaches the bound directly, as an expansion's replay does; it does not
depend on an earlier query having registered the spelling `2147483646 - 0`.

```c filename=cells.c
void f(int *p, int *q) { }
```

```click checked-only
verifying "cells.c";
resource Cell(p: int32*) { field value: int32; owns p[0..1]; fact p[0] == value; }
void f(int32* p, int32* q) {
    consumes a: Cell(p);
    consumes b: Cell(q);
    requires 0 <= a.value;
    requires a.value <= 2147483646 - b.value;
    requires b.value == 0;
    produces l: Cell(p);
    produces r: Cell(q);
    ensures l.value <= 2147483646;
} by {
    unfold(a);
    unfold(b);
    let l = fold(Cell(p), { value: a.value }) by { close(); }
    let r = fold(Cell(q), { value: 0 }) by { close(); }
    have l.value <= 2147483646 by {
        close();
    }
    step();
    step();
    close();
    have l.value <= 2147483646 by {
        close();
    }
    close();
    close();
}

termination by {
    check_termination_local("f");
    check_termination_component("f", normal);
    check_termination_callbacks();
    close();
}
```

```expect
pass
```
