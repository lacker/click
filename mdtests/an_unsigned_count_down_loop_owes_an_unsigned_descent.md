# An unsigned count-down loop owes an unsigned descent

`while (x > 0u) x--;` over a `uint32 x` declares `decreases x`, a `uint32`
measure. Its bundle owes the constant-true nonnegativity member, since every
unsigned value is a natural number, and the decrease member
`x - 1 <u x` at the entry value of `x`, which the guard `x >u 0` makes true.

An unsigned order is a `uint32` order, and `x - 1` wraps, so the closer
does not relate `x - 1` to `x` by order reasoning alone. It closes the
member with `integer::uint32_sub_one_lt_of_pos`, after reading
the guard the other way round.

```c filename=an_unsigned_count_down_loop_owes_an_unsigned_descent.c
int32 drain(uint32 x) {
    while (x > 0u) {
        x--;
    }
    return 0;
}
```

```click
verifying "an_unsigned_count_down_loop_owes_an_unsigned_descent.c";

int32 drain(uint32 x) {
    ensures result == 0;
} by {
    loop {
        decreases x;
        initialize by { close(); }
        maintain by {
            step();
        }
    }
}
```

```expect
pass
```
