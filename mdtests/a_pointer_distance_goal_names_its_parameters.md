# A pointer-distance goal names its parameters

`e - p` for two pointer parameters subtracts their element coordinates, each
widened to `int64`. A failed goal about that distance used to print
`to_integer(<unnamed A> as int64 - <unnamed B> as int64) == 6i64`: the
coordinates have no name of their own. The renderer now spells the
difference of two same-width parameter coordinates as the C subtraction of
the parameters, which lowers back to the same term.

```c filename=a_pointer_distance_goal_names_its_parameters.c
long distance(const unsigned char *p, const unsigned char *e) {
    return e - p;
}
```

```click
verifying "a_pointer_distance_goal_names_its_parameters.c";

int64 distance(const uint8 *p, const uint8 *e) {
    requires p != 0 and e != 0;
    requires same_allocation(p, e);
    requires e == p + 6u64;
    ensures result == 6i64;
} by {
    have to_integer(e - p) == 6 by { close(); }
}
```

```expect
fail: goal: to_integer(e - p) == 6i64
```
