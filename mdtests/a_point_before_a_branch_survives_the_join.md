# A point recorded before a split survives the join

```c filename=a_point_before_a_branch_survives_the_join.c
int32 choose(int32 x, int32 flag) {
    if (flag) {
        x = 1;
    } else {
        x = 2;
    }
    return x;
}
```

```click
verifying "a_point_before_a_branch_survives_the_join.c";

int32 choose(int32 x, int32 flag) {
    ensures at(region(0).entry, x) == old(x) by {
        let function_start = region(0).entry;
        branch ensuring {
            fact at(function_start, x) == old(x);
        } {
            true => {
                step();
            }
            false => {
                step();
            }
        }
    }
}
```

```expect
pass
```
