# An inner point binding ends with its block

```c filename=r.c
int count(void) {
    int i = 0;
    while (i < 3) {
        int j = 0;
        while (j < 2) {
            j = j + 1;
        }
        i = i + 1;
    }
    return i;
}
```

```click
verifying "r.c";
int32 count() {
    ensures result == result;
} by {
    step_until(loop(0).entry);
    loop {
        decreases 3 - i;
        invariant i >= 0 and i <= 3;
        maintain by {
            let outer_head = region(3).entry;
            have at(outer_head, i) < 3 by { close(); }
            step_until(loop(1).entry);
            loop {
                decreases 2 - j;
                invariant j >= 0 and j <= 2;
                invariant i >= 0 and i <= 3;
                maintain by {
                    let inner_head = region(6).entry;
                    have at(outer_head, i) < 3 by { close(); }
                    step_until(loop.back_edge);
                }
            }
            have at(inner_head, j) <= 2 by { close(); }
            step_until(loop.back_edge);
        }
    }
}
```

```expect
fail: unknown point name `inner_head`
```
