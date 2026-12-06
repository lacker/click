# A repeated `finish()` in one block is refused

The tactics after an arm's first `finish()` already run privately, so a second
`finish()` in the same block means nothing. In a `maintain` it used to reach
the preservation driver and stop with the internal error "`finish` did not
verify as a checked preservation operation"; it is now refused where it is
written.

```c filename=a_repeated_finish_in_one_block_is_refused.c
int f(int x) {
    int r = 0;
    for (int i = 0; i < 2; i++) {
        if (x > 5) { r = 1; } else { r = 2; }
    }
    return r;
}
```

```click
verifying "a_repeated_finish_in_one_block_is_refused.c";

int32 f(int32 x) {
    ensures true;
} by {
    step_until(loop(0).entry);
    loop {
        decreases 2 - i;
        invariant 0 <= i and i <= 2;
        maintain by {
            if x > 7 {
                finish();
                finish();
            } else {
                finish();
            }
        }
    }
}
```

```expect
fail: this block already wrote `finish()`
```
