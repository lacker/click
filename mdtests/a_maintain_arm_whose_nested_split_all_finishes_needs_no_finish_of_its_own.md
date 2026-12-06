# In `maintain`, an arm whose nested split all finishes needs no `finish()` of its own

An arm of a `maintain` split that ends in a proof `if` whose arms all finish
reaches no join, so it finishes the iteration as if it had written `finish()`
first. This used to stop with "the continuing arm did not reach the join".

```c filename=a_maintain_arm_whose_nested_split_all_finishes_needs_no_finish_of_its_own.c
int f(int x) {
    int r = 0;
    for (int i = 0; i < 2; i++) {
        if (x > 5) { r = 1; } else { r = 2; }
    }
    return r;
}
```

```click
verifying "a_maintain_arm_whose_nested_split_all_finishes_needs_no_finish_of_its_own.c";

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
            } else {
                if x > 3 {
                    finish();
                } else {
                    finish();
                }
            }
        }
    }
}
```

```expect
pass
```
