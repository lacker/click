# An arm whose nested split finishes in every arm needs no `finish()` of its own

An arm that ends in a proof `if` whose arms all finish never rejoins, so it
finishes as if it had written `finish()` first. This used to stop with an
internal error that no checked driver accepted the script.

```c filename=an_arm_whose_nested_split_all_finishes_needs_no_finish_of_its_own.c
int g(int x) {
    if (x > 5) { return 1; }
    return 2;
}
```

```click
verifying "an_arm_whose_nested_split_all_finishes_needs_no_finish_of_its_own.c";

int32 g(int32 x) {
    ensures result >= 1;
} by {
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
```

```expect
pass
```
