# A finishing arm may write `finish()` again in a nested split

After `finish()`, the arm's tactics prove the function's claims on their own
path. A proof `if` there may still mark its arms with `finish()`, as it may in
a loop's `maintain`, where the marker keeps the nested arms from rejoining. In
a function proof the nested arms never rejoin, so the marker changes nothing.
This used to stop with an internal error that no checked driver accepted the
script.

```c filename=a_finishing_arm_may_finish_its_nested_split_arms.c
int g(int x) {
    if (x > 5) { return 1; }
    return 2;
}
```

```click
verifying "a_finishing_arm_may_finish_its_nested_split_arms.c";

int32 g(int32 x) {
    ensures result >= 1;
} by {
    if x > 3 {
        finish();
        if x > 7 {
            finish();
        } else {
            finish();
        }
    } else {
        finish();
    }
}
```

```expect
pass
```
