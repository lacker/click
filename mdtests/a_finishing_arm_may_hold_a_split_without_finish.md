# A finishing arm may split its private path without writing `finish()` again

After `finish()`, the arm's remaining tactics prove the function's claims on
their own path, so a proof `if` there needs no `finish()` in its arms.

```c filename=a_finishing_arm_may_hold_a_split_without_finish.c
int g(int x) {
    if (x > 5) { return 1; }
    return 2;
}
```

```click
verifying "a_finishing_arm_may_hold_a_split_without_finish.c";

int32 g(int32 x) {
    ensures result >= 1;
} by {
    if x > 7 {
        finish();
    } else {
        finish();
        if x > 3 {
        } else {
        }
    }
}
```

```expect
pass
```
