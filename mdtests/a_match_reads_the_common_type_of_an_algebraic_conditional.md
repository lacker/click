# A match reads the common type of an algebraic conditional

```c filename=out.c
int run(void) { return 0; }
```

```click
verifying "out.c";
spec enum Choice { Left, Right }

int32 run() {
    ensures result == 0;
} by {
    have (match (if 0 == 0 { Choice::Left } else { Choice::Right }) {
        Choice::Left => 0u64,
        Choice::Right => 1u64,
    }) == 0u64 by { close(); }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
