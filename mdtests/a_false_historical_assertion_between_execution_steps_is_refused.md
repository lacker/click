# A false historical assertion between execution steps is refused

The entry value of `a[m]` is unknown, so `close()` cannot prove that it was 5.

```c filename=a_false_historical_assertion_between_execution_steps_is_refused.c
void mark_one(int32 a[], int32 n, int32 i, int32 m) {
    a[i] = 1;
}
```

```click
verifying "a_false_historical_assertion_between_execution_steps_is_refused.c";

void mark_one(int32 a[], int32 n, int32 i, int32 m) {
    requires 0 <= i;
    requires i < n;
    requires 0 <= m;
    requires m < n;
    requires m != i;
    requires n <= 1073741823;
    owns a[0..n];
    ensures a[m] == old(a[m]);
} by {
    let entry = region(0).entry;
    step();
    have at(entry, a[m]) == at(entry, a[m]) by close();
    have at(entry, a[m]) == 5 by { close(); }
}
```

```expect
fail: `close()` failed
```
