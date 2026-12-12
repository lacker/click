# `old(n)` and every state read a reassigned parameter's entry value

After the body reassigns `n`, `old(n)` and explicit entry reads must still
return the value the caller passed.

```c filename=old_reads_a_reassigned_parameter_at_entry.c
int32 dec(int32 n) {
    n = n - 1;
    return n;
}
```

```click
verifying "old_reads_a_reassigned_parameter_at_entry.c";

int32 dec(int32 n) {
    requires n == 1;
    ensures result == old(n) - 1;
} by {
    step();
    have n == 0;
    have old(n) == 1;
    have at(function.entry, n) == 1;
    have at(statement(0).entry, n) == 1;
    have at(region(0).entry, n) == 1;
    step();
    close();
}
```

```expect
pass
```
