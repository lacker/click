# An undecided condition path names its loop local and indexed read

When `step()` cannot decide a C `if`, the error lists each feasible condition
path. The path facts are raised through the current state, so a loop local
reads by its own name and a byte read through a `uint8` parameter reads as the
C source writes it, `input[i]`. They used to print `old(*&input[<unnamed A>])`:
the facts were spelled against the function's parameters only, and the byte
read through an explicit byte view.

```c filename=an_undecided_condition_path_names_its_loop_local_and_indexed_read.c
unsigned f(const unsigned char * const input) {
    unsigned h = 0;
    for (unsigned long i = 0; i < 4; i++) {
        if (input[i] >= '0' && input[i] <= '9') {
            h += 1;
        } else {
            return 0;
        }
    }
    return h;
}
```

```click
verifying "an_undecided_condition_path_names_its_loop_local_and_indexed_read.c";

uint32 f(const uint8 * const input) {
    views input[0..4];
    ensures true;
} by {
    step_until(loop(0).entry);
    loop {
        decreases 4 - i;
        invariant i <= 4u64 and to_integer(h) <= to_integer(i);
        maintain by {
            step();
            step();
        }
    }
}
```

```expect
fail: [not (input[i] as int32) >= 48]
```
