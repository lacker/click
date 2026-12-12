# The loop head names an earlier value after a long body

The forty statements after the decrement push the old value out of the recent statement history. The diagnostic can still name it at the loop head.

```c filename=the_loop_head_names_a_value_after_a_long_body.c
int count_down(int n) {
    int k = n;
    int t = 0;
    while (k > 0) {
        k = k - 1;
        t = 0;
        t = 1;
        t = 2;
        t = 3;
        t = 4;
        t = 5;
        t = 6;
        t = 7;
        t = 8;
        t = 9;
        t = 10;
        t = 11;
        t = 12;
        t = 13;
        t = 14;
        t = 15;
        t = 16;
        t = 17;
        t = 18;
        t = 19;
        t = 20;
        t = 21;
        t = 22;
        t = 23;
        t = 24;
        t = 25;
        t = 26;
        t = 27;
        t = 28;
        t = 29;
        t = 30;
        t = 31;
        t = 32;
        t = 33;
        t = 34;
        t = 35;
        t = 36;
        t = 37;
        t = 38;
        t = 39;
    }
    return k;
}
```

```click
verifying "the_loop_head_names_a_value_after_a_long_body.c";
int32 count_down(int32 n) {
    requires n >= 0;
    ensures result == 0;
} by {
    step_until(loop(0).entry);
    loop {
        decreases k;
        invariant k >= 0;
        invariant k == n;
        maintain by {
            step_until(loop.back_edge);
        }
    }
}
```

```expect
fail: to_integer(at(loop(0).head, k) - 1) == n
```
