# A theorem argument on a thrown exit cannot name a return value

```c filename=throw_result.c
int helper(int x) { return x; }
int caller(int x) {
    int y = helper(x);
    return y;
}
```

```click
verifying "throw_result.c";

theorem positive_seven(x: int32) {
    requires x == 7;
    ensures x > 0;
}

int helper(int x) throws int32 {
    ensures result == x;
    exceptional ensures exception == 7;
}

int caller(int x) throws int32 {
    ensures result == x;
    exceptional ensures exception > 0;
} by {
    step();
    outcomes {
        returned => {
            step();
            step();
            close();
        }
        threw => {
            apply(positive_seven(result));
            close();
        }
    }
}
```

```expect
fail: unbound variable `result`
```
