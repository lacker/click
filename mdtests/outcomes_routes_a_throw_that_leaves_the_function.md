# `outcomes` routes a throw that leaves the function

At a maybe-throwing call outside any `try`, `outcomes` splits the call's
two successors. The `threw` arm starts at the exceptional function exit.
The `returned` arm starts after the call and continues into the second call's
own nested `outcomes`.
Each arm proves the claims its paths owe. The two exceptional exits use
a bare rewrite and theorem application on the thrown value.

```c filename=outcomes_routes_a_throw_that_leaves_the_function.c
int32 helper(int32 x) { return x; }
int32 caller(int32 x) {
    int32 y = helper(x);
    int32 z = helper(y);
    return z;
}
```

```click
verifying "outcomes_routes_a_throw_that_leaves_the_function.c";

theorem positive_seven(x: int32) {
    requires x == 7;
    ensures x > 0;
}

int32 helper(int32 x) throws int32 {
    ensures result == x;
    exceptional ensures exception == 7;
}

int32 caller(int32 x) throws int32 {
    ensures result == x;
    exceptional ensures exception > 0;
} by {
    step();
    outcomes {
        returned => {
            step();
            step();
            outcomes {
                returned => {
                    step();
                    step();
                    close();
                }
                threw => {
                    rewrite(exception, 7);
                    close();
                }
            }
        }
        threw => {
            apply(positive_seven(exception));
            close();
        }
    }
}
```

```expect
pass
```
