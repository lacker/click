# An outer join cannot restore a point dropped at the inner join

```c filename=join.c
int g(int c, int d) {
    int r;
    r = 1;
    if (c) {
        if (d) { r = 2; }
    }
    return r;
}
```

```click
verifying "join.c";
int32 g(int32 c, int32 d) {
    ensures result == 1 or result == 2;
} by {
    step(); step();
    branch {
        true => {
            branch {
                true => { let m = region(4).entry; step(); }
                false => { }
            }
        }
        false => { }
    }
    have at(region(4).entry, r) == 1 by close();
    step_until(function.exit);
    close();
}
```

```expect
fail: `statement(2).statement(0).statement(0).entry` was recorded inside one arm of a branch, so it is not available after the arms join; read it inside that arm, or state what you need there as a fact both arms prove
```
