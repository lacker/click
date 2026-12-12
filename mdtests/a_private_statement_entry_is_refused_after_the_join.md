# A point reached in one arm is unavailable after the join

```c filename=join.c
int g(int c) {
    int r;
    r = 1;
    if (c) { r = 2; }
    return r;
}
```

```click
verifying "join.c";
int32 g(int32 c) {
    ensures result == 1 or result == 2;
} by {
    step(); step();
    branch {
        true => { let m = region(3).entry; step(); }
        false => { }
    }
    have at(region(3).entry, r) == 1 by close();
    step_until(function.exit);
    close();
}
```

```expect
fail: `statement(2).statement(0).entry` was recorded inside one arm of a branch, so it is not available after the arms join; read it inside that arm, or state what you need there as a fact both arms prove
```
