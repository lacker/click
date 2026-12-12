# Two arm-local aliases with the same name do not escape the join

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
        true => { step(); let m = region(5).entry; }
        false => { let m = region(2).exit; }
    }
    have at(m, r) >= 1 by close();
    step_until(function.exit);
    close();
}
```

```expect
fail: unknown point name `m`
```
