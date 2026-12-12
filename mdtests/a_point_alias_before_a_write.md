# A point alias names the state before a write

```c filename=a_point_alias_before_a_write.c
int32 bump(int32* p) {
    p[0] = p[0] + 1;
    return 0;
}
```

```click
verifying "a_point_alias_before_a_write.c";

int32 bump(int32* p) {
    owns p[0..1];
    requires p[0] < 2147483647;
    ensures p[0] == old(p[0]) + 1;
} by {
    let before_write = region(0).entry;
    step();
    have p[0] == at(before_write, p[0]) + 1;
}
```

```expect
pass
```
