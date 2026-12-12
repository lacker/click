# An alias names the state after the first store

```c filename=a_point_alias_after_a_store.c
int32 set_twice(int32 x) {
    x = 1;
    x = 2;
    return x;
}
```

```click
verifying "a_point_alias_after_a_store.c";

int32 set_twice(int32 x) {
    ensures result == 2 by {
        step();
        let after_first_write = statement(0).exit;
        have at(after_first_write, x) == 1;
    }
}
```

```expect
pass
```
