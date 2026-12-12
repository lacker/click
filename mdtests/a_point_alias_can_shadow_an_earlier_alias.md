# A later point binding can shadow an earlier one

```c filename=a_point_alias_can_shadow_an_earlier_alias.c
int32 identity(int32 x) {
    return x;
}
```

```click
verifying "a_point_alias_can_shadow_an_earlier_alias.c";

int32 identity(int32 x) {
    ensures result == x by {
        let start = function.entry;
        let start = region(0).entry;
        have at(start, x) == x;
    }
}
```

```expect
pass
```
