# An unknown point name is diagnosed directly

```c filename=an_unknown_point_alias_is_refused.c
int32 identity(int32 x) {
    return x;
}
```

```click
verifying "an_unknown_point_alias_is_refused.c";

int32 identity(int32 x) {
    ensures result == at(start, x);
}
```

```expect
fail: unknown program point `start`
```
