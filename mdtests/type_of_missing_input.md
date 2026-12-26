# A type projection cannot name a producer

The projection depends on a named input captured at entry. An earlier output
has no such authority.

```c filename=type_of_missing_input.c
void f(int *p) {}
```

```click
verifying "type_of_missing_input.c";
resource cell(p: int32*) {
    field v: int32;
    owns *p;
    fact *p == v;
}
void f(int *p) {
    produces previous: cell(p);
    produces copied: type_of(previous);
}
```

```expect
fail: type_of requires an earlier resource input `previous`
```
