# An advanced stored pointer compares with its entry value

A cursor kept in memory, `*o`, advances by one element. The postcondition
`o[0] == old(o[0]) + 1u64` compares two pointers: the stored pointer after the
call and the stored pointer at entry, offset by one element. It used to be
elaborated as an Integer comparison,
`to_integer(o[0]) == to_integer(old(o[0])) + to_integer(1u64)`, which
contract closing could not evaluate.

```c filename=an_advanced_stored_pointer_compares_with_its_entry_value.c
void advance(unsigned char **o) {
    *o = *o + 1;
}
```

```click
verifying "an_advanced_stored_pointer_compares_with_its_entry_value.c";

void advance(uint8 **o) {
    owns o[0..1];
    owns o[0][0..3];
    ensures o[0] == old(o[0]) + 1u64;
}
```

```expect
pass
```
