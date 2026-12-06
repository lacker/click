# A stored pointer advanced by one is not its entry value plus two

A cursor kept in memory, `*o`, advances by one element, so the pointer
comparison `o[0] == old(o[0]) + 2u64` does not hold at return.

```c filename=a_stored_pointer_advanced_by_one_is_not_its_entry_value_plus_two.c
void advance(unsigned char **o) {
    *o = *o + 1;
}
```

```click
verifying "a_stored_pointer_advanced_by_one_is_not_its_entry_value_plus_two.c";

void advance(uint8 **o) {
    owns o[0..1];
    owns o[0][0..3];
    ensures o[0] == old(o[0]) + 2u64;
}
```

```expect
fail: left side evaluated to o[0], right side evaluated to byte_offset(old(o[0]), 2)
```
