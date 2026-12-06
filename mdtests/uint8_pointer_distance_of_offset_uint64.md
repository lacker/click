# The distance of a pointer formed by an offset is that offset

`integer::uint8_pointer_distance_of_offset_uint64(p, q, k)` gives
`to_integer(q - p) == to_integer(k)` for two byte pointers into one allocation
where `q == p + k`. Pointer equality relates the two addresses, not the
element coordinates the subtraction reads, so the checker cannot derive this
distance from `e == p + 6u64` alone.

```c filename=uint8_pointer_distance_of_offset_uint64.c
long distance(const unsigned char *p, const unsigned char *e) {
    return e - p;
}
```

```click
verifying "uint8_pointer_distance_of_offset_uint64.c";
import click::integer;

int64 distance(const uint8 *p, const uint8 *e) {
    requires p != 0 and e != 0;
    requires same_allocation(p, e);
    requires e == p + 6u64;
    ensures result == 6i64;
} by {
    apply(integer::uint8_pointer_distance_of_offset_uint64(p, e, 6u64));
}
```

```expect
pass
```
