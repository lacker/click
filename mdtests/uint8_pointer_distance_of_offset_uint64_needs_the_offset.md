# The pointer-distance axiom gives only the written offset

`integer::uint8_pointer_distance_of_offset_uint64(p, e, 6u64)` requires
`e == p + 6u64`. With `e == p + 5u64` its premise does not hold, so it cannot
supply a distance of 6.

```c filename=uint8_pointer_distance_of_offset_uint64_needs_the_offset.c
long distance(const unsigned char *p, const unsigned char *e) {
    return e - p;
}
```

```click
verifying "uint8_pointer_distance_of_offset_uint64_needs_the_offset.c";
import click::integer;

int64 distance(const uint8 *p, const uint8 *e) {
    requires p != 0 and e != 0;
    requires same_allocation(p, e);
    requires e == p + 5u64;
    ensures result == 6i64;
} by {
    apply(integer::uint8_pointer_distance_of_offset_uint64(p, e, 6u64));
}
```

```expect
fail: requirement 3 `q == (p + k)` with p = p, q = e, k = 6u64 instantiates to e == (p + 6u64)
```
