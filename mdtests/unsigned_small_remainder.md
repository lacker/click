# Unsigned reduction preserves a small dividend

The native strict bound excludes zero divisors and retains full-width unsigned
values. Adler32 byte lanes satisfy this bound before reduction by 65521.

```c filename=test.c
unsigned int reduce_lane(unsigned int value) { return value % 65521u; }
```

```click
import click::integer;

verifying "test.c";
theorem byte_lane(value: uint32) {
    requires value <= 255u32;
    ensures value % 65521u32 == value by {
        have value < 65521u32 by { deduce(value <= 255u32); }
        apply(integer::uint32_rem_eq_self_of_lt(value, 65521u32));
    }
    ensures to_integer(value % 65521u32) == to_integer(value) by {
        have value < 65521u32 by { deduce(value <= 255u32); }
        apply(integer::uint32_rem_eq_self_of_lt(value, 65521u32));
        rewrite(value % 65521u32, value);
        deduce();
    }
}
theorem full_width(value: uint32) {
    requires value < 4294967295u32;
    ensures value % 4294967295u32 == value by {
        apply(integer::uint32_rem_eq_self_of_lt(value, 4294967295u32));
    }
}
uint32 reduce_lane(uint32 value) {
    requires value <= 255u32;
    ensures result == value;
} by {
    step_until(function.exit);
    apply(byte_lane(value));
    close();
}
```

```expect
pass
```
