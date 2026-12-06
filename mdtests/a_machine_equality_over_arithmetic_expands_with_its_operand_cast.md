# A machine equality over arithmetic expands with its operand cast

`unfold(two(size))` gives the `uint64` equality
`two(size) == 1u64 + (if size < 10u64 { 0u64 } else { 1u64 })` between C
words. A comparison whose operand does arithmetic reads as an exact Integer
comparison, so the expansion of the `close()` that rewrites by it writes the
sum converted to its own type, `(1u64 + ...) as uint64`, which reads back as
that same machine equality. Written bare, the sum read as Integer arithmetic,
and the expanded `rewrite` cited an equality that was not available.

```c filename=a_machine_equality_over_arithmetic_expands_with_its_operand_cast.c
unsigned long f(unsigned long size) { return size; }
```

```click
verifying "a_machine_equality_over_arithmetic_expands_with_its_operand_cast.c";

function two(v: uint64) -> uint64 {
    1u64 + (if v < 10u64 { 0u64 } else { 1u64 })
}

uint64 f(uint64 size) {
    ensures result == size;
} by {
    have two(size) <= 20u64 by {
        unfold(two(size));
        have two(size) <= 20u64;
        close();
    }
    step_until(function.exit);
}
```

```expect
pass
```
