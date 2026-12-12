# `snprintf` counts characters that do not fit

The buffer holds one digit and a terminator, while the return value is the full three-digit length.

```c filename=out.c
int snprintf(char *buffer, unsigned long size, const char *format, ...);
int run(char *buf) { return snprintf(buf, 2, "%u", 123u); }
```
```click
import click::c::stdio;
import click::c::string;
verifying "out.c";

int run(char buf[]) {
    owns buf[0..2];
    ensures result == 3;
} by {
    have run.string_literal(0)[0] == 37 by { close(); }
    have run.string_literal(0)[1] == 117 by { close(); }
    have stdio::buffer_fields(run.string_literal(0), 2u64, 0, List<VarArg>::Nil, List<uint64>::Nil, 0, false, 0u64, 0u64) == List<PrintField>::Nil by { close(); }
    have stdio::buffer_fields(run.string_literal(0), 1u64, 1, List<VarArg>::Cons(VarArg::UInt(123u32), List<VarArg>::Nil), List<uint64>::Nil, 0, true, 0u64, 0u64) == List<PrintField>::Cons(PrintField::Unsigned(123u32, 0u64, 0u64), List<PrintField>::Nil) by { close(); }
    have stdio::buffer_fields(run.string_literal(0), 0u64, 2, List<VarArg>::Cons(VarArg::UInt(123u32), List<VarArg>::Nil), List<uint64>::Nil, 0, false, 0u64, 0u64) == List<PrintField>::Cons(PrintField::Unsigned(123u32, 0u64, 0u64), List<PrintField>::Nil) by { close(); }
    have stdio::decimal_length(123u64) == 3u64 by { apply(stdio::decimal_length_eq_3(123u64)); }
    have stdio::print_length(PrintField::Unsigned(123u32, 0u64, 0u64)) == 3u64 by { close(); }
    have stdio::output_size(List<PrintField>::Cons(PrintField::Unsigned(123u32, 0u64, 0u64), List<PrintField>::Nil)) == 3u64 by { close(); }
    step(snprintf, {
        n: 2u64,
        count: 0,
        lengths: List<uint64>::Nil,
        fields: List<PrintField>::Cons(PrintField::Unsigned(123u32, 0u64, 0u64), List<PrintField>::Nil)
    });
}
```

```expect
pass
```
