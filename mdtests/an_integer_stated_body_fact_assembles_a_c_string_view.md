# An Integer-stated body fact for a C string view

A C string view `cstr_at(p, len)` is assembled from a local buffer's bytes
when the proof holds each of its body facts, among them
`forall (k: uint64) { 0u64 <= k and k < len + 1u64 implies defined(p[k]) }`,
read with C's `uint64` addition. A sidecar's arithmetic is Integer, so the
same fact written there reads `to_integer(k) < to_integer(len) + 1`. Below,
`len` is `n as uint64`, a value the proof knows only through `n == 2`. The
Integer fact states the C one once `len + 1u64` stays in range, which
`n as uint64 + 1 <= 18446744073709551615` gives. The proof folds the
view at that length, lends it to the variadic call through the stated
`string_arg` and `string_size` equalities, then takes its bytes back.

```c filename=integer_stated_cstr.c
int snprintf(char *buf, unsigned long size, const char *fmt, ...);

int copy_name(char *buf, int n)
{
	char tmp[3];
	tmp[0] = 'a';
	tmp[1] = 'b';
	tmp[2] = '\0';
	return snprintf(buf, 8, "%s", tmp);
}
```

```click
import click::c::stdio;
import click::c::string;
target "x86_64-unknown-linux-gnu";
mode "kernel";
verifying "integer_stated_cstr.c";

int32 copy_name(char buf[], int32 n) {
    requires n == 2;
    owns buf[0..8];
    ensures result == n;
} by {
    step();
    step();
    step();
    step();
    have n as uint64 + 1 <= 18446744073709551615;
    have forall (k: uint64) { 0u64 <= k and k < 2u64 implies tmp[k] != 0u8 } by { enumerate(); }
    have forall (k: uint64) { 0u64 <= k and k < 3u64 implies defined(tmp[k]) } by { enumerate(); }
    have forall (k: uint64) { 0u64 <= k and k < n as uint64 implies tmp[k] != 0u8 } by {
        intro() {
            intro() {
                have k < 2u64 by { close(); }
                instantiate(forall (k: uint64) { 0u64 <= k and k < 2u64 implies tmp[k] != 0u8 }, k);
                close();
            }
        }
    }
    have forall (k: uint64) { 0u64 <= k and k < n as uint64 + 1u64 implies defined(tmp[k]) } by {
        intro() {
            intro() {
                have k < 3u64 by { close(); }
                instantiate(forall (k: uint64) { 0u64 <= k and k < 3u64 implies defined(tmp[k]) }, k);
                close();
            }
        }
    }
    have stdio::buffer_fields(copy_name.string_literal(0), 2u64, 0, List<VarArg>::Nil, List<uint64>::Nil, 0, false, 0u64, 0u64) == List<PrintField>::Nil by { close(); }
    have stdio::buffer_fields(copy_name.string_literal(0), 1u64, 1,
        List<VarArg>::Cons(VarArg::CharPtr(tmp as (const uint8 *)), List<VarArg>::Nil),
        List<uint64>::Cons(n as uint64, List<uint64>::Nil), 1, true, 0u64, 0u64) ==
        List<PrintField>::Cons(PrintField::String(tmp as (const uint8 *), n as uint64), List<PrintField>::Nil) by { close(); }
    have stdio::buffer_fields(copy_name.string_literal(0), 0u64, 2,
        List<VarArg>::Cons(VarArg::CharPtr(tmp as (const uint8 *)), List<VarArg>::Nil),
        List<uint64>::Cons(n as uint64, List<uint64>::Nil), 1, false, 0u64, 0u64) ==
        List<PrintField>::Cons(PrintField::String(tmp as (const uint8 *), n as uint64), List<PrintField>::Nil) by { close(); }
    have stdio::output_size(List<PrintField>::Cons(PrintField::String(tmp as (const uint8 *), n as uint64), List<PrintField>::Nil)) == n as uint64 by { close(); }
    have stdio::string_arg(List<VarArg>::Cons(VarArg::CharPtr(tmp as (const uint8 *)), List<VarArg>::Nil), 0) == tmp as (const uint8 *) by { close(); }
    have stdio::string_size(List<uint64>::Cons(n as uint64, List<uint64>::Nil), 0) == n as uint64 by { close(); }
    have separate(memory(tmp[0u64..n as uint64 + 1u64]), memory((copy_name.string_literal(0) as (uint8 *))[0..3]) * memory(buf[0..8])) by { close(); }
    have tmp[n as uint64] == 0u8 by { close(); }
    fold(string::cstr_at(tmp as (const uint8 *), n as uint64));
    step(snprintf, { n: 2u64, count: 1, lengths: List<uint64>::Cons(n as uint64, List<uint64>::Nil), fields: List<PrintField>::Cons(PrintField::String(tmp as (const uint8 *), n as uint64), List<PrintField>::Nil) });
    unfold(string::cstr_at(tmp as (const uint8 *), n as uint64));
}
```

```expect
pass
```
