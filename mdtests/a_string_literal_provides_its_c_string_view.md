# A string literal provides its C-string view

A string literal is a read-only array that holds its bytes and a terminator
(C11 6.4.5p6), so it is a C string by construction. A call whose contract
views `click::c::string::cstr_at(p, _)` for a pointer into a literal takes the view
from the literal itself: the literal's bytes decide the resource's body facts
and fix its `len`, and nothing can write them, so the view is read authority
the caller always has, never a borrow.

The `strlen` calls take the view directly. For `%s`, the variadic contract
views the pointer returned by `string_arg` at the length returned by
`string_size`. The proofs identify those two values and show the body
facts at that pointer, including the defined bytes through the terminator.

```c filename=literal_views.c
int snprintf(char *buf, unsigned long size, const char *fmt, ...);
unsigned long strlen(const char *s);

unsigned long measured(void)
{
	return strlen("abc");
}

unsigned long tail(void)
{
	return strlen("abc" + 1);
}

int unit(char *buf)
{
	return snprintf(buf, 8, "%s", "kB");
}

int separator(char *buf, int no_space)
{
	return snprintf(buf, 8, "%s", no_space ? "" : " ");
}

int prefix(char *buf, int i)
{
	static const char *const units_10[] = { "", "k", "M" };

	return snprintf(buf, 8, "%s", units_10[i]);
}
```

```click
import click::c::stdio;
target "x86_64-unknown-linux-gnu";
mode "kernel";
verifying "literal_views.c";

uint64 measured() {
    ensures result == 3u64;
}

uint64 tail() {
    ensures result == 2u64;
}

int32 unit(char buf[]) {
    owns buf[0..8];
    ensures result == 2;
} by {
    have stdio::buffer_fields(unit.string_literal(0), 2u64, 0, List<VarArg>::Nil, List<uint64>::Nil, 0, false, 0u64, 0u64) == List<PrintField>::Nil by { close(); }
    have stdio::buffer_fields(unit.string_literal(0), 1u64, 1,
        List<VarArg>::Cons(VarArg::CharPtr(unit.string_literal(1) as (const uint8 *)), List<VarArg>::Nil),
        List<uint64>::Cons(2u64, List<uint64>::Nil), 1, true, 0u64, 0u64) ==
        List<PrintField>::Cons(PrintField::String(unit.string_literal(1) as (const uint8 *), 2u64), List<PrintField>::Nil) by { close(); }
    have stdio::buffer_fields(unit.string_literal(0), 0u64, 2,
        List<VarArg>::Cons(VarArg::CharPtr(unit.string_literal(1) as (const uint8 *)), List<VarArg>::Nil),
        List<uint64>::Cons(2u64, List<uint64>::Nil), 1, false, 0u64, 0u64) ==
        List<PrintField>::Cons(PrintField::String(unit.string_literal(1) as (const uint8 *), 2u64), List<PrintField>::Nil) by { close(); }
    have stdio::string_arg(List<VarArg>::Cons(VarArg::CharPtr(unit.string_literal(1) as (const uint8 *)), List<VarArg>::Nil), 0) == unit.string_literal(1) as (const uint8 *) by { close(); }
    have stdio::string_size(List<uint64>::Cons(2u64, List<uint64>::Nil), 0) == 2u64 by { close(); }
    have forall (k: uint64) { 0u64 <= k and k < stdio::string_size(List<uint64>::Cons(2u64, List<uint64>::Nil), 0) implies
        stdio::string_arg(List<VarArg>::Cons(VarArg::CharPtr(unit.string_literal(1) as (const uint8 *)), List<VarArg>::Nil), 0)[k] != 0u8 } by {
        rewrite(stdio::string_arg(List<VarArg>::Cons(VarArg::CharPtr(unit.string_literal(1) as (const uint8 *)), List<VarArg>::Nil), 0), unit.string_literal(1) as (const uint8 *));
            rewrite(stdio::string_size(List<uint64>::Cons(2u64, List<uint64>::Nil), 0), 2u64);
        enumerate();
    }
    have stdio::string_arg(List<VarArg>::Cons(VarArg::CharPtr(unit.string_literal(1) as (const uint8 *)), List<VarArg>::Nil), 0)[stdio::string_size(List<uint64>::Cons(2u64, List<uint64>::Nil), 0)] == 0u8 by {
        rewrite(stdio::string_arg(List<VarArg>::Cons(VarArg::CharPtr(unit.string_literal(1) as (const uint8 *)), List<VarArg>::Nil), 0), unit.string_literal(1) as (const uint8 *));
        rewrite(stdio::string_size(List<uint64>::Cons(2u64, List<uint64>::Nil), 0), 2u64);
        close();
    }
    have defined(stdio::string_arg(List<VarArg>::Cons(VarArg::CharPtr(unit.string_literal(1) as (const uint8 *)), List<VarArg>::Nil), 0)[0u64]) by { close(); }
    have defined(stdio::string_arg(List<VarArg>::Cons(VarArg::CharPtr(unit.string_literal(1) as (const uint8 *)), List<VarArg>::Nil), 0)[1u64]) by {
        rewrite(stdio::string_arg(List<VarArg>::Cons(VarArg::CharPtr(unit.string_literal(1) as (const uint8 *)), List<VarArg>::Nil), 0) + 1u64, unit.string_literal(1) as (const uint8 *) + 1u64);
        close();
    }
    have defined(stdio::string_arg(List<VarArg>::Cons(VarArg::CharPtr(unit.string_literal(1) as (const uint8 *)), List<VarArg>::Nil), 0)[2u64]) by {
        rewrite(stdio::string_arg(List<VarArg>::Cons(VarArg::CharPtr(unit.string_literal(1) as (const uint8 *)), List<VarArg>::Nil), 0) + 2u64, unit.string_literal(1) as (const uint8 *) + 2u64);
        close();
    }
    have forall (k: uint64) { 0u64 <= k and k < 3u64 implies
        defined(stdio::string_arg(List<VarArg>::Cons(VarArg::CharPtr(unit.string_literal(1) as (const uint8 *)), List<VarArg>::Nil), 0)[k]) } by { enumerate(); }
    have forall (k: uint64) { 0u64 <= k and to_integer(k) < to_integer(stdio::string_size(List<uint64>::Cons(2u64, List<uint64>::Nil), 0) + 1u64) implies
        defined(stdio::string_arg(List<VarArg>::Cons(VarArg::CharPtr(unit.string_literal(1) as (const uint8 *)), List<VarArg>::Nil), 0)[k]) } by {
        intro() { intro() {
            have k < 3u64 by { close(); }
            instantiate(forall (k: uint64) { 0u64 <= k and k < 3u64 implies
                defined(stdio::string_arg(List<VarArg>::Cons(VarArg::CharPtr(unit.string_literal(1) as (const uint8 *)), List<VarArg>::Nil), 0)[k]) }, k);
            close();
        } }
    }
    step(snprintf, { n: 2u64, count: 1, lengths: List<uint64>::Cons(2u64, List<uint64>::Nil), fields: List<PrintField>::Cons(PrintField::String(unit.string_literal(1) as (const uint8 *), 2u64), List<PrintField>::Nil) });
}

int32 separator(char buf[], int32 no_space) {
    owns buf[0..8];
    ensures (no_space != 0 and result == 0) or (no_space == 0 and result == 1);
} by {
    if no_space != 0 {
        have stdio::buffer_fields(separator.string_literal(0), 2u64, 0, List<VarArg>::Nil, List<uint64>::Nil, 0, false, 0u64, 0u64) == List<PrintField>::Nil by { close(); }
        have stdio::buffer_fields(separator.string_literal(0), 1u64, 1,
            List<VarArg>::Cons(VarArg::CharPtr(separator.string_literal(1) as (const uint8 *)), List<VarArg>::Nil),
            List<uint64>::Cons(0u64, List<uint64>::Nil), 1, true, 0u64, 0u64) ==
            List<PrintField>::Cons(PrintField::String(separator.string_literal(1) as (const uint8 *), 0u64), List<PrintField>::Nil) by { close(); }
        have stdio::buffer_fields(separator.string_literal(0), 0u64, 2,
            List<VarArg>::Cons(VarArg::CharPtr(separator.string_literal(1) as (const uint8 *)), List<VarArg>::Nil),
            List<uint64>::Cons(0u64, List<uint64>::Nil), 1, false, 0u64, 0u64) ==
            List<PrintField>::Cons(PrintField::String(separator.string_literal(1) as (const uint8 *), 0u64), List<PrintField>::Nil) by { close(); }
        have stdio::string_arg(List<VarArg>::Cons(VarArg::CharPtr(separator.string_literal(1) as (const uint8 *)), List<VarArg>::Nil), 0) == separator.string_literal(1) as (const uint8 *) by { close(); }
        have stdio::string_size(List<uint64>::Cons(0u64, List<uint64>::Nil), 0) == 0u64 by { close(); }
        have forall (k: uint64) { 0u64 <= k and k < stdio::string_size(List<uint64>::Cons(0u64, List<uint64>::Nil), 0) implies
            stdio::string_arg(List<VarArg>::Cons(VarArg::CharPtr(separator.string_literal(1) as (const uint8 *)), List<VarArg>::Nil), 0)[k] != 0u8 } by {
            rewrite(stdio::string_arg(List<VarArg>::Cons(VarArg::CharPtr(separator.string_literal(1) as (const uint8 *)), List<VarArg>::Nil), 0), separator.string_literal(1) as (const uint8 *));
                rewrite(stdio::string_size(List<uint64>::Cons(0u64, List<uint64>::Nil), 0), 0u64);
            intro() { intro() { have false by { deduce(k < 0u64); } close(); } }
        }
        have stdio::string_arg(List<VarArg>::Cons(VarArg::CharPtr(separator.string_literal(1) as (const uint8 *)), List<VarArg>::Nil), 0)[stdio::string_size(List<uint64>::Cons(0u64, List<uint64>::Nil), 0)] == 0u8 by {
            rewrite(stdio::string_arg(List<VarArg>::Cons(VarArg::CharPtr(separator.string_literal(1) as (const uint8 *)), List<VarArg>::Nil), 0), separator.string_literal(1) as (const uint8 *));
            rewrite(stdio::string_size(List<uint64>::Cons(0u64, List<uint64>::Nil), 0), 0u64);
            close();
        }
        have defined(stdio::string_arg(List<VarArg>::Cons(VarArg::CharPtr(separator.string_literal(1) as (const uint8 *)), List<VarArg>::Nil), 0)[0u64]) by { close(); }
        have forall (k: uint64) { 0u64 <= k and k < 1u64 implies
            defined(stdio::string_arg(List<VarArg>::Cons(VarArg::CharPtr(separator.string_literal(1) as (const uint8 *)), List<VarArg>::Nil), 0)[k]) } by { enumerate(); }
        have forall (k: uint64) { 0u64 <= k and to_integer(k) < to_integer(stdio::string_size(List<uint64>::Cons(0u64, List<uint64>::Nil), 0) + 1u64) implies
            defined(stdio::string_arg(List<VarArg>::Cons(VarArg::CharPtr(separator.string_literal(1) as (const uint8 *)), List<VarArg>::Nil), 0)[k]) } by {
            intro() { intro() {
                have k < 1u64 by { close(); }
                instantiate(forall (k: uint64) { 0u64 <= k and k < 1u64 implies
                    defined(stdio::string_arg(List<VarArg>::Cons(VarArg::CharPtr(separator.string_literal(1) as (const uint8 *)), List<VarArg>::Nil), 0)[k]) }, k);
                close();
            } }
        }
        step(snprintf, { n: 2u64, count: 1, lengths: List<uint64>::Cons(0u64, List<uint64>::Nil), fields: List<PrintField>::Cons(PrintField::String(separator.string_literal(1) as (const uint8 *), 0u64), List<PrintField>::Nil) });
        step_until(function.exit); close();
    } else {
        have stdio::buffer_fields(separator.string_literal(0), 2u64, 0, List<VarArg>::Nil, List<uint64>::Nil, 0, false, 0u64, 0u64) == List<PrintField>::Nil by { close(); }
        have stdio::buffer_fields(separator.string_literal(0), 1u64, 1,
            List<VarArg>::Cons(VarArg::CharPtr(separator.string_literal(2) as (const uint8 *)), List<VarArg>::Nil),
            List<uint64>::Cons(1u64, List<uint64>::Nil), 1, true, 0u64, 0u64) ==
            List<PrintField>::Cons(PrintField::String(separator.string_literal(2) as (const uint8 *), 1u64), List<PrintField>::Nil) by { close(); }
        have stdio::buffer_fields(separator.string_literal(0), 0u64, 2,
            List<VarArg>::Cons(VarArg::CharPtr(separator.string_literal(2) as (const uint8 *)), List<VarArg>::Nil),
            List<uint64>::Cons(1u64, List<uint64>::Nil), 1, false, 0u64, 0u64) ==
            List<PrintField>::Cons(PrintField::String(separator.string_literal(2) as (const uint8 *), 1u64), List<PrintField>::Nil) by { close(); }
        have stdio::string_arg(List<VarArg>::Cons(VarArg::CharPtr(separator.string_literal(2) as (const uint8 *)), List<VarArg>::Nil), 0) == separator.string_literal(2) as (const uint8 *) by { close(); }
        have stdio::string_size(List<uint64>::Cons(1u64, List<uint64>::Nil), 0) == 1u64 by { close(); }
        have forall (k: uint64) { 0u64 <= k and k < stdio::string_size(List<uint64>::Cons(1u64, List<uint64>::Nil), 0) implies
            stdio::string_arg(List<VarArg>::Cons(VarArg::CharPtr(separator.string_literal(2) as (const uint8 *)), List<VarArg>::Nil), 0)[k] != 0u8 } by {
            rewrite(stdio::string_arg(List<VarArg>::Cons(VarArg::CharPtr(separator.string_literal(2) as (const uint8 *)), List<VarArg>::Nil), 0), separator.string_literal(2) as (const uint8 *));
                rewrite(stdio::string_size(List<uint64>::Cons(1u64, List<uint64>::Nil), 0), 1u64);
            enumerate();
        }
        have stdio::string_arg(List<VarArg>::Cons(VarArg::CharPtr(separator.string_literal(2) as (const uint8 *)), List<VarArg>::Nil), 0)[stdio::string_size(List<uint64>::Cons(1u64, List<uint64>::Nil), 0)] == 0u8 by {
            rewrite(stdio::string_arg(List<VarArg>::Cons(VarArg::CharPtr(separator.string_literal(2) as (const uint8 *)), List<VarArg>::Nil), 0), separator.string_literal(2) as (const uint8 *));
            rewrite(stdio::string_size(List<uint64>::Cons(1u64, List<uint64>::Nil), 0), 1u64);
            close();
        }
        have defined(stdio::string_arg(List<VarArg>::Cons(VarArg::CharPtr(separator.string_literal(2) as (const uint8 *)), List<VarArg>::Nil), 0)[0u64]) by { close(); }
        have defined(stdio::string_arg(List<VarArg>::Cons(VarArg::CharPtr(separator.string_literal(2) as (const uint8 *)), List<VarArg>::Nil), 0)[1u64]) by {
            rewrite(stdio::string_arg(List<VarArg>::Cons(VarArg::CharPtr(separator.string_literal(2) as (const uint8 *)), List<VarArg>::Nil), 0) + 1u64, separator.string_literal(2) as (const uint8 *) + 1u64);
            close();
        }
        have forall (k: uint64) { 0u64 <= k and k < 2u64 implies
            defined(stdio::string_arg(List<VarArg>::Cons(VarArg::CharPtr(separator.string_literal(2) as (const uint8 *)), List<VarArg>::Nil), 0)[k]) } by { enumerate(); }
        have forall (k: uint64) { 0u64 <= k and to_integer(k) < to_integer(stdio::string_size(List<uint64>::Cons(1u64, List<uint64>::Nil), 0) + 1u64) implies
            defined(stdio::string_arg(List<VarArg>::Cons(VarArg::CharPtr(separator.string_literal(2) as (const uint8 *)), List<VarArg>::Nil), 0)[k]) } by {
            intro() { intro() {
                have k < 2u64 by { close(); }
                instantiate(forall (k: uint64) { 0u64 <= k and k < 2u64 implies
                    defined(stdio::string_arg(List<VarArg>::Cons(VarArg::CharPtr(separator.string_literal(2) as (const uint8 *)), List<VarArg>::Nil), 0)[k]) }, k);
                close();
            } }
        }
        step(snprintf, { n: 2u64, count: 1, lengths: List<uint64>::Cons(1u64, List<uint64>::Nil), fields: List<PrintField>::Cons(PrintField::String(separator.string_literal(2) as (const uint8 *), 1u64), List<PrintField>::Nil) });
        step_until(function.exit); close();
    }
}

int32 prefix(char buf[], int32 i) {
    requires i == 1;
    owns buf[0..8];
    ensures result == 1;
} by {
    step_until(call(snprintf, 0).entry);
    have stdio::buffer_fields(prefix.string_literal(3), 2u64, 0, List<VarArg>::Nil, List<uint64>::Nil, 0, false, 0u64, 0u64) == List<PrintField>::Nil by { close(); }
    have stdio::buffer_fields(prefix.string_literal(3), 1u64, 1,
        List<VarArg>::Cons(VarArg::CharPtr(prefix.string_literal(1) as (const uint8 *)), List<VarArg>::Nil),
        List<uint64>::Cons(1u64, List<uint64>::Nil), 1, true, 0u64, 0u64) ==
        List<PrintField>::Cons(PrintField::String(prefix.string_literal(1) as (const uint8 *), 1u64), List<PrintField>::Nil) by { close(); }
    have stdio::buffer_fields(prefix.string_literal(3), 0u64, 2,
        List<VarArg>::Cons(VarArg::CharPtr(prefix.string_literal(1) as (const uint8 *)), List<VarArg>::Nil),
        List<uint64>::Cons(1u64, List<uint64>::Nil), 1, false, 0u64, 0u64) ==
        List<PrintField>::Cons(PrintField::String(prefix.string_literal(1) as (const uint8 *), 1u64), List<PrintField>::Nil) by { close(); }
    have stdio::string_arg(List<VarArg>::Cons(VarArg::CharPtr(prefix.string_literal(1) as (const uint8 *)), List<VarArg>::Nil), 0) == prefix.string_literal(1) as (const uint8 *) by { close(); }
    have stdio::string_size(List<uint64>::Cons(1u64, List<uint64>::Nil), 0) == 1u64 by { close(); }
    have forall (k: uint64) { 0u64 <= k and k < stdio::string_size(List<uint64>::Cons(1u64, List<uint64>::Nil), 0) implies
        stdio::string_arg(List<VarArg>::Cons(VarArg::CharPtr(prefix.string_literal(1) as (const uint8 *)), List<VarArg>::Nil), 0)[k] != 0u8 } by {
        rewrite(stdio::string_arg(List<VarArg>::Cons(VarArg::CharPtr(prefix.string_literal(1) as (const uint8 *)), List<VarArg>::Nil), 0), prefix.string_literal(1) as (const uint8 *));
            rewrite(stdio::string_size(List<uint64>::Cons(1u64, List<uint64>::Nil), 0), 1u64);
        enumerate();
    }
    have stdio::string_arg(List<VarArg>::Cons(VarArg::CharPtr(prefix.string_literal(1) as (const uint8 *)), List<VarArg>::Nil), 0)[stdio::string_size(List<uint64>::Cons(1u64, List<uint64>::Nil), 0)] == 0u8 by {
        rewrite(stdio::string_arg(List<VarArg>::Cons(VarArg::CharPtr(prefix.string_literal(1) as (const uint8 *)), List<VarArg>::Nil), 0), prefix.string_literal(1) as (const uint8 *));
        rewrite(stdio::string_size(List<uint64>::Cons(1u64, List<uint64>::Nil), 0), 1u64);
        close();
    }
    have defined(stdio::string_arg(List<VarArg>::Cons(VarArg::CharPtr(prefix.string_literal(1) as (const uint8 *)), List<VarArg>::Nil), 0)[0u64]) by { close(); }
    have defined(stdio::string_arg(List<VarArg>::Cons(VarArg::CharPtr(prefix.string_literal(1) as (const uint8 *)), List<VarArg>::Nil), 0)[1u64]) by {
        rewrite(stdio::string_arg(List<VarArg>::Cons(VarArg::CharPtr(prefix.string_literal(1) as (const uint8 *)), List<VarArg>::Nil), 0) + 1u64, prefix.string_literal(1) as (const uint8 *) + 1u64);
        close();
    }
    have forall (k: uint64) { 0u64 <= k and k < 2u64 implies
        defined(stdio::string_arg(List<VarArg>::Cons(VarArg::CharPtr(prefix.string_literal(1) as (const uint8 *)), List<VarArg>::Nil), 0)[k]) } by { enumerate(); }
    have forall (k: uint64) { 0u64 <= k and to_integer(k) < to_integer(stdio::string_size(List<uint64>::Cons(1u64, List<uint64>::Nil), 0) + 1u64) implies
        defined(stdio::string_arg(List<VarArg>::Cons(VarArg::CharPtr(prefix.string_literal(1) as (const uint8 *)), List<VarArg>::Nil), 0)[k]) } by {
        intro() { intro() {
            have k < 2u64 by { close(); }
            instantiate(forall (k: uint64) { 0u64 <= k and k < 2u64 implies
                defined(stdio::string_arg(List<VarArg>::Cons(VarArg::CharPtr(prefix.string_literal(1) as (const uint8 *)), List<VarArg>::Nil), 0)[k]) }, k);
            close();
        } }
    }
    step(snprintf, { n: 2u64, count: 1, lengths: List<uint64>::Cons(1u64, List<uint64>::Nil), fields: List<PrintField>::Cons(PrintField::String(prefix.string_literal(1) as (const uint8 *), 1u64), List<PrintField>::Nil) });
}
```

```expect
pass
```
