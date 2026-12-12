# Guarded universal range viewability

The call step proves its quantified prerequisite by bounding each guarded
one-byte window inside the caller’s view.

```c filename=forall_loadable_range.c
int32 range_probe(uint8 bytes[], int32 len) {
    return need_cells(bytes, len);
}
```

```click
verifying "forall_loadable_range.c";

extern int32 need_cells(uint8 bytes[], int32 len) {
    requires forall (k: int32) {
        0 <= k and k < len implies viewable(bytes[k..k + 1])
    };
    ensures result == 0;
}

int32 range_probe(uint8 bytes[], int32 len) {
    requires viewable(bytes[0..len + 1]);
    ensures result == 0;
} by {
    step() by {
        intro() {
            intro() {
                have k < len by { close(); }
                have to_integer(k + 1) <= to_integer(len) by {
                    apply(click::integer::int32_add_one_le_of_lt(k, len));
                }
                have to_integer(len) <= to_integer(len + 1) by {
                    apply(click::integer::int32_le_add_one_of_le_of_lt(len, len, 2147483647));
                }
                have k <= k + 1 by {
                    apply(click::integer::int32_le_of_to_integer_le(k, k + 1));
                }
                have k + 1 <= len + 1 by {
                    apply(click::integer::le_trans(to_integer(k + 1), to_integer(len), to_integer(len + 1)));
                    apply(click::integer::int32_le_of_to_integer_le(k + 1, len + 1));
                }
                apply(click::separation::contains_subrange(bytes, 0, len + 1, k, k + 1));
                apply(click::separation::viewable_restrict(memory(bytes[0..len + 1]), memory(bytes[k..k + 1])));
                close();
            }
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
