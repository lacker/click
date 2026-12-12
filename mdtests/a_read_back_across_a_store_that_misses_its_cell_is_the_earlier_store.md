# A read back across a store that misses its cell is the earlier store

`buf[0] = 3; buf[u] = 7; r = buf[0];` reads `7` when `u == 0` and the `3`
otherwise, whichever object `buf` is. The twins below are the same program
over a file-scope array and over a `malloc` buffer, each proved twice: as a
`planned` proof that steps past the store and lets the implicit tail finish,
and as a `stepped` proof with the case split written as a proof `if` after
the store has run, so the case `u != 0` is learned only after `buf[u] = 7`
dropped the cached `buf[0]`.

In that case the load reads the cell as it was before the store, and the
proof says why: `separation::separate_elements` places `buf[u]` off
`buf[0]` when `u != 0`, `deduce` carries that to the store's footprint, and
`preserve` equates `buf[0]` with its value at the store’s entry,
which is the `3`. Checking does not search memory history for an older
store. The heap store also records the bytes it initialized; its footprint
is still separate from `buf[0]`. A `calloc` buffer reads the same `3`, not
the zero it was allocated with: the store `buf[0] = 3` replaced that zero
before the store.

```c filename=a_read_back_across_a_store_that_misses_its_cell_is_the_earlier_store.c
int32 g[4];

int32 global_planned(int32 u) {
    int32 r;
    g[0] = 3;
    g[u] = 7;
    r = g[0];
    return r;
}

int32 global_stepped(int32 u) {
    int32 r;
    g[0] = 3;
    g[u] = 7;
    r = g[0];
    return r;
}

int32 heap_planned(int32 u) {
    int32 r;
    int32* buf;
    buf = malloc(16);
    if (buf == 0) {
        return 0;
    }
    buf[0] = 3;
    buf[u] = 7;
    r = buf[0];
    free(buf);
    return r;
}

int32 heap_stepped(int32 u) {
    int32 r;
    int32* buf;
    buf = malloc(16);
    if (buf == 0) {
        return 0;
    }
    buf[0] = 3;
    buf[u] = 7;
    r = buf[0];
    free(buf);
    return r;
}
int32 zeroed_heap_planned(int32 u) {
    int32 r;
    int32* buf;
    buf = calloc(4, 4);
    if (buf == 0) {
        return 0;
    }
    buf[0] = 3;
    buf[u] = 7;
    r = buf[0];
    free(buf);
    return r;
}
```

```click
import click::separation;
verifying "a_read_back_across_a_store_that_misses_its_cell_is_the_earlier_store.c";

int32 global_planned(int32 u) {
    requires 0 <= u;
    requires u < 4;
    owns g[0..4];
    ensures u != 0 or result == 7;
    ensures u == 0 or result == 3;
} by {
    step();
    step();
    step();
    step();
    have u != 0 implies g[0] == at(statement(2).region(1).entry, g[0]) by {
        if u == 0 {
            close();
        } else {
            have separate(memory(g[u]), memory(g[0])) by {
                apply(separation::separate_elements(g, u, 0));
            }
            have separate(statement(2).footprint, memory(g[0])) by {
                deduce(separate(memory(g[u]), memory(g[0])));
            }
            have g[0] == at(statement(2).region(1).entry, g[0]) by {
                preserve(memory(g[0]), statement(2));
            }
            close();
        }
    }
}

int32 global_stepped(int32 u) {
    requires 0 <= u;
    requires u < 4;
    owns g[0..4];
    ensures result == 7 or result == 3;
} by {
    step();
    step();
    step();
    step();
    if u == 0 {
        step();
        have r == 7;
        step();
        close();
    } else {
        have separate(memory(g[u]), memory(g[0])) by {
            apply(separation::separate_elements(g, u, 0));
        }
        have separate(statement(2).footprint, memory(g[0])) by {
            deduce(separate(memory(g[u]), memory(g[0])));
        }
        have g[0] == at(statement(2).region(1).entry, g[0]) by {
            preserve(memory(g[0]), statement(2));
        }
        step();
        have r == 3;
        step();
        close();
    }
}

int32 heap_planned(int32 u) {
    requires 0 <= u;
    requires u < 4;
    ensures result == 0 or u != 0 or result == 7;
    ensures result == 0 or u == 0 or result == 3;
} by {
    step();
    step();
    step();
    if buf == 0 {
        finish();
    } else {
        step();
        step();
        step();
        step();
        have u != 0 implies buf[0] == at(statement(5).entry, buf[0]) by {
            if u == 0 {
                close();
            } else {
                have separate(memory(buf[u]), memory(buf[0])) by {
                    apply(separation::separate_elements(buf, u, 0));
                }
                have separate(statement(5).footprint, memory(buf[0])) by {
                    deduce(separate(memory(buf[u]), memory(buf[0])));
                }
                have buf[0] == at(statement(5).entry, buf[0]) by {
                    preserve(memory(buf[0]), statement(5));
                }
                close();
            }
        }
    }
}

int32 heap_stepped(int32 u) {
    requires 0 <= u;
    requires u < 4;
    ensures result == 0 or result == 7 or result == 3;
} by {
    step();
    step();
    step();
    if buf == 0 {
        finish();
    } else {
        step();
        step();
        step();
        step();
        if u == 0 {
            step();
            have r == 7;
            step();
            step();
            close();
        } else {
            have separate(memory(buf[u]), memory(buf[0])) by {
                apply(separation::separate_elements(buf, u, 0));
            }
            have separate(statement(5).footprint, memory(buf[0])) by {
                deduce(separate(memory(buf[u]), memory(buf[0])));
            }
            have buf[0] == at(statement(5).entry, buf[0]) by {
                preserve(memory(buf[0]), statement(5));
            }
            step();
            have r == 3;
            step();
            step();
            close();
        }
    }
}
int32 zeroed_heap_planned(int32 u) {
    requires 0 <= u;
    requires u < 4;
    ensures result == 0 or u != 0 or result == 7;
    ensures result == 0 or u == 0 or result == 3;
} by {
    step();
    step();
    step();
    if buf == 0 {
        finish();
    } else {
        step();
        step();
        step();
        step();
        have u != 0 implies buf[0] == at(statement(5).entry, buf[0]) by {
            if u == 0 {
                close();
            } else {
                have separate(memory(buf[u]), memory(buf[0])) by {
                    apply(separation::separate_elements(buf, u, 0));
                }
                have separate(statement(5).footprint, memory(buf[0])) by {
                    deduce(separate(memory(buf[u]), memory(buf[0])));
                }
                have buf[0] == at(statement(5).entry, buf[0]) by {
                    preserve(memory(buf[0]), statement(5));
                }
                close();
            }
        }
    }
}
```

```expect
pass
```
