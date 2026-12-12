verifying "arraylist.c";
import click::integer;
import click::separation;

extern void* memmove(void* dest, const void* src, uint64 count) {
    requires count == 0u64;
    ensures result == dest;
}

contract void ReleaseEntry(void* data) {
    ensures true;
}

int32 array_list_del_idx(struct array_list *arr, uint64 idx, uint64 count) {
    views arr->array;
    views arr->free_fn;
    requires ReleaseEntry(arr->free_fn);
    owns arr->length;
    let length = arr->length;
    let entries = arr->array;
    let observed: uint64;
    requires idx < length;
    requires count == 1u64;
    requires to_integer(idx) + to_integer(count) == to_integer(length);
    // The slot supplies the pointer value and the full view supplies the one-past bound.
    views arr->array[idx];
    views arr->array[0u64..length];
    ensures result == 0;
    ensures arr->length == idx;
    ensures arr->array == entries;
    ensures observed < idx implies entries[observed] == old(entries[observed]);
} by {
    have to_integer(idx) + to_integer(count) <= 18446744073709551615 by { close(); }
    apply(integer::uint64_add_to_integer(idx, count));
    apply(integer::uint64_subtract_to_integer(18446744073709551615u64, count));
    have idx <= 18446744073709551615u64 - count by { close(); }
    step();
    step();
    step();
    step();
    step();
    have program::stop == old(arr->length) by { close(); }
    step_until(loop(0).entry);
    have separate(memory(arr->length), memory(arr->array)) by { close(); }
    have separate(memory(arr->length), memory(arr->free_fn)) by { close(); }
    have separate(memory(arr->length), memory(arr->array[idx])) by { close(); }
    have separate(memory(arr->length), (memory(arr->array) * memory(arr->free_fn)) * (memory(arr->array[idx]) * memory(arr->array[0u64..arr->length]))) by { close(); }
    have separate(memory(arr->length), memory(arr->array[0u64..arr->length])) by { close(); }
    loop {
        decreases to_integer(program::stop) - to_integer(program::i);
        invariant idx <= program::i and program::i <= program::stop;
        invariant program::stop == old(arr->length);
        invariant arr->length == old(arr->length);
        invariant separate(memory(arr->length), memory(arr->array[0u64..arr->length]));
        invariant program::stop == idx + 1u64;
        maintain by {
            have program::i == idx by { close(); }
            have arr->array + i == arr->array + idx by {
                rewrite(i, idx);
                close();
            }
            have separate(memory(arr->length), memory(arr->array[i])) by {
                rewrite(i, idx);
                close();
            }
            have separate(memory(arr->length), memory(arr->array[0u64..arr->length])) by { close(); }
            apply(separation::separate_symm(memory(arr->length), memory(arr->array)));
            apply(separation::separate_symm(memory(arr->length), memory(arr->free_fn)));
            apply(separation::separate_symm(memory(arr->length), memory(arr->array[i])));
            apply(separation::separate_symm(memory(arr->length), memory(arr->array[0u64..arr->length])));
            apply(separation::separate_star(memory(arr->array), memory(arr->free_fn), memory(arr->length)));
            apply(separation::separate_star(memory(arr->array[i]), memory(arr->array[0u64..arr->length]), memory(arr->length)));
            apply(separation::separate_star(memory(arr->array) * memory(arr->free_fn), memory(arr->array[i]) * memory(arr->array[0u64..arr->length]), memory(arr->length)));
            apply(separation::separate_symm((memory(arr->array) * memory(arr->free_fn)) * (memory(arr->array[i]) * memory(arr->array[0u64..arr->length])), memory(arr->length)));
            branch {
                true => { step(ReleaseEntry); }
                false => {}
            }
            step_until(loop.back_edge);
        }
    }
    step_until(statement(6).entry);
    have observed < idx implies arr->array[observed] == old(arr->array[observed]) by {
        intro() {
            have observed < arr->length by { close(); }
            apply(separation::contains_element(arr->array, 0u64, arr->length, observed));
            apply(separation::separate_restrict(memory(arr->length), memory(arr->array[0u64..arr->length]), memory(arr->length), memory(arr->array[observed])));
            have separate(loop(0).footprint, memory(arr->array[observed])) by { close(); }
            have at(loop(0).exit, arr->array[observed]) == at(loop(0).entry, arr->array[observed]) by {
                preserve(memory(arr->array[observed]), loop(0));
            }
            close();
        }
    }
    let before_length_store = statement(6).entry;
    step_until(function.exit);
    have observed < idx implies arr->array[observed] == old(arr->array[observed]) by {
        intro() {
            have at(before_length_store, arr->array[observed]) == old(arr->array[observed]) by { close(); }
            have separate(memory(arr->length), memory(arr->array[observed])) by {
                have observed < arr->length by { close(); }
                have separate(memory(arr->length), memory(arr->array[0u64..arr->length])) by { close(); }
                apply(separation::contains_element(arr->array, 0u64, arr->length, observed));
                apply(separation::separate_restrict(memory(arr->length), memory(arr->array[0u64..arr->length]), memory(arr->length), memory(arr->array[observed])));
                close();
            }
            close();
        }
    }
}
