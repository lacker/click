theorem incremented_zero_is_one(before: int32, after: int32) {
    requires before == 0;
    requires after == before + 1;

    ensures after == 1 by {
        rewrite(after, before + 1);
        rewrite(before, 0);
        close();
    }
}

theorem decremented_one_is_zero(before: int32, after: int32) {
    requires before == 1;
    requires after == before - 1;

    ensures after == 0 by {
        rewrite(after, before - 1);
        rewrite(before, 1);
        close();
    }
}

theorem int32_equality_transitive(first: int32, second: int32, third: int32) {
    requires first == second;
    requires second == third;

    ensures first == third by {
        close();
    }
}

theorem pointer_equality_transitive(
    first: int32*,
    second: int32*,
    third: int32*
) {
    requires first == second;
    requires second == third;

    ensures first == third by {
        close();
    }
}

theorem pointer_add_zero_equals(
    base: int32*,
    offset: int32,
    target: int32*
) {
    requires base == target;
    requires offset == 0;

    ensures base + offset == target by {
        close();
    }
}

predicate terminated_at(data: int32[], length: int32) {
    data[length] == 0
}

resource owned_string(owner: struct owned_string*) {
    owns *owner;
    owns owner->data[0..owner->cap];
    fact 0 <= owner->len;
    fact owner->len < owner->cap;
    fact terminated_at(owner->data, owner->len);
    fact separate(
        memory(*owner),
        memory(owner->data[0..owner->cap])
    );
}

resource empty_owned_string(owner: struct owned_string*) {
    owns *owner;
    owns owner->data[0..owner->cap];
    fact owner->len == 0;
    fact owner->len < owner->cap;
    fact terminated_at(owner->data, owner->len);
    fact separate(
        memory(*owner),
        memory(owner->data[0..owner->cap])
    );
}

verifying "owned_string_init.c";
verifying "owned_string_len.c";
verifying "owned_string_get.c";
verifying "owned_string_set.c";
verifying "owned_string_push.c";
verifying "owned_string_push_preserves_first.c";
verifying "owned_string_pop.c";
verifying "owned_string_pop_preserves_first.c";
verifying "owned_string_clear.c";
verifying "owned_string_pipeline.c";

int32 owned_string_init(
    struct owned_string* owner,
    int32 data[],
    int32 capacity
) {
    requires 1 <= capacity;
    consumes *owner;
    consumes data[0..capacity];
    produces owned_string(owner);
    ensures result == 0;
    ensures owner->len == 0;
    ensures owner->cap == capacity;
    ensures owner->data == data;
    ensures data[0] == 0;
} by {
    step();
    step();
    step();
    step();
    step();
    have owner->data == data;
    have owner->len == 0;
    have data[0] == 0;
    have terminated_at(owner->data, owner->len) by {
        reveal(terminated_at(owner->data, owner->len));
        have owner->data[owner->len] == 0 by {
            rewrite(owner->data, data);
            rewrite(owner->len, 0);
            close();
        }
        close();
    }
    have 0 <= owner->len;
    have owner->len < owner->cap;
    have separate(
        memory(*owner),
        memory(owner->data[0..owner->cap])
    ) by {
        deduce(
            separate(memory(*owner), memory(data[0..capacity])),
            owner->data == data,
            owner->cap == capacity
        );
    }
    fold(owned_string(owner));
    close();
    close();
    close();
}

int32 owned_string_len(struct owned_string* owner) {
    views owned_string(owner);

    ensures result == owner->len by {
        step();
        close();
    }
}

int32 owned_string_get(struct owned_string* owner, int32 index) {
    requires 0 <= index;
    requires index < owner->len;
    views owned_string(owner);

    ensures result == owner->data[index] by {
        step();
        close();
    }
}

int32 owned_string_set(
    struct owned_string* owner,
    int32 index,
    int32 value
) {
    requires 0 <= index;
    requires index < owner->len;
    owns owned_string(owner);

    ensures result == value;
    ensures owner->data[index] == value;
} by {
    unfold(owned_string(owner));
    reveal(terminated_at(owner->data, owner->len));
    have index != owner->len by { close(); }
    have separate(memory(owner->data[index]), memory(owner->data[owner->len])) by {
        apply(click::separation::separate_elements(owner->data, index, owner->len));
    }
    step();
    have separate(statement(0).footprint, memory(owner->data[owner->len])) by {
        deduce(
            at(statement(0).entry, separate(memory(owner->data[index]), memory(owner->data[owner->len])))
        );
    }
    have owner->data[owner->len] == at(statement(0).entry, owner->data[owner->len]) by {
        preserve(memory(owner->data[owner->len]), statement(0));
    }
    have owner->data[owner->len] == 0 by {
        rewrite(owner->data[owner->len], at(statement(0).entry, owner->data[owner->len]));
        close();
    }
    have separate(
        memory(*owner),
        memory(owner->data[0..owner->cap])
    ) by {
        close();
    }
    have owner->data[index] == value by {
        close();
    }
    fold(owned_string(owner));
    step();
    close();
    close();
    close();
}

int32 owned_string_push(struct owned_string* owner, int32 value) {
    requires owner->len + 1 < owner->cap;
    owns owned_string(owner);
    ensures result == old(owner->len) + 1;
    ensures owner->len == old(owner->len) + 1;
    ensures owner->cap == old(owner->cap);
    ensures owner->data == old(owner->data);
    ensures owner->data[old(owner->len)] == value;
    ensures owner->data[owner->len] == 0;
    ensures 1 <= old(owner->len) implies owner->data[0] == old(owner->data[0]);
} by {
    unfold(owned_string(owner));
    step();
    step();
    step();
    have owner->data[index] == value by { close(); }
    step();
    have separate(memory(owner->len), memory(owner->data[index])) by { close(); }
    have separate(statement(3).footprint, memory(owner->data[index])) by {
        deduce(separate(memory(owner->len), memory(owner->data[index])));
    }
    have owner->data[index] == at(statement(3).entry, owner->data[index]) by {
        preserve(memory(owner->data[index]), statement(3));
    }
    have owner->data[index] == value by { close(); }
    have 0 <= to_integer(index + 1);
    have to_integer(index + 1) < to_integer(owner->cap);
    step();
    have owner->len == at(region(4).entry, (index + 1));
    have separate(memory(owner->data[index + 1]), memory(owner->data[index])) by {
        apply(click::separation::separate_elements(owner->data, index + 1, index));
    }
    have separate(statement(4).footprint, memory(owner->data[index])) by {
        deduce(separate(memory(owner->data[index + 1]), memory(owner->data[index])));
    }
    have owner->data[index] == at(statement(4).entry, owner->data[index]) by {
        preserve(memory(owner->data[index]), statement(4));
    }
    have owner->data[index] == value by { close(); }
    step();
    have 0 <= old(owner->len) + 1 by {
        apply(click::integer::int32_le_add_one_of_le_of_lt(old(owner->len), 0, old(owner->cap)));
        close();
    }
    have owner->data == old(owner->data) by {
        close();
    }
    have terminated_at(owner->data, owner->len) by {
        reveal(terminated_at(owner->data, owner->len));
        close();
    }
    fold(owned_string(owner));
    have owner->len == (old(owner->len) + 1) by {
        rewrite(owner->len, at(region(3).entry, (index + 1)));
        close();
    }
    have 1 <= old(owner->len) implies owner->data[0] == old(owner->data[0]) by {
        intro() {
            have 0 != (old(owner->len) + 1) by {
                deduce(1 <= old(owner->len));
            }
            have separate(memory(old(owner->data)[0]), memory(old(owner->data)[old(owner->len) + 1])) by {
                apply(click::separation::separate_elements(old(owner->data), 0, old(owner->len) + 1));
            }
            have at(statement(4).entry, separate(statement(4).footprint, memory(owner->data[0]))) by { close(); }
            have at(statement(4).exit, owner->data[0]) == at(statement(4).entry, owner->data[0]) by {
                preserve(at(statement(4).entry, memory(owner->data[0])), statement(4));
            }
            have separate(memory(old(owner->data)[0]), memory(old(owner->data)[old(owner->len)])) by {
                apply(click::separation::separate_elements(old(owner->data), 0, old(owner->len)));
            }
            have at(statement(2).entry, separate(statement(2).footprint, memory(owner->data[0]))) by {
                deduce(separate(memory(old(owner->data)[0]), memory(old(owner->data)[old(owner->len)])));
            }
            have at(statement(2).exit, owner->data[0]) == at(statement(2).entry, owner->data[0]) by {
                preserve(at(statement(2).entry, memory(owner->data[0])), statement(2));
            }
            have at(statement(3).entry, separate(memory(owner->len), memory(owner->data[0]))) by close();
            have at(statement(3).entry, separate(statement(3).footprint, memory(owner->data[0]))) by {
                deduce(at(statement(3).entry, separate(memory(owner->len), memory(owner->data[0]))));
            }
            have at(statement(3).exit, owner->data[0]) == at(statement(3).entry, owner->data[0]) by {
                preserve(at(statement(3).entry, memory(owner->data[0])), statement(3));
            }
            rewrite(at(statement(4).exit, owner->data[0]), at(statement(4).entry, owner->data[0]));
            rewrite(at(statement(3).exit, owner->data[0]), at(statement(3).entry, owner->data[0]));
            rewrite(at(statement(2).exit, owner->data[0]), at(statement(2).entry, owner->data[0]));
            close();
        }
    }
    close();
    close();
    close();
    close();
    close();
    close();
    close();
}

int32 owned_string_push_preserves_first(
    struct owned_string* owner,
    int32 value
) {
    let data = old(owner->data);

    requires 1 <= owner->len;
    requires owner->len + 1 < owner->cap;
    owns owned_string(owner);

    ensures result == old(owner->len) + 1;
    ensures data[0] == old(data[0]);
} by {
    step();
    step();
    step();
    step();
    close();
    close();
    close();
}

int32 owned_string_pop(struct owned_string* owner) {
    requires 1 <= owner->len;
    owns owned_string(owner);
    ensures result == old(owner->data[owner->len - 1]);
    ensures owner->len == old(owner->len) - 1;
    ensures owner->cap == old(owner->cap);
    ensures owner->data == old(owner->data);
    ensures owner->data[owner->len] == 0;
    ensures 2 <= old(owner->len) implies owner->data[0] == old(owner->data[0]);
} by {
    unfold(owned_string(owner));
    have 0 <= to_integer(owner->len - 1);
    have to_integer(owner->len - 1) < to_integer(owner->len);
    step();
    step();
    step();
    step();
    step();
    step();
    step();
    have terminated_at(owner->data, owner->len) by {
        reveal(terminated_at(owner->data, owner->len));
        close();
    }
    fold(owned_string(owner));
    have owner->data[owner->len] == 0;
    have 2 <= old(owner->len) implies owner->data[0] == old(owner->data[0]) by {
        intro() {
            have 0 != (old(owner->len) - 1) by {
                deduce(2 <= old(owner->len));
            }
            have separate(memory(old(owner->data)[0]), memory(old(owner->data)[old(owner->len) - 1])) by {
                apply(click::separation::separate_elements(old(owner->data), 0, old(owner->len) - 1));
            }
            have at(statement(4).entry, separate(statement(4).footprint, memory(owner->data[0]))) by {
                deduce(separate(memory(old(owner->data)[0]), memory(old(owner->data)[old(owner->len) - 1])));
            }
            have at(statement(4).exit, owner->data[0]) == at(statement(4).entry, owner->data[0]) by {
                preserve(at(statement(4).entry, memory(owner->data[0])), statement(4));
            }
            have at(statement(5).entry, separate(memory(owner->len), memory(owner->data[0]))) by close();
            have at(statement(5).entry, separate(statement(5).footprint, memory(owner->data[0]))) by {
                deduce(at(statement(5).entry, separate(memory(owner->len), memory(owner->data[0]))));
            }
            have at(statement(5).exit, owner->data[0]) == at(statement(5).entry, owner->data[0]) by {
                preserve(at(statement(5).entry, memory(owner->data[0])), statement(5));
            }
            rewrite(at(statement(5).exit, owner->data[0]), at(statement(5).entry, owner->data[0]));
            rewrite(at(statement(4).exit, owner->data[0]), at(statement(4).entry, owner->data[0]));
            close();
        }
    }
    close();
}

int32 owned_string_pop_preserves_first(struct owned_string* owner) {
    let data = old(owner->data);

    requires 2 <= owner->len;
    owns owned_string(owner);

    ensures result == old(owner->data[owner->len - 1]);
    ensures data[0] == old(data[0]);
} by {
    step();
    step();
    step();
    step();
    close();
    close();
    close();
}

int32 owned_string_clear(struct owned_string* owner) {
    owns owned_string(owner);
    ensures result == 0;
    ensures owner->len == 0;
    ensures owner->data[0] == 0;
} by {
    unfold(owned_string(owner));
    have 0 < owner->cap by {
        apply(click::integer::int32_lt_of_le_of_lt(0, owner->len, owner->cap));
    }
    step();
    step();
    step();
    have terminated_at(owner->data, owner->len);
    have 0 <= owner->len;
    have separate(
        memory(*owner),
        memory(owner->data[0..owner->cap])
    ) by {
        close();
    }
    have owner->len == 0;
    have owner->len < owner->cap by {
        rewrite(owner->len, 0);
        close();
    }
    fold(owned_string(owner));
    close();
    close();
    close();
    close();
}

int32 owned_string_pipeline(
    struct owned_string* owner,
    int32 data[],
    int32 capacity,
    int32 first
) {
    requires 2 <= capacity;
    consumes *owner;
    consumes data[0..capacity];
    produces empty_owned_string(owner);
    ensures result == first;
} by {
    step();
    step();
    step();
    step();
    have ignored == 0 by {
        close();
    }
    have owner->len == 0 by {
        close();
    }
    have owner->cap == capacity by {
        close();
    }
    have (owner->len + 1) < owner->cap by {
        rewrite(owner->cap, capacity);
        rewrite(owner->len, 0);
        have 1 < at(statement(2).entry, capacity);
        close();
    }
    step();
    step();
    have owner->len == 1 by {
        rewrite(owner->len, at(statement(3).entry, owner->len + 1));
        rewrite(at(statement(3).entry, owner->len), at(statement(3).entry, 0));
        close();
    }
    have 0 < owner->len by {
        rewrite(owner->len, 1);
        close();
    }
    have owner->data[at(statement(3).entry, owner->len)] == first by {
        close();
    }
    have owner->data[0] == first by {
        rewrite(first, owner->data[at(statement(3).entry, owner->len)]);
        rewrite(at(statement(3).entry, owner->len), at(statement(3).entry, 0));
        close();
    }
    step();
    step();
    have 1 <= owner->len by {
        rewrite(owner->len, 1);
        close();
    }
    have observed == first by {
        rewrite(first, owner->data[0]);
        close();
    }
    step();
    step();
    have owner->len == at(statement(5).entry, owner->len) - 1 by {
        close();
    }
    have at(statement(5).entry, owner->len) == 1 by {
        close();
    }
    apply(decremented_one_is_zero(at(statement(5).entry, owner->len), owner->len));
    have owner->len == 0 by {
        close();
    }
    unfold(owned_string(owner));
    fold(empty_owned_string(owner));
    have observed == first by {
        close();
    }
    step();
    have result == at(statement(6).entry, observed) by {
        close();
    }
    have at(statement(6).entry, observed) == first by {
        close();
    }
    have result == first by {
        close();
    }
    close();
    close();
}
