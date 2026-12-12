import click::separation;

theorem selected_array_cell(whole: Resource, kept: Resource, p: int32*, len: int32, i: int32) {
    requires separate(whole, memory(p[0..len]));
    requires contains(whole, kept);
    requires 0 <= i;
    requires i < len;
    ensures separate(kept, memory(p[i])) by {
        have contains(memory(p[0..len]), memory(p[i])) by {
            apply(separation::contains_element(p, 0, len, i));
            close();
        }
        apply(separation::separate_restrict(whole, memory(p[0..len]), kept, memory(p[i])));
        close();
    }
}

import click::integer;

resource preserved_cell(p: int32*) {
    field value: int32;
    owns *p;
    fact *p == value;
}

resource arena_initialized_storage(
    data: int32*,
    occupied: int32*,
    capacity: int32,
    initialized: int32
) {
    if initialized == 1 {
        owns allocation(data, capacity * 4);
        owns allocation(occupied, capacity * 4);
        fact 1 <= capacity;
        fact capacity <= 536870911;
    }
}

resource arena_cells(data: int32*, occupied: int32*, capacity: int32) {
    owns occupied[0..capacity];
    forall (k: int32) where 0 <= k and k < capacity {
        if occupied[k] == 0 {
            owns data[k..k + 1];
        }
    }
}

resource arena_state(arena: struct arena*) {
    field live: int32;
    field capacity: int32;
    owns *arena;
    owns arena_initialized_storage(
        arena->data,
        arena->occupied,
        arena->capacity,
        1
    );
    owns arena_cells(arena->data, arena->occupied, arena->capacity);
    fact arena->capacity <= 536870911;
    fact arena->capacity == capacity;
    fact arena->live_regions == live;
    fact 0 <= live;
    fact separate(
        memory(arena->occupied[0..arena->capacity]),
        memory(arena->data[0..arena->capacity])
    );
    fact separate(
        memory(*arena),
        memory(arena->data[0..arena->capacity])
    );
    fact separate(
        memory(*arena),
        memory(arena->occupied[0..arena->capacity])
    );
}

resource arena_region(region: struct region*) {
    field start: int32;
    field end: int32;
    owns *region;
    owns region->arena->data[start..end];
    fact region->start == start;
    fact region->end == end;
    fact 0 <= start;
    fact start < end;
}

resource arena_window(
    data: int32*,
    occupied: int32*,
    capacity: int32,
    start: int32,
    end: int32
) {
    field next: int32;
    owns occupied[0..capacity];
    forall (k: int32) where 0 <= k and k < capacity {
        if occupied[k] == 0 {
            owns data[k..k + 1];
        }
    }
    owns data[start..next];
    fact 0 <= start;
    fact start <= next;
    fact next <= end;
    fact end <= capacity;
    fact separate(memory(occupied[0..capacity]), memory(data[0..capacity]));
    fact forall (k: int32) {
        next <= k and k < end implies occupied[k] == 0
    };
    fact forall (k: int32) {
        start <= k and k < next implies occupied[k] == 1
    };
}

resource arena_clear_window(
    data: int32*,
    occupied: int32*,
    capacity: int32,
    start: int32,
    end: int32
) {
    field next: int32;
    owns occupied[0..capacity];
    forall (k: int32) where 0 <= k and k < capacity {
        if occupied[k] == 0 {
            owns data[k..k + 1];
        }
    }
    owns data[next..end];
    fact 0 <= start;
    fact start <= next;
    fact next <= end;
    fact end <= capacity;
    fact separate(memory(occupied[0..capacity]), memory(data[0..capacity]));
    fact forall (k: int32) {
        start <= k and k < next implies occupied[k] == 0
    };
}

resource arena_scan(data: int32*, occupied: int32*, capacity: int32) {
    field lo: int32;
    field hi: int32;
    owns occupied[0..capacity];
    forall (k: int32) where 0 <= k and k < capacity {
        if occupied[k] == 0 {
            owns data[k..k + 1];
        }
    }
    fact 0 <= lo;
    fact lo <= hi;
    fact hi <= capacity;
    fact forall (k: int32) {
        lo <= k and k < hi implies occupied[k] == 0
    };
}

spec enum ArenaInitOutcome {
    Failure,
    Success(int32, int32),
}

resource arena_init_outcome(arena: struct arena*) {
    field model: ArenaInitOutcome;
    match model {
        ArenaInitOutcome::Failure => {
            owns *arena;
        },
        ArenaInitOutcome::Success(live, capacity) => {
            owns state: arena_state(arena);
            fact state.live == live;
            fact state.capacity == capacity;
        },
    }
}

verifying "arena_init.c";

int32 arena_init(struct arena* arena, int32 capacity) {
    consumes *arena;
    produces outcome: arena_init_outcome(arena);

    ensures result == 0 or result == 1;
    ensures result == 0 implies outcome.model == ArenaInitOutcome::Failure;
    ensures result == 1 implies outcome.model == ArenaInitOutcome::Success(0, capacity);
    ensures forall (k: int32) {
        result == 1 and 0 <= k and k < arena->capacity implies
            arena->occupied[k] == 0
    };
} by {
    step();
    step();
    step();
    step();
    step();
    step();
    step();
    branch {
        true => {
            step();
            let outcome = fold(arena_init_outcome(arena), {
                model: ArenaInitOutcome::Failure
            });
            close();
        }
        false => {}
    }
    branch {
        true => {
            step();
            let outcome = fold(arena_init_outcome(arena), {
                model: ArenaInitOutcome::Failure
            });
            close();
        }
        false => {}
    }
    step();
    branch {
        true => {
            step();
            let outcome = fold(arena_init_outcome(arena), {
                model: ArenaInitOutcome::Failure
            });
            close();
        }
        false => {}
    }
    step();
    branch {
        true => {
            step();
            step();
            let outcome = fold(arena_init_outcome(arena), {
                model: ArenaInitOutcome::Failure
            });
            close();
        }
        false => {}
    }
    have 1 <= capacity;
    have separate(memory(occupied[0..capacity]), memory(data[0..capacity])) by { close(); }
    have separate(memory(*arena), memory(data[0..capacity])) by { close(); }
    step();
    have separate(memory(occupied[0..capacity]), memory(*arena)) by { close(); }
    have contains(memory(*arena), memory(arena->live_regions)) by { close(); }
    have arena->live_regions == 0;
    loop initialize_occupied {
        decreases to_integer(capacity) - to_integer(i);
        invariant 0 <= i and i <= capacity;
        invariant forall (k: int32) {
            0 <= k and k < i implies occupied[k] == 0
        };
        owns occupied[0..capacity];

        initialize by close();
        maintain by {
            step();
            step();
            have to_integer(at(initialize_occupied.head, i) + 1) == to_integer(at(initialize_occupied.head, i)) + 1;
            have 0 <= to_integer(capacity) - to_integer(at(initialize_occupied.head, i) + 1);
            have forall (k: int32) { 0 <= k and k < i implies occupied[k] == 0 } by {
                intro() {
                    intro() {
                        have 0 <= k;
                        have k < i;
                        if k < at(initialize_occupied.head, i) {
                            have at(initialize_occupied.head, occupied[k]) == 0 by {
                                have at(initialize_occupied.head, 0) <= at(initialize_occupied.head, k) and at(initialize_occupied.head, k) < at(initialize_occupied.head, i);
                                instantiate(forall (j: int32) {
                                    at(initialize_occupied.head, 0) <= at(initialize_occupied.head, j) and at(initialize_occupied.head, j) < at(initialize_occupied.head, i) implies
                                        at(initialize_occupied.head, occupied[j]) == at(initialize_occupied.head, 0)
                                }, k);
                                close();
                            }
                            have at(initialize_occupied.head, i) != k by { deduce(k < at(initialize_occupied.head, i)); }
                            have at(initialize_occupied.head, separate(memory(occupied[i]), memory(occupied[k]))) by {
                                apply(separation::separate_elements(occupied, at(initialize_occupied.head, i), k));
                            }
                            have separate(loop(0).statement(0).footprint, memory(occupied[k])) by {
                                deduce(at(initialize_occupied.head, separate(memory(occupied[i]), memory(occupied[k]))));
                            }
                            have at(loop(0).statement(0).exit, occupied[k]) == at(initialize_occupied.head, occupied[k]) by {
                                preserve(memory(occupied[k]), loop(0).statement(0));
                            }
                            have separate(loop(0).statement(1).footprint, memory(occupied[k])) by { deduce(); }
                            have occupied[k] == at(loop(0).statement(1).entry, occupied[k]) by {
                                preserve(memory(occupied[k]), loop(0).statement(1));
                            }
                            close();
                        } else {
                            have k == at(initialize_occupied.head, i) by { close(); }
                            rewrite(k, at(initialize_occupied.head, i));
                            close();
                        }
                    }
                }
            }
            close();
        }
    }
    have at(statement(14).entry, arena->live_regions) == 0;
    have contains(memory(occupied[0..capacity]), memory(occupied[0..capacity])) by {
        apply(separation::contains_refl(memory(occupied[0..capacity])));
    }
    have separate(memory(occupied[0..capacity]), memory(arena->live_regions)) by {
        apply(separation::separate_restrict(memory(occupied[0..capacity]), memory(*arena), memory(occupied[0..capacity]), memory(arena->live_regions)));
    }
    have separate(initialize_occupied.footprint, memory(arena->live_regions)) by {
        deduce(separate(memory(occupied[0..capacity]), memory(arena->live_regions)));
    }
    have arena->live_regions == at(statement(14).entry, arena->live_regions) by {
        preserve(memory(arena->live_regions), initialize_occupied);
    }
    have arena->live_regions == 0 by { close(); }
    have i == capacity;
    have forall (k: int32) {
        0 <= k and k < capacity implies occupied[k] == 0
    } by {
        intro() {
            intro() {
                have 0 <= k;
                have k < capacity;
                have 0 <= k and k < i;
                instantiate(forall (j: int32) {
                    0 <= j and j < i implies occupied[j] == 0
                }, k);
                close();
            }
        }
    }
    step();
    step();
    step();
    have arena->occupied == occupied;
    have arena->data == data by { close(); }
    have arena->capacity == capacity;
    have forall (k: int32) {
        0 <= k and k < arena->capacity implies arena->occupied[k] == 0
    } by {
        intro() {
            intro() {
                have 0 <= k;
                have k < arena->capacity;
                instantiate(forall (j: int32) {
                    0 <= j and j < capacity implies occupied[j] == 0
                }, k);
                have occupied[k] == 0 by { close(); }
                rewrite(arena->occupied, occupied);
                close();
            }
        }
    }
    fold(arena_initialized_storage(
        arena->data,
        arena->occupied,
        arena->capacity,
        1
    ));
    have arena->capacity <= 1073741823;
    have separate(
        memory(arena->occupied[0..arena->capacity]),
        memory(arena->data[0..arena->capacity])
    ) by {
        rewrite(arena->occupied, occupied);
        rewrite(arena->data, data);
        rewrite(arena->capacity, capacity);
        close();
    }
    have separate(
        memory(*arena),
        memory(arena->data[0..arena->capacity])
    ) by {
        rewrite(arena->data, data);
        rewrite(arena->capacity, capacity);
        close();
    }
    have separate(
        memory(*arena),
        memory(arena->occupied[0..arena->capacity])
    ) by {
        rewrite(arena->occupied, occupied);
        rewrite(arena->capacity, capacity);
        close();
    }
    fold(arena_cells(arena->data, arena->occupied, arena->capacity)[..]);
    fold(arena_cells(arena->data, arena->occupied, arena->capacity));
    let state = fold(arena_state(arena), { live: 0, capacity: arena->capacity });
    step();
    have forall (k: int32) {
        result == 1 and 0 <= k and k < arena->capacity implies
            arena->occupied[k] == 0
    } by {
        intro() {
            intro() {
                have result == 1;
                have 0 <= k;
                have k < arena->capacity;
                instantiate(forall (j: int32) {
                    0 <= j and j < arena->capacity implies arena->occupied[j] == 0
                }, k);
                close();
            }
        }
    }
    let outcome = fold(arena_init_outcome(arena), {
        model: ArenaInitOutcome::Success(0, capacity),
        state: state
    });
    close();
}


spec enum ArenaAllocOutcome {
    Failure,
    Success(int32, int32),
}

resource arena_alloc_result(region: struct region*) {
    field model: ArenaAllocOutcome;
    match model {
        ArenaAllocOutcome::Failure => {
            owns *region;
        },
        ArenaAllocOutcome::Success(start, end) => {
            owns allocated: arena_region(region);
            fact allocated.start == start;
            fact allocated.end == end;
        },
    }
}

verifying "arena_alloc.c";

int32 arena_alloc(struct arena* arena, int32 count, struct region* region) {
    owns st: arena_state(arena);
    consumes *region;
    produces outcome: arena_alloc_result(region);
    requires st.live < 2147483647;

    ensures forall (k: int32) {
        result == 0 and 0 <= k and k < arena->capacity implies
            arena->occupied[k] == old(arena->occupied[k])
    };
    ensures result == 0 or result == 1;
    ensures st.live == old(st.live) + result;
    ensures arena->capacity == old(arena->capacity);
    ensures arena->capacity <= 536870911;
    ensures st.capacity == arena->capacity;
    ensures result == 0 implies outcome.model == ArenaAllocOutcome::Failure;
    ensures result == 1 implies outcome.model ==
        ArenaAllocOutcome::Success(region->start, region->end);
    ensures result == 1 implies region->arena == arena;
    ensures result == 1 implies region->end == region->start + count;
    ensures result == 1 implies region->end <= arena->capacity;
    ensures result == 1 implies 0 <= region->start;
    ensures result == 1 implies region->start < region->end;
    ensures forall (k: int32) {
        result == 1 and region->start <= k and k < region->end implies
            arena->occupied[k] == 1
    };
    ensures forall (k: int32) {
        result == 1 and 0 <= k and k < region->start implies
            arena->occupied[k] == old(arena->occupied[k])
    };
    ensures forall (k: int32) {
        result == 1 and region->end <= k and k < arena->capacity implies
            arena->occupied[k] == old(arena->occupied[k])
    };
    ensures forall (k: int32) {
        result == 1 and region->start <= k and k < region->end implies
            old(arena->occupied[k]) == 0
    };
} by {
    let { live: n } = unfold(st);
    step();
    step();
    step();
    step();
    branch {
        true => {
            step();
            let st = fold(arena_state(arena), { live: n, capacity: arena->capacity });
            let outcome = fold(arena_alloc_result(region), { model: ArenaAllocOutcome::Failure() });
            have result == 0 by {
                close();
            }
            have forall (k: int32) { result == 0 and 0 <= k and k < arena->capacity implies arena->occupied[k] == old(arena->occupied[k]) } by {
                intro() {
                    intro() {
                        have 0 <= k;
                        have k < arena->capacity;
                        close();
                    }
                }
            }
            close();
            have result == 0 or result == 1 by {
                close();
            }
            close();
            have to_integer(st.live) == (to_integer(old(st.live)) + to_integer(result)) by {
                close();
            }
            close();
            have arena->capacity == old(arena->capacity) by {
                close();
            }
            close();
            have arena->capacity <= 536870911 by {
                close();
            }
            close();
            have st.capacity == arena->capacity by {
                close();
            }
            close();
            have result == 0 implies outcome.model == ArenaAllocOutcome::Failure() by {
                intro() {
                    close();
                }
            }
            close();
            have result == 1 implies outcome.model == ArenaAllocOutcome::Success(region->start, region->end) by {
                intro() {
                    close();
                }
            }
            close();
            have result == 1 implies region->arena == arena by {
                intro() {
                    close();
                }
            }
            close();
            have result == 1 implies to_integer(region->end) == (to_integer(region->start) + to_integer(count)) by {
                intro() {
                    close();
                }
            }
            close();
            have result == 1 implies region->end <= arena->capacity by {
                intro() {
                    close();
                }
            }
            close();
            have result == 1 implies 0 <= region->start by {
                intro() {
                    close();
                }
            }
            close();
            have result == 1 implies region->start < region->end by {
                intro() {
                    close();
                }
            }
            close();
            have forall (k: int32) { result == 1 and region->start <= k and k < region->end implies arena->occupied[k] == 1 } by {
                intro() {
                    intro() {
                        have result == 1;
                        have not result == 1 by {
                            close();
                        }
                        close();
                    }
                }
            }
            close();
            have forall (k: int32) { result == 1 and 0 <= k and k < region->start implies arena->occupied[k] == old(arena->occupied[k]) } by {
                intro() {
                    intro() {
                        have result == 1;
                        have not result == 1 by {
                            close();
                        }
                        close();
                    }
                }
            }
            close();
            have forall (k: int32) { result == 1 and region->end <= k and k < arena->capacity implies arena->occupied[k] == old(arena->occupied[k]) } by {
                intro() {
                    intro() {
                        have result == 1;
                        have not result == 1 by {
                            close();
                        }
                        close();
                    }
                }
            }
            close();
            have forall (k: int32) { result == 1 and region->start <= k and k < region->end implies old(arena->occupied[k]) == 0 } by {
                intro() {
                    intro() {
                        have result == 1;
                        have not result == 1 by {
                            close();
                        }
                        close();
                    }
                }
            }
            close();
            close();
            close();
        }
        false => {}
    }
    branch {
        true => {
            step();
            let st = fold(arena_state(arena), { live: n, capacity: arena->capacity });
            let outcome = fold(arena_alloc_result(region), { model: ArenaAllocOutcome::Failure() });
            have result == 0 by {
                close();
            }
            have forall (k: int32) { result == 0 and 0 <= k and k < arena->capacity implies arena->occupied[k] == old(arena->occupied[k]) } by {
                intro() {
                    intro() {
                        have 0 <= k;
                        have k < arena->capacity;
                        close();
                    }
                }
            }
            close();
            have result == 0 or result == 1 by {
                close();
            }
            close();
            have to_integer(st.live) == (to_integer(old(st.live)) + to_integer(result)) by {
                close();
            }
            close();
            have arena->capacity == old(arena->capacity) by {
                close();
            }
            close();
            have arena->capacity <= 536870911 by {
                close();
            }
            close();
            have st.capacity == arena->capacity by {
                close();
            }
            close();
            have result == 0 implies outcome.model == ArenaAllocOutcome::Failure() by {
                intro() {
                    close();
                }
            }
            close();
            have result == 1 implies outcome.model == ArenaAllocOutcome::Success(region->start, region->end) by {
                intro() {
                    close();
                }
            }
            close();
            have result == 1 implies region->arena == arena by {
                intro() {
                    close();
                }
            }
            close();
            have result == 1 implies to_integer(region->end) == (to_integer(region->start) + to_integer(count)) by {
                intro() {
                    close();
                }
            }
            close();
            have result == 1 implies region->end <= arena->capacity by {
                intro() {
                    close();
                }
            }
            close();
            have result == 1 implies 0 <= region->start by {
                intro() {
                    close();
                }
            }
            close();
            have result == 1 implies region->start < region->end by {
                intro() {
                    close();
                }
            }
            close();
            have forall (k: int32) { result == 1 and region->start <= k and k < region->end implies arena->occupied[k] == 1 } by {
                intro() {
                    intro() {
                        have result == 1;
                        have not result == 1 by {
                            close();
                        }
                        close();
                    }
                }
            }
            close();
            have forall (k: int32) { result == 1 and 0 <= k and k < region->start implies arena->occupied[k] == old(arena->occupied[k]) } by {
                intro() {
                    intro() {
                        have result == 1;
                        have not result == 1 by {
                            close();
                        }
                        close();
                    }
                }
            }
            close();
            have forall (k: int32) { result == 1 and region->end <= k and k < arena->capacity implies arena->occupied[k] == old(arena->occupied[k]) } by {
                intro() {
                    intro() {
                        have result == 1;
                        have not result == 1 by {
                            close();
                        }
                        close();
                    }
                }
            }
            close();
            have forall (k: int32) { result == 1 and region->start <= k and k < region->end implies old(arena->occupied[k]) == 0 } by {
                intro() {
                    intro() {
                        have result == 1;
                        have not result == 1 by {
                            close();
                        }
                        close();
                    }
                }
            }
            close();
            close();
            close();
        }
        false => {}
    }
    have 0 < count by {
        close();
    }
    have count <= arena->capacity by {
        close();
    }
    unfold(arena_cells(arena->data, arena->occupied, arena->capacity));
    step();
    step();
    have 0 <= arena->capacity by {
        have 0 <= count by { apply(integer::int32_le_of_lt(0, count)); }
        apply(integer::int32_le_trans(0, count, arena->capacity));
    }
    have forall (k: int32) { 0 <= k and k < 0 implies arena->occupied[k] == 0 } by {
        intro() {
            intro() {
                have 0 <= k;
                have k < 0;
                have not k < 0 by {
                    close();
                }
                close();
            }
        }
    }
    have forall (k: int32) { 0 <= k and k < arena->capacity implies arena->occupied[k] == old(arena->occupied[k]) } by {
        intro() {
            intro() {
                have 0 <= k;
                have k < arena->capacity;
                close();
            }
        }
    }
    have viewable(arena->occupied[0..arena->capacity]) by {
        observe(old(arena->occupied)[0..old(arena->capacity)]);
    }
    let run = fold(arena_scan(arena->data, arena->occupied, arena->capacity), { lo: 0, hi: 0 });
    loop find_first_free_run {
        decreases (to_integer(arena->capacity) - to_integer(i));
        owns run: arena_scan(arena->data, arena->occupied, arena->capacity);
        invariant run.hi == i;
        invariant (to_integer(run.lo) + to_integer(run_length)) == to_integer(i);
        invariant 0 <= run_length and run_length <= count;
        invariant forall (k: int32) { 0 <= k and k < arena->capacity implies arena->occupied[k] == at(find_first_free_run.entry, arena->occupied[k]) };
        invariant arena->data == old(arena->data);
        invariant arena->occupied == old(arena->occupied);
        initialize by {
            have run.hi == i by {
                close();
            }
            have (to_integer(run.lo) + to_integer(run_length)) == to_integer(i) by {
                close();
            }
            have 0 <= run_length and run_length <= count by {
                all {
                    0 <= run_length => {
                        close();
                    }
                    run_length <= count => {
                        deduce(at(function.entry, 0) < at(function.entry, count));
                    }
                }
            }
            have forall (k: int32) { 0 <= k and k < arena->capacity implies arena->occupied[k] == at(find_first_free_run.entry, arena->occupied[k]) } by {
                close();
            }
            have arena->data == old(arena->data) by {
                close();
            }
            have arena->occupied == old(arena->occupied) by {
                close();
            }
        }
        maintain by {
            let { lo: lo, hi: hi } = unfold(run);
            have hi == i by {
                close();
            }
            have (to_integer(lo) + to_integer(run_length)) == to_integer(i) by {
                close();
            }
            have lo <= i by {
                close();
            }
            have 0 <= i by {
                deduce(0 <= lo, at(function.entry, lo) <= at(function.entry, i));
            }
            have (to_integer(i) + 1) <= to_integer(arena->capacity) by {
                deduce(to_integer(i) < to_integer(arena->capacity));
            }
            if arena->occupied[i] == 0 {
                have (to_integer(run_length) + 1) <= to_integer(count) by {
                    deduce(to_integer(run_length) < to_integer(count));
                }
                step();
                step();
                step();
                have forall (k: int32) { lo <= k and k < i implies arena->occupied[k] == 0 } by {
                    intro() {
                        intro() {
                            have lo <= k;
                            have k < i;
                            if k < at(find_first_free_run.head, i) {
                                have k < hi by {
                                    close();
                                }
                                instantiate(forall (j: int32) { lo <= j and j < hi implies arena->occupied[j] == 0 }, k);
                                close();
                            } else {
                                have k <= at(find_first_free_run.head, i) by {
                                    deduce( (at(region(13).entry, i) as int32) <
                                            (at(region(13).entry, arena->capacity) as int32), (k as int32) < (i as int32), (0 as int32) <= (at(region(13).entry, i) as int32), (at(function.entry, arena->capacity) as int32) <=
                                            (at(function.entry, 536870911) as int32) );
                                }
                                have k == at(find_first_free_run.head, i) by {
                                    deduce(k <= at(find_first_free_run.head, i), not k < at(region(13).entry, i));
                                }
                                rewrite(k, at(find_first_free_run.head, i));
                                close();
                            }
                        }
                    }
                }
                have to_integer(at(find_first_free_run.head, i)) < (to_integer(at(find_first_free_run.head, i)) + 1) by {
                    close();
                }
                have at(find_first_free_run.head, i) < i by {
                    deduce( (at(region(13).entry, i) as int32) < (at(region(13).entry,
                            arena->capacity) as int32) );
                }
                have at(find_first_free_run.head, i) <= i by {
                    apply(integer::int32_le_of_lt(at(find_first_free_run.head, i), i));
                }
                have lo <= i by {
                    deduce(lo <= at(region(13).entry, i), at(find_first_free_run.head, i) < i);
                }
                have i <= arena->capacity by {
                    deduce( (at(region(13).entry, i) as int32) < (at(region(13).entry,
                            arena->capacity) as int32) );
                }
                have to_integer(run_length) == (to_integer(at(find_first_free_run.head, run_length)) + 1) by {
                    have -2147483648 <= (to_integer(at(find_first_free_run.head, run_length)) + 1) by {
                        deduce(0 <= to_integer(at(find_first_free_run.head, run_length)));
                    }
                    have (to_integer(at(find_first_free_run.head, run_length)) + 1) <= 2147483647 by {
                        deduce( (let integer_value: Integer = to_integer(at(region(13).entry,
                                (i as int32))) + 1; integer_value) <= to_integer(at(region(0).entry,
                                (arena->capacity as int32))), (let integer_value: Integer = to_integer((lo as int32)) +
                                to_integer(at(region(13).entry, (run_length as int32)));
                                integer_value) == to_integer(at(region(13).entry, (i as int32))), 0 <= to_integer((lo as int32)), to_integer(at(region(0).entry, (arena->capacity as int32)))
                                <= 536870911 );
                    }
                    have to_integer(run_length) == (to_integer(at(find_first_free_run.head, run_length)) + 1) by {
                        deduce(-2147483648 <= (to_integer(at(find_first_free_run.head, run_length)) + 1), (to_integer(at(find_first_free_run.head, run_length)) + 1) <= 2147483647);
                    }
                    close();
                }
                have (to_integer(lo) + to_integer(at(find_first_free_run.head, run_length))) == to_integer(at(find_first_free_run.head, i)) by {
                    close();
                }
                have (to_integer(lo) + to_integer(run_length)) == to_integer(i) by {
                    have (to_integer(lo) + to_integer(run_length)) <= to_integer(i) by {
                        deduce( (to_integer(lo) + to_integer(at(find_first_free_run.head, run_length))) ==
                                to_integer(at(find_first_free_run.head, i)), to_integer(run_length) == (to_integer(at(find_first_free_run.head,
                                run_length)) + 1), to_integer(at(find_first_free_run.head, i)) < to_integer(i) );
                    }
                    have to_integer(i) <= (to_integer(lo) + to_integer(run_length)) by {
                        have -2147483648 <= (to_integer(at(find_first_free_run.head, run_length)) + 1) by {
                            deduce(0 <= to_integer(at(find_first_free_run.head, run_length)));
                        }
                        have (to_integer(at(find_first_free_run.head, run_length)) + 1) <= 2147483647 by {
                            deduce( (let integer_value: Integer =
                                    to_integer(at(region(13).entry, (i as int32))) + 1;
                                    integer_value) <= to_integer(at(region(0).entry,
                                    (arena->capacity as int32))), (to_integer(lo) + to_integer(at(find_first_free_run.head, run_length)))
                                    == to_integer(at(find_first_free_run.head, i)), 0 <= to_integer(lo), to_integer(at(region(0).entry, (arena->capacity as
                                    int32))) <= 536870911 );
                        }
                        have to_integer(run_length) == (to_integer(at(find_first_free_run.head, run_length)) + 1) by {
                            deduce( -2147483648 <= (to_integer(at(find_first_free_run.head, run_length)) +
                                    1), (to_integer(at(find_first_free_run.head, run_length)) + 1) <= 2147483647 );
                        }
                        have -2147483648 <= (to_integer(at(find_first_free_run.head, i)) + 1) by {
                            deduce(0 <= to_integer(at(find_first_free_run.head, i)));
                        }
                        have (to_integer(at(find_first_free_run.head, i)) + 1) <= 2147483647 by {
                            deduce( (let integer_value: Integer =
                                    to_integer(at(region(13).entry, (i as int32))) + 1;
                                    integer_value) <= to_integer(at(region(0).entry,
                                    (arena->capacity as int32))), to_integer(at(region(0).entry, (arena->capacity as
                                    int32))) <= 536870911 );
                        }
                        have to_integer(i) == (to_integer(at(find_first_free_run.head, i)) + 1) by {
                            deduce(-2147483648 <= (to_integer(at(find_first_free_run.head, i)) + 1), (to_integer(at(find_first_free_run.head, i)) + 1) <= 2147483647);
                        }
                        deduce( (to_integer(lo) + to_integer(at(find_first_free_run.head, run_length))) ==
                                to_integer(at(find_first_free_run.head, i)), to_integer(i) == (to_integer(at(find_first_free_run.head, i)) + 1), to_integer(run_length) == (to_integer(at(find_first_free_run.head,
                                run_length)) + 1) );
                    }
                    deduce((to_integer(lo) + to_integer(run_length)) <= to_integer(i), to_integer(i) <= (to_integer(lo) + to_integer(run_length)));
                }
                have 0 <= run_length and run_length <= count by {
                    all {
                        0 <= run_length => {
                            deduce( (at(region(13).entry, 0) as int32) <= (at(region(13).entry,
                                    run_length) as int32), (at(region(13).entry, run_length) as int32) <
                                    (at(region(13).entry, count) as int32) );
                        }
                        run_length <= count => {
                            close();
                        }
                    }
                }
                have viewable(arena->occupied[0..arena->capacity]) by {
                    observe(at(find_first_free_run.entry, arena->occupied)[0..at(find_first_free_run.entry, arena->capacity)]);
                }
                let run = fold(arena_scan(arena->data, arena->occupied, arena->capacity), { lo: lo, hi: i });
                have run.hi == i by {
                    close();
                }
                have (to_integer(run.lo) + to_integer(run_length)) == to_integer(i) by {
                    close();
                }
                have 0 <= at(find_first_free_run.head, i) by {
                    close();
                }
                have to_integer((at(find_first_free_run.head, i) + 1)) == (to_integer(at(find_first_free_run.head, i)) + 1) by {
                    have -2147483648 <= (to_integer(at(find_first_free_run.head, i)) + 1) by {
                        deduce(0 <= to_integer(at(find_first_free_run.head, i)));
                    }
                    have (to_integer(at(find_first_free_run.head, i)) + 1) <= 2147483647 by {
                        deduce( (let integer_value: Integer = to_integer(at(region(13).entry,
                                (i as int32))) + 1; integer_value) <= to_integer(at(region(0).entry,
                                (arena->capacity as int32))), to_integer(at(region(0).entry, (arena->capacity as int32)))
                                <= 536870911 );
                    }
                    have to_integer((at(find_first_free_run.head, i) + 1)) == (to_integer(at(find_first_free_run.head, i)) + 1) by {
                        deduce(-2147483648 <= (to_integer(at(find_first_free_run.head, i)) + 1), (to_integer(at(find_first_free_run.head, i)) + 1) <= 2147483647);
                    }
                    close();
                }
                have 0 <= (to_integer(arena->capacity) - to_integer((at(find_first_free_run.head, i) + 1))) by {
                    deduce( (let integer_value: Integer = to_integer(at(region(13).entry, (i
                            as int32))) + 1; integer_value) <= to_integer(at(region(0).entry,
                            (arena->capacity as int32))), to_integer((at(find_first_free_run.head, i) + 1)) == (to_integer(at(find_first_free_run.head,
                            i)) + 1) );
                }
                have forall (k: int32) { 0 <= k and k < arena->capacity implies arena->occupied[k] == at(find_first_free_run.entry, arena->occupied[k]) } by {
                    intro() {
                        intro() {
                            have 0 <= k;
                            have k < arena->capacity;
                            have at(find_first_free_run.head, arena->occupied[k]) == at(find_first_free_run.entry, arena->occupied[k]) by {
                                have at(find_first_free_run.head, 0) <= at(find_first_free_run.head, k) and at(find_first_free_run.head, k) < at(find_first_free_run.head, arena->capacity);
                                instantiate(forall (j: int32) { at(find_first_free_run.head, 0) <= at(find_first_free_run.head, j) and at(find_first_free_run.head, j) < at(find_first_free_run.head, arena->capacity) implies at(find_first_free_run.head, arena->occupied[j]) == at(find_first_free_run.entry, arena->occupied[j]) }, k);
                                close();
                            }
                            close();
                        }
                    }
                }
                have arena->data == old(arena->data) by {
                    close();
                }
                have arena->occupied == old(arena->occupied) by {
                    close();
                }
                have (to_integer(arena->capacity) - to_integer(i)) < at(region(13).entry, (to_integer(arena->capacity) - to_integer(i))) by {
                    rewrite(to_integer((at(find_first_free_run.head, i) + 1)), (to_integer(at(find_first_free_run.head, i)) + 1));
                    close();
                }
            } else {
                step();
                step();
                step();
                have forall (k: int32) { i <= k and k < i implies arena->occupied[k] == 0 } by {
                    intro() {
                        intro() {
                            have i <= k;
                            have k < i;
                            have not k < i by {
                                close();
                            }
                            close();
                        }
                    }
                }
                have 0 <= i by {
                    deduce( (0 as int32) <= (at(region(13).entry, i) as int32), (at(region(13).entry, i) as int32) < (at(region(13).entry,
                            arena->capacity) as int32) );
                }
                have i <= arena->capacity by {
                    deduce( (at(region(13).entry, i) as int32) < (at(region(13).entry,
                            arena->capacity) as int32) );
                }
                have viewable(arena->occupied[0..arena->capacity]) by {
                    observe(at(find_first_free_run.entry, arena->occupied)[0..at(find_first_free_run.entry, arena->capacity)]);
                }
                let run = fold(arena_scan(arena->data, arena->occupied, arena->capacity), { lo: i, hi: i });
                have 0 <= at(find_first_free_run.head, i) by {
                    close();
                }
                have to_integer((at(find_first_free_run.head, i) + 1)) == (to_integer(at(find_first_free_run.head, i)) + 1) by {
                    have -2147483648 <= (to_integer(at(find_first_free_run.head, i)) + 1) by {
                        deduce(0 <= to_integer(at(find_first_free_run.head, i)));
                    }
                    have (to_integer(at(find_first_free_run.head, i)) + 1) <= 2147483647 by {
                        deduce( (let integer_value: Integer = to_integer(at(region(13).entry,
                                (i as int32))) + 1; integer_value) <= to_integer(at(region(0).entry,
                                (arena->capacity as int32))), to_integer(at(region(0).entry, (arena->capacity as int32)))
                                <= 536870911 );
                    }
                    have to_integer((at(find_first_free_run.head, i) + 1)) == (to_integer(at(find_first_free_run.head, i)) + 1) by {
                        deduce(-2147483648 <= (to_integer(at(find_first_free_run.head, i)) + 1), (to_integer(at(find_first_free_run.head, i)) + 1) <= 2147483647);
                    }
                    close();
                }
                have 0 <= (to_integer(arena->capacity) - to_integer((at(find_first_free_run.head, i) + 1))) by {
                    deduce( (let integer_value: Integer = to_integer(at(region(13).entry, (i
                            as int32))) + 1; integer_value) <= to_integer(at(region(0).entry,
                            (arena->capacity as int32))), to_integer((at(find_first_free_run.head, i) + 1)) == (to_integer(at(find_first_free_run.head,
                            i)) + 1) );
                }
                have forall (k: int32) { 0 <= k and k < arena->capacity implies arena->occupied[k] == at(find_first_free_run.entry, arena->occupied[k]) } by {
                    intro() {
                        intro() {
                            have 0 <= k;
                            have k < arena->capacity;
                            have at(find_first_free_run.head, arena->occupied[k]) == at(find_first_free_run.entry, arena->occupied[k]) by {
                                have at(find_first_free_run.head, 0) <= at(find_first_free_run.head, k) and at(find_first_free_run.head, k) < at(find_first_free_run.head, arena->capacity);
                                instantiate(forall (j: int32) { at(find_first_free_run.head, 0) <= at(find_first_free_run.head, j) and at(find_first_free_run.head, j) < at(find_first_free_run.head, arena->capacity) implies at(find_first_free_run.head, arena->occupied[j]) == at(find_first_free_run.entry, arena->occupied[j]) }, k);
                                close();
                            }
                            close();
                        }
                    }
                }
                have run.hi == i by {
                    close();
                }
                have run.hi == i implies (to_integer(run.lo) + to_integer(run_length)) == to_integer(i) by {
                    intro() {
                        close();
                    }
                }
                have run.hi == i implies (to_integer(run.lo) + to_integer(run_length)) == to_integer(i) implies 0 <= run_length and run_length <= count by {
                    intro() {
                        intro() {
                            all {
                                0 <= run_length => {
                                    close();
                                }
                                run_length <= count => {
                                    deduce(at(function.entry, 0) < at(function.entry, count));
                                }
                            }
                        }
                    }
                }
                have run.hi == i implies (to_integer(run.lo) + to_integer(run_length)) == to_integer(i) implies 0 <= run_length and run_length <= count implies forall (k: int32) { 0 <= k and k < arena->capacity implies arena->occupied[k] == at(find_first_free_run.entry, arena->occupied[k]) } by {
                    intro() {
                        intro() {
                            intro() {
                                close();
                            }
                        }
                    }
                }
                have run.hi == i implies (to_integer(run.lo) + to_integer(run_length)) == to_integer(i) implies 0 <= run_length and run_length <= count implies forall (k: int32) { 0 <= k and k < arena->capacity implies arena->occupied[k] == at(find_first_free_run.entry, arena->occupied[k]) } implies arena->data == old(arena->data) by {
                    intro() {
                        intro() {
                            intro() {
                                intro() {
                                    close();
                                }
                            }
                        }
                    }
                }
                have run.hi == i implies (to_integer(run.lo) + to_integer(run_length)) == to_integer(i) implies 0 <= run_length and run_length <= count implies forall (k: int32) { 0 <= k and k < arena->capacity implies arena->occupied[k] == at(find_first_free_run.entry, arena->occupied[k]) } implies arena->data == old(arena->data) implies arena->occupied == old(arena->occupied) by {
                    intro() {
                        intro() {
                            intro() {
                                intro() {
                                    intro() {
                                        close();
                                    }
                                }
                            }
                        }
                    }
                }
                have (to_integer(arena->capacity) - to_integer(i)) < at(region(13).entry, (to_integer(arena->capacity) - to_integer(i))) by {
                    rewrite(to_integer((at(find_first_free_run.head, i) + 1)), (to_integer(at(find_first_free_run.head, i)) + 1));
                    close();
                }
            }
        }
    }
    let { lo: run_lo, hi: run_hi } = unfold(run);
    have forall (k: int32) { 0 <= k and k < arena->capacity implies arena->occupied[k] == old(arena->occupied[k]) } by {
        intro() {
            intro() {
                have 0 <= k;
                have k < arena->capacity;
                have arena->occupied[k] == old(arena->occupied[k]) by {
                    instantiate(forall (j: int32) { 0 <= j and j < arena->capacity implies arena->occupied[j] == at(find_first_free_run.entry, arena->occupied[j]) }, k);
                    close();
                }
                have at(find_first_free_run.entry, 0) <= at(find_first_free_run.entry, k) and at(find_first_free_run.entry, k) < at(find_first_free_run.entry, arena->capacity);
                instantiate(forall (j: int32) { at(find_first_free_run.entry, 0) <= at(find_first_free_run.entry, j) and at(find_first_free_run.entry, j) < at(find_first_free_run.entry, arena->capacity) implies at(find_first_free_run.entry, arena->occupied[j]) == old(arena->occupied[j]) }, k);
                rewrite(arena->occupied[k], at(find_first_free_run.entry, arena->occupied[k]));
                close();
            }
        }
    }
    if at(region(17).entry, run_length) < at(region(17).entry, count) {
        step();
        fold(arena_cells(arena->data, arena->occupied, arena->capacity));
        step();
        let st = fold(arena_state(arena), { live: n, capacity: arena->capacity });
        let outcome = fold(arena_alloc_result(region), { model: ArenaAllocOutcome::Failure() });
        have result == 0 by {
            close();
        }
        have forall (k: int32) { result == 0 and 0 <= k and k < arena->capacity implies arena->occupied[k] == old(arena->occupied[k]) } by {
            intro() {
                intro() {
                    have 0 <= k;
                    have k < arena->capacity;
                    have arena->occupied[k] == old(arena->occupied[k]) by {
                        have at(find_first_free_run.exit, 0) <= at(find_first_free_run.exit, k) and at(find_first_free_run.exit, k) < at(find_first_free_run.exit, arena->capacity);
                        instantiate(forall (j: int32) { at(find_first_free_run.exit, 0) <= at(find_first_free_run.exit, j) and at(find_first_free_run.exit, j) < at(find_first_free_run.exit, arena->capacity) implies at(find_first_free_run.exit, arena->occupied[j]) == old(arena->occupied[j]) }, k);
                        close();
                    }
                    close();
                }
            }
        }
        close();
        have result == 0 or result == 1 by {
            close();
        }
        close();
        have to_integer(st.live) == (to_integer(old(st.live)) + to_integer(result)) by {
            close();
        }
        close();
        have arena->capacity == old(arena->capacity) by {
            close();
        }
        close();
        have arena->capacity <= 536870911 by {
            close();
        }
        close();
        have st.capacity == arena->capacity by {
            close();
        }
        close();
        have result == 0 implies outcome.model == ArenaAllocOutcome::Failure() by {
            intro() {
                close();
            }
        }
        close();
        have result == 1 implies outcome.model == ArenaAllocOutcome::Success(region->start, region->end) by {
            intro() {
                close();
            }
        }
        close();
        have result == 1 implies region->arena == arena by {
            intro() {
                close();
            }
        }
        close();
        have result == 1 implies to_integer(region->end) == (to_integer(region->start) + to_integer(count)) by {
            intro() {
                close();
            }
        }
        close();
        have result == 1 implies region->end <= arena->capacity by {
            intro() {
                close();
            }
        }
        close();
        have result == 1 implies 0 <= region->start by {
            intro() {
                close();
            }
        }
        close();
        have result == 1 implies region->start < region->end by {
            intro() {
                close();
            }
        }
        close();
        have forall (k: int32) { result == 1 and region->start <= k and k < region->end implies arena->occupied[k] == 1 } by {
            intro() {
                intro() {
                    have result == 1;
                    have not result == 1 by {
                        close();
                    }
                    close();
                }
            }
        }
        close();
        have forall (k: int32) { result == 1 and 0 <= k and k < region->start implies arena->occupied[k] == old(arena->occupied[k]) } by {
            intro() {
                intro() {
                    have result == 1;
                    have not result == 1 by {
                        close();
                    }
                    close();
                }
            }
        }
        close();
        have forall (k: int32) { result == 1 and region->end <= k and k < arena->capacity implies arena->occupied[k] == old(arena->occupied[k]) } by {
            intro() {
                intro() {
                    have result == 1;
                    have not result == 1 by {
                        close();
                    }
                    close();
                }
            }
        }
        close();
        have forall (k: int32) { result == 1 and region->start <= k and k < region->end implies old(arena->occupied[k]) == 0 } by {
            intro() {
                intro() {
                    have result == 1;
                    have not result == 1 by {
                        close();
                    }
                    close();
                }
            }
        }
        close();
        close();
        close();
    } else {
        step();
        step();
        have run_length == count by {
            have at(loop(0).exit, run_length) <= at(loop(0).exit, count);
            deduce(at(loop(0).exit, run_length) <= at(loop(0).exit, count), not run_length < count);
        }
        have count == run_length by {
            close();
        }
        have (to_integer(run_lo) + to_integer(count)) == to_integer(i) by {
            close();
        }
        have 0 <= count by {
            close();
        }
        have defined((run_lo + count)) by {
            have (to_integer(run_lo) + to_integer(count)) >= -2147483648 by {
                deduce(0 < to_integer(count), 0 <= to_integer(run_lo));
            }
            have (to_integer(run_lo) + to_integer(count)) <= 2147483647 by {
                deduce( to_integer(count) <= to_integer(at(region(7).entry, arena->capacity)), to_integer(run_lo) <= to_integer(run_hi), to_integer(run_hi) <= to_integer(at(region(7).entry,
                        arena->capacity)), to_integer(at(region(7).entry, arena->capacity)) <= 536870911 );
            }
            close();
        }
        have to_integer(count) <= (to_integer(run_lo) + to_integer(count)) by {
            deduce(0 <= to_integer(run_lo));
        }
        have to_integer(i) == (to_integer(run_lo) + to_integer(count)) by {
            close();
        }
        have count <= i by {
            close();
        }
        have defined((i - count)) by {
            have at(loop(0).exit, 0) <= at(loop(0).exit, run_length);
            have at(loop(0).exit, run_length) <= at(loop(0).exit, count);
            have at(function.entry, arena->capacity) <= at(function.entry, 1073741823);
            have (let integer_value: Integer = to_integer((run_lo as int32)) + to_integer((count as int32)); integer_value) <= 2147483647;
            have (let integer_value: Integer = to_integer((run_lo as int32)) + to_integer((count as int32)); integer_value) >= -2147483648;
            have to_integer(at(function.entry, i)) <= 2147483647 by {
                deduce();
            }
            have -2147483648 <= (to_integer(at(function.entry, i)) - to_integer(at(function.entry, count))) by {
                deduce(at(function.entry, count) <= at(function.entry, i));
            }
            have (to_integer(at(function.entry, i)) - to_integer(at(function.entry, count))) <= 2147483647 by {
                deduce(at(function.entry, 0) <= at(function.entry, count), to_integer(at(function.entry, i)) <= 2147483647);
            }
            close();
        }
        step();
        have to_integer((i - count)) == (to_integer(i) - to_integer(count)) by {
            have -2147483648 <= (to_integer(i) - to_integer(count)) by {
                close();
            }
            have (to_integer(i) - to_integer(count)) <= 2147483647 by {
                close();
            }
            have to_integer((i - count)) == (to_integer(i) - to_integer(count)) by {
                deduce(-2147483648 <= (to_integer(i) - to_integer(count)), (to_integer(i) - to_integer(count)) <= 2147483647);
            }
            close();
        }
        have to_integer(i) - to_integer(count) == to_integer(run_lo) by {
            rewrite(to_integer(i), to_integer(run_lo) + to_integer(count));
            close();
        }
        have to_integer(start) == to_integer(run_lo) by {
            rewrite(to_integer(i - count), to_integer(i) - to_integer(count));
            close();
        }
        have start == run_lo by {
            close();
        }
        step();
        have end == i by {
            close();
        }
        have run_lo <= arena->capacity by {
            apply(integer::int32_le_trans(run_lo, run_hi, arena->capacity));
        }
        have start < end by {
            deduce( (at(function.entry, 0) as int32) < (at(function.entry, count) as int32), (at(function.entry, count) as int32) <= (at(function.entry, i) as int32), (at(region(7).entry, count) as int32) <= (at(region(7).entry,
                    arena->capacity) as int32), (at(function.entry, arena->capacity) as int32) <= (at(function.entry,
                    536870911) as int32) );
        }
        have forall (k: int32) { start <= k and k < end implies arena->occupied[k] == 0 } by {
            rewrite(start, run_lo);
            rewrite(end, i);
            rewrite(at(loop(0).exit, i), at(loop(0).exit, run.hi));
            close();
        }
        step();
        have i == start by {
            close();
        }
        have 0 <= start by {
            close();
        }
        have start <= end by {
            close();
        }
        have end <= arena->capacity by {
            close();
        }
        have forall (k: int32) { start <= k and k < start implies arena->occupied[k] == 1 } by {
            intro() {
                intro() {
                    have start <= k;
                    have k < start;
                    have not k < start by {
                        close();
                    }
                    close();
                }
            }
        }
        have forall (k: int32) { 0 <= k and k < arena->capacity implies arena->occupied[k] == old(arena->occupied[k]) } by {
            intro() {
                intro() {
                    have 0 <= k;
                    have k < arena->capacity;
                    have arena->occupied[k] == old(arena->occupied[k]) by {
                        have at(find_first_free_run.exit, 0) <= at(find_first_free_run.exit, k) and at(find_first_free_run.exit, k) < at(find_first_free_run.exit, arena->capacity);
                        instantiate(forall (j: int32) { at(find_first_free_run.exit, 0) <= at(find_first_free_run.exit, j) and at(find_first_free_run.exit, j) < at(find_first_free_run.exit, arena->capacity) implies at(find_first_free_run.exit, arena->occupied[j]) == old(arena->occupied[j]) }, k);
                        close();
                    }
                    close();
                }
            }
        }
        have forall (k: int32) { start <= k and k < end implies old(arena->occupied[k]) == 0 } by {
            intro() {
                intro() {
                    have start <= k;
                    have k < end;
                    have 0 <= start by { close(); }
                    have 0 <= k by {
                        apply(click::integer::int32_le_trans(0, start, k));
                    }
                    have k < arena->capacity by {
                        apply(integer::int32_lt_of_lt_of_le(k, end, arena->capacity));
                    }
                    have old(arena->occupied[k]) == 0 by {
                        instantiate(forall (j: int32) { start <= j and j < end implies arena->occupied[j] == 0 }, k);
                        close();
                    }
                    instantiate(forall (j: int32) { 0 <= j and j < arena->capacity implies arena->occupied[j] == old(arena->occupied[j]) }, k);
                    close();
                }
            }
        }
        have viewable(arena->occupied[0..arena->capacity]) by {
            observe(old(arena->occupied)[0..old(arena->capacity)]);
        }
        let w = fold(arena_window(arena->data, arena->occupied, arena->capacity, start, end), { next: start });
        loop mark_free_run {
            decreases (to_integer(end) - to_integer(i));
            owns w: arena_window(arena->data, arena->occupied, arena->capacity, start, end);
            invariant w.next == i;
            invariant forall (k: int32) { 0 <= k and k < start implies arena->occupied[k] == at(mark_free_run.entry, arena->occupied[k]) };
            invariant forall (k: int32) { end <= k and k < arena->capacity implies arena->occupied[k] == at(mark_free_run.entry, arena->occupied[k]) };
            invariant arena->data == old(arena->data);
            invariant arena->occupied == old(arena->occupied);
            initialize by {
                have w.next == i by {
                    close();
                }
                have forall (k: int32) { 0 <= k and k < start implies arena->occupied[k] == at(mark_free_run.entry, arena->occupied[k]) } by {
                    intro() {
                        intro() {
                            close();
                        }
                    }
                }
                have forall (k: int32) { end <= k and k < arena->capacity implies arena->occupied[k] == at(mark_free_run.entry, arena->occupied[k]) } by {
                    intro() {
                        intro() {
                            close();
                        }
                    }
                }
                have arena->data == old(arena->data) by {
                    close();
                }
                have arena->occupied == old(arena->occupied) by {
                    close();
                }
            }
            maintain by {
                let { next: m } = unfold(w);
                have m == i by {
                    close();
                }
                have m <= i by {
                    deduce( end == end, (at(region(24).entry, w.next) as int32) == (at(region(24).entry,
                            i) as int32) );
                }
                have i < end by {
                    close();
                }
                have end <= arena->capacity by {
                    close();
                }
                have arena->occupied[i] == 0 by {
                    instantiate(forall (k: int32) { m <= k and k < end implies arena->occupied[k] == 0 }, i);
                    close();
                }
                unfold(arena_window(arena->data, arena->occupied, arena->capacity, start, end)[i]);
                have start <= i by {
                    close();
                }
                have 0 <= start by { close(); }
                have 0 <= i by {
                    apply(click::integer::int32_le_trans(0, start, i));
                }
                have i < arena->capacity by {
                    apply(integer::int32_lt_of_lt_of_le(i, end, arena->capacity));
                }
                have contains(memory(*arena), memory(arena->occupied)) by {
                    close();
                }
                have separate(memory(arena->occupied), memory(arena->occupied[i])) by {
                    apply(selected_array_cell(memory(*arena), memory(arena->occupied), arena->occupied, arena->capacity, i));
                }
                have contains(memory(*arena), memory(arena->data)) by {
                    close();
                }
                have separate(memory(arena->data), memory(arena->occupied[i])) by {
                    apply(selected_array_cell(memory(*arena), memory(arena->data), arena->occupied, arena->capacity, i));
                }
                have separate(memory(arena->occupied), memory(old(arena->occupied)[i])) by {
                    rewrite(old(arena->occupied), arena->occupied);
                    close();
                }
                have separate(memory(arena->data), memory(old(arena->occupied)[i])) by {
                    rewrite(old(arena->occupied), arena->occupied);
                    close();
                }
                have contains(memory(*arena), memory(arena->capacity)) by { close(); }
                have separate(memory(arena->capacity), memory(arena->occupied[i])) by {
                    apply(selected_array_cell(memory(*arena), memory(arena->capacity), arena->occupied, arena->capacity, i));
                }
                step();
                have separate(statement(13).statement(0).footprint, memory(arena->occupied)) by {
                    close();
                }
                have arena->occupied == at(mark_free_run.head, arena->occupied) by {
                    preserve(memory(arena->occupied), statement(13).statement(0));
                }
                have arena->occupied == old(arena->occupied) by {
                    close();
                }
                have at(mark_free_run.head, separate(statement(13).statement(0).footprint, memory(arena->capacity))) by {
                    close();
                }
                have arena->capacity == at(mark_free_run.head, arena->capacity) by {
                    preserve(at(mark_free_run.head, memory(arena->capacity)), statement(13).statement(0));
                }
                have arena->capacity == old(arena->capacity) by { close(); }
                have separate(statement(13).statement(0).footprint, memory(arena->data)) by {
                    close();
                }
                have arena->data == at(mark_free_run.head, arena->data) by {
                    preserve(memory(arena->data), statement(13).statement(0));
                }
                have arena->data == old(arena->data) by {
                    close();
                }
                have forall (k: int32) { (to_integer(at(mark_free_run.head, i)) + 1) <= to_integer(k) and k < end implies arena->occupied[k] == 0 } by {
                    intro() {
                        intro() {
                            have (to_integer(at(mark_free_run.head, i)) + 1) <= to_integer(k);
                            have k < end;
                            have at(mark_free_run.head, i) < k by {
                                deduce( (let integer_value: Integer = to_integer((i as int32)) + 1;
                                        integer_value) <= to_integer((k as int32)) );
                            }
                            have at(mark_free_run.head, i) <= k by {
                                apply(integer::int32_le_of_lt(at(mark_free_run.head, i), k));
                            }
                            have m <= k by {
                                close();
                            }
                            have at(mark_free_run.head, arena->occupied[k]) == 0 by {
                                have at(mark_free_run.head, m) <= at(mark_free_run.head, k) and at(mark_free_run.head, k) < at(mark_free_run.head, end);
                                instantiate(forall (j: int32) { at(mark_free_run.head, m) <= at(mark_free_run.head, j) and at(mark_free_run.head, j) < at(mark_free_run.head, end) implies at(mark_free_run.head, arena->occupied[j]) == at(mark_free_run.head, 0) }, k);
                                close();
                            }
                            have 0 <= k by {
                                deduce( (at(function.entry, 0) as int32) <= (at(function.entry, i) as
                                        int32), (at(mark_free_run.head, i) as int32) <= (k as int32) );
                            }
                            have k < at(mark_free_run.head, arena->capacity) by {
                                apply(integer::int32_lt_of_lt_of_le(k, end, at(mark_free_run.head, arena->capacity)));
                            }
                            have at(mark_free_run.head, i) != k by { deduce(at(mark_free_run.head, i) < k); }
                            have at(mark_free_run.head, separate(memory(arena->occupied[i]), memory(arena->occupied[k]))) by {
                                apply(separation::separate_elements(at(mark_free_run.head, arena->occupied), at(mark_free_run.head, i), k));
                            }
                            have separate(statement(13).statement(0).footprint, memory(at(mark_free_run.head, arena->occupied)[k])) by {
                                close();
                            }
                            have at(statement(13).statement(0).exit, (let saved: int32* = at(mark_free_run.head, arena->occupied); saved[k]))
                                == at(statement(13).statement(0).entry, (let saved: int32* = at(mark_free_run.head, arena->occupied); saved[k])) by {
                                preserve(memory(at(mark_free_run.head, arena->occupied)[k]), statement(13).statement(0));
                            }
                            rewrite(arena->occupied, at(mark_free_run.head, arena->occupied));
                            close();
                        }
                    }
                }
                have forall (k: int32) { start <= k and to_integer(k) < (to_integer(at(mark_free_run.head, i)) + 1) implies arena->occupied[k] == 1 } by {
                    intro() {
                        intro() {
                            have start <= k;
                            have to_integer(k) < (to_integer(at(mark_free_run.head, i)) + 1);
                            if k < at(mark_free_run.head, i) {
                                have k < m by {
                                    close();
                                }
                                have at(mark_free_run.head, arena->occupied[k]) == 1 by {
                                    have at(mark_free_run.head, start) <= at(mark_free_run.head, k) and at(mark_free_run.head, k) < at(mark_free_run.head, m);
                                    instantiate(forall (j: int32) { at(mark_free_run.head, start) <= at(mark_free_run.head, j) and at(mark_free_run.head, j) < at(mark_free_run.head, m) implies at(mark_free_run.head, arena->occupied[j]) == at(mark_free_run.head, 1) }, k);
                                    close();
                                }
                                have 0 <= k by {
                                    apply(click::integer::int32_le_trans(0, start, k));
                                }
                                have at(mark_free_run.head, i) != k by { deduce(k < at(mark_free_run.head, i)); }
                                have at(mark_free_run.head, separate(memory(arena->occupied[i]), memory(arena->occupied[k]))) by {
                                    apply(separation::separate_elements(at(mark_free_run.head, arena->occupied), at(mark_free_run.head, i), k));
                                }
                                have separate(statement(13).statement(0).footprint, memory(at(mark_free_run.head, arena->occupied)[k])) by {
                                    close();
                                }
                                have at(statement(13).statement(0).exit, (let saved: int32* = at(mark_free_run.head, arena->occupied); saved[k]))
                                    == at(statement(13).statement(0).entry, (let saved: int32* = at(mark_free_run.head, arena->occupied); saved[k])) by {
                                    preserve(memory(at(mark_free_run.head, arena->occupied)[k]), statement(13).statement(0));
                                }
                                rewrite(arena->occupied, at(mark_free_run.head, arena->occupied));
                                close();
                            } else {
                                have k <= at(mark_free_run.head, i) by {
                                    deduce( (let integer_value: Integer = to_integer((k as int32));
                                            integer_value) < (to_integer((i as int32)) + 1) );
                                }
                                have k == at(mark_free_run.head, i) by {
                                    deduce(k <= at(mark_free_run.head, i), not k < i);
                                }
                                have at(statement(13).statement(0).exit,
                                    (let occupied: int32* = old(arena->occupied); occupied[i])) == 1 by { close(); }
                                rewrite(k, at(mark_free_run.head, i));
                                rewrite(arena->occupied, old(arena->occupied));
                                close();
                            }
                        }
                    }
                }
                step();
                have forall (k: int32) { 0 <= k and k < start implies arena->occupied[k] == at(mark_free_run.entry, arena->occupied[k]) } by {
                    intro() {
                        intro() {
                            have 0 <= k;
                            have k < start;
                            have at(mark_free_run.head, arena->occupied[k]) == at(mark_free_run.entry, arena->occupied[k]) by {
                                have at(mark_free_run.head, 0) <= at(mark_free_run.head, k) and at(mark_free_run.head, k) < at(mark_free_run.head, start);
                                instantiate(forall (j: int32) { at(mark_free_run.head, 0) <= at(mark_free_run.head, j) and at(mark_free_run.head, j) < at(mark_free_run.head, start) implies at(mark_free_run.head, arena->occupied[j]) == at(mark_free_run.entry, arena->occupied[j]) }, k);
                                close();
                            }
                            have k < at(mark_free_run.head, i) by {
                                apply(integer::int32_lt_of_lt_of_le(k, start, at(mark_free_run.head, i)));
                            }
                            have at(mark_free_run.head, i) != k by { deduce(k < at(mark_free_run.head, i)); }
                            have at(mark_free_run.head, separate(memory(arena->occupied[i]), memory(arena->occupied[k]))) by {
                                apply(separation::separate_elements(at(mark_free_run.head, arena->occupied), at(mark_free_run.head, i), k));
                            }
                            have separate(statement(13).statement(0).footprint, memory(at(mark_free_run.head, arena->occupied)[k])) by {
                                close();
                            }
                            have at(statement(13).statement(0).exit, (let saved: int32* = at(mark_free_run.head, arena->occupied); saved[k]))
                                == at(statement(13).statement(0).entry, (let saved: int32* = at(mark_free_run.head, arena->occupied); saved[k])) by {
                                preserve(memory(at(mark_free_run.head, arena->occupied)[k]), statement(13).statement(0));
                            }
                            rewrite(arena->occupied, at(mark_free_run.head, arena->occupied));
                            close();
                        }
                    }
                }
                have forall (k: int32) { end <= k and k < arena->capacity implies arena->occupied[k] == at(mark_free_run.entry, arena->occupied[k]) } by {
                    intro() {
                        intro() {
                            have end <= k;
                            have k < arena->capacity;
                            have k < at(mark_free_run.head, arena->capacity) by {
                                close();
                            }
                            have at(mark_free_run.head, arena->occupied[k]) == at(mark_free_run.entry, arena->occupied[k]) by {
                                have at(mark_free_run.head, end) <= at(mark_free_run.head, k) and at(mark_free_run.head, k) < at(mark_free_run.head, arena->capacity);
                                instantiate(forall (j: int32) { at(mark_free_run.head, end) <= at(mark_free_run.head, j) and at(mark_free_run.head, j) < at(mark_free_run.head, arena->capacity) implies at(mark_free_run.head, arena->occupied[j]) == at(mark_free_run.entry, arena->occupied[j]) }, k);
                                close();
                            }
                            have at(mark_free_run.head, i) < k by {
                                apply(integer::int32_lt_of_lt_of_le(at(mark_free_run.head, i), end, k));
                            }
                            have at(mark_free_run.head, i) <= k by {
                                apply(integer::int32_le_of_lt(at(mark_free_run.head, i), k));
                            }
                            have 0 <= k by {
                                deduce((0 as int32) <= (at(region(24).entry, i) as int32), (at(mark_free_run.head, i) as int32) <= (k as int32));
                            }
                            have at(mark_free_run.head, i) != k by { deduce(at(mark_free_run.head, i) < k); }
                            have at(mark_free_run.head, separate(memory(arena->occupied[i]), memory(arena->occupied[k]))) by {
                                apply(separation::separate_elements(at(mark_free_run.head, arena->occupied), at(mark_free_run.head, i), k));
                            }
                            have separate(statement(13).statement(0).footprint, memory(at(mark_free_run.head, arena->occupied)[k])) by {
                                close();
                            }
                            have at(statement(13).statement(0).exit, (let saved: int32* = at(mark_free_run.head, arena->occupied); saved[k]))
                                == at(statement(13).statement(0).entry, (let saved: int32* = at(mark_free_run.head, arena->occupied); saved[k])) by {
                                preserve(memory(at(mark_free_run.head, arena->occupied)[k]), statement(13).statement(0));
                            }
                            rewrite(arena->occupied, at(mark_free_run.head, arena->occupied));
                            close();
                        }
                    }
                }
                have forall (k: int32) { i <= k and k < end implies arena->occupied[k] == 0 } by {
                    intro() {
                        intro() {
                            have i <= k;
                            have k < end;
                            have (to_integer(at(mark_free_run.head, i)) + 1) <= to_integer(k) by {
                                have -2147483648 <= (to_integer(at(mark_free_run.head, i)) + 1) by {
                                    deduce(0 <= to_integer(at(mark_free_run.head, i)));
                                }
                                have (to_integer(at(mark_free_run.head, i)) + 1) <= 2147483647 by {
                                    deduce( (let integer_value: Integer = to_integer((run_lo as
                                            int32)) + to_integer((count as int32)); integer_value) <=
                                            2147483647, (let integer_value: Integer = to_integer((end as int32));
                                            integer_value) == (to_integer((run_lo as int32)) +
                                            to_integer((count as int32))), to_integer(at(mark_free_run.head, i)) < to_integer((let
                                            integer_value: Integer = to_integer((end as int32));
                                            integer_value)) );
                                }
                                have to_integer((i as int32)) == (to_integer(at(mark_free_run.head, i)) + 1) by {
                                    deduce(-2147483648 <= (to_integer(at(mark_free_run.head, i)) + 1), (to_integer(at(mark_free_run.head, i)) + 1) <= 2147483647);
                                }
                                rewrite(to_integer(at(mark_free_run.head, i)) + 1, to_integer(i));
                                close();
                            }
                            instantiate(forall (j: int32) { (to_integer(at(mark_free_run.head, i)) + 1) <= to_integer(j) and j < end implies arena->occupied[j] == 0 }, k);
                            close();
                        }
                    }
                }
                have forall (k: int32) { start <= k and k < i implies arena->occupied[k] == 1 } by {
                    intro() {
                        intro() {
                            have start <= k;
                            have k < i;
                            have to_integer(k) < (to_integer(at(mark_free_run.head, i)) + 1) by {
                                have -2147483648 <= (to_integer(at(mark_free_run.head, i)) + 1) by {
                                    deduce(0 <= to_integer(at(mark_free_run.head, i)));
                                }
                                have (to_integer(at(mark_free_run.head, i)) + 1) <= 2147483647 by {
                                    deduce( (let integer_value: Integer = to_integer((run_lo as
                                            int32)) + to_integer((count as int32)); integer_value) <=
                                            2147483647, (let integer_value: Integer = to_integer((end as int32));
                                            integer_value) == (to_integer((run_lo as int32)) +
                                            to_integer((count as int32))), to_integer(at(mark_free_run.head, i)) < to_integer((let
                                            integer_value: Integer = to_integer((end as int32));
                                            integer_value)) );
                                }
                                have to_integer((i as int32)) == (to_integer(at(mark_free_run.head, i)) + 1) by {
                                    deduce(-2147483648 <= (to_integer(at(mark_free_run.head, i)) + 1), (to_integer(at(mark_free_run.head, i)) + 1) <= 2147483647);
                                }
                                deduce(to_integer((i as int32)) == (to_integer(at(mark_free_run.head, i)) + 1), to_integer(k) < to_integer((i as int32)));
                            }
                            instantiate(forall (j: int32) { start <= j and to_integer(j) < (to_integer(at(mark_free_run.head, i)) + 1) implies arena->occupied[j] == 1 }, k);
                            close();
                        }
                    }
                }
                observe(at(mark_free_run.head, arena->occupied)[0..at(mark_free_run.head, arena->capacity)]);
                have forall (k: int32) { i <= k and k < end implies load<int32>((old(arena->occupied) + k)) == 0 } by {
                    intro() {
                        intro() {
                            instantiate(forall (j: int32) { i <= j and j < end implies arena->occupied[j] == 0 }, k);
                            have &arena->occupied[k] == old(&arena->occupied[k]) by {
                                close();
                            }
                            close();
                        }
                    }
                }
                have forall (k: int32) { start <= k and k < i implies load<int32>((old(arena->occupied) + k)) == 1 } by {
                    intro() {
                        intro() {
                            instantiate(forall (j: int32) { start <= j and j < i implies arena->occupied[j] == 1 }, k);
                            have &arena->occupied[k] == old(&arena->occupied[k]) by {
                                close();
                            }
                            close();
                        }
                    }
                }
                have to_integer(i) == (to_integer(at(mark_free_run.head, i)) + 1) by {
                    have -2147483648 <= (to_integer(at(mark_free_run.head, i)) + 1) by {
                        deduce(0 <= to_integer(at(mark_free_run.head, i)));
                    }
                    have (to_integer(at(mark_free_run.head, i)) + 1) <= 2147483647 by {
                        deduce( (let integer_value: Integer = to_integer((run_lo as int32)) +
                                to_integer((count as int32)); integer_value) <= 2147483647, (let integer_value: Integer = to_integer((end as int32));
                                integer_value) == (to_integer((run_lo as int32)) + to_integer((count
                                as int32))), to_integer(at(mark_free_run.head, i)) < to_integer((let integer_value:
                                Integer = to_integer((end as int32)); integer_value)) );
                    }
                    have to_integer(i) == (to_integer(at(mark_free_run.head, i)) + 1) by {
                        deduce(-2147483648 <= (to_integer(at(mark_free_run.head, i)) + 1), (to_integer(at(mark_free_run.head, i)) + 1) <= 2147483647);
                    }
                    close();
                }
                have start <= i by {
                    deduce(start <= at(mark_free_run.head, i), to_integer(i) == to_integer(at(mark_free_run.head, i)) + 1);
                }
                have i <= end by {
                    deduce(at(mark_free_run.head, i) < end, to_integer(i) == to_integer(at(mark_free_run.head, i)) + 1);
                }
                let w = fold(arena_window(old(arena->data), old(arena->occupied), old(arena->capacity), start, end), { next: i });
                have 0 <= (to_integer(end) - to_integer(i)) by {
                    deduce(to_integer(i) <= to_integer(end));
                }
                have (to_integer(end) - to_integer(i)) < (to_integer(end) - to_integer(at(mark_free_run.head, i))) by {
                    rewrite(to_integer(i), (to_integer(at(mark_free_run.head, i)) + 1));
                    close();
                }
                have w.next == i by {
                    close();
                }
                have w.next == i implies forall (k: int32) { 0 <= k and k < start implies arena->occupied[k] == at(mark_free_run.entry, arena->occupied[k]) } by {
                    intro() {
                        close();
                    }
                }
                have w.next == i implies forall (k: int32) { 0 <= k and k < start implies arena->occupied[k] == at(mark_free_run.entry, arena->occupied[k]) } implies forall (k: int32) { end <= k and k < arena->capacity implies arena->occupied[k] == at(mark_free_run.entry, arena->occupied[k]) } by {
                    intro() {
                        intro() {
                            close();
                        }
                    }
                }
                have w.next == i implies forall (k: int32) { 0 <= k and k < start implies arena->occupied[k] == at(mark_free_run.entry, arena->occupied[k]) } implies forall (k: int32) { end <= k and k < arena->capacity implies arena->occupied[k] == at(mark_free_run.entry, arena->occupied[k]) } implies arena->data == old(arena->data) by {
                    intro() {
                        intro() {
                            intro() {
                                close();
                            }
                        }
                    }
                }
                have w.next == i implies forall (k: int32) { 0 <= k and k < start implies arena->occupied[k] == at(mark_free_run.entry, arena->occupied[k]) } implies forall (k: int32) { end <= k and k < arena->capacity implies arena->occupied[k] == at(mark_free_run.entry, arena->occupied[k]) } implies arena->data == old(arena->data) implies arena->occupied == old(arena->occupied) by {
                    intro() {
                        intro() {
                            intro() {
                                intro() {
                                    close();
                                }
                            }
                        }
                    }
                }
            }
        }
        let { next: m } = unfold(w);
        have m <= end by {
            close();
        }
        have m == i by {
            close();
        }
        have not m < end by {
            close();
        }
        have m == end by {
            deduce(at(function.entry, m) <= at(function.entry, end), not at(function.entry, m) < at(function.entry, end));
        }
        have forall (k: int32) { start <= k and k < end implies arena->occupied[k] == 1 } by {
            intro() {
                intro() {
                    have start <= k;
                    have k < end;
                    have k < m by {
                        close();
                    }
                    instantiate(forall (j: int32) { start <= j and j < m implies arena->occupied[j] == 1 }, k);
                    close();
                }
            }
        }
        have forall (k: int32) { 0 <= k and k < start implies arena->occupied[k] == old(arena->occupied[k]) } by {
            intro() {
                intro() {
                    have 0 <= k;
                    have k < start;
                    have arena->occupied[k] == old(arena->occupied[k]) by {
                        instantiate(forall (j: int32) { 0 <= j and j < start implies arena->occupied[j] == at(mark_free_run.entry, arena->occupied[j]) }, k);
                        close();
                    }
                    have k < end by {
                        deduce(k < start, at(function.entry, start) < at(function.entry, end));
                    }
                    have k < arena->capacity by {
                        apply(integer::int32_lt_of_lt_of_le(k, end, arena->capacity));
                    }
                    have at(mark_free_run.entry, 0) <= at(mark_free_run.entry, k) and at(mark_free_run.entry, k) < at(mark_free_run.entry, arena->capacity);
                    instantiate(forall (j: int32) { at(mark_free_run.entry, 0) <= at(mark_free_run.entry, j) and at(mark_free_run.entry, j) < at(mark_free_run.entry, arena->capacity) implies at(mark_free_run.entry, arena->occupied[j]) == old(arena->occupied[j]) }, k);
                    close();
                }
            }
        }
        have forall (k: int32) { end <= k and k < arena->capacity implies arena->occupied[k] == old(arena->occupied[k]) } by {
            intro() {
                intro() {
                    have end <= k;
                    have k < arena->capacity;
                    have arena->occupied[k] == old(arena->occupied[k]) by {
                        instantiate(forall (j: int32) { end <= j and j < arena->capacity implies arena->occupied[j] == at(mark_free_run.entry, arena->occupied[j]) }, k);
                        close();
                    }
                    have 0 <= end by {
                        deduce( (at(function.entry, 0) as int32) <= (at(function.entry, count) as
                                int32), (count as int32) <= (end as int32) );
                    }
                    have 0 <= k by {
                        deduce( (at(function.entry, 0) as int32) <= (at(function.entry, end) as
                                int32), (end as int32) <= (k as int32) );
                    }
                    have at(mark_free_run.entry, 0) <= at(mark_free_run.entry, k) and at(mark_free_run.entry, k) < at(mark_free_run.entry, arena->capacity);
                    instantiate(forall (j: int32) { at(mark_free_run.entry, 0) <= at(mark_free_run.entry, j) and at(mark_free_run.entry, j) < at(mark_free_run.entry, arena->capacity) implies at(mark_free_run.entry, arena->occupied[j]) == old(arena->occupied[j]) }, k);
                    close();
                }
            }
        }
        step();
        step();
        step();
        have arena->live_regions == n by {
            close();
        }
        have n < 2147483647 by {
            close();
        }
        have defined((n + 1)) by {
            have at(loop(0).exit, 0) <= at(loop(0).exit, run_length);
            have at(loop(0).exit, run_length) <= at(loop(0).exit, count);
            have at(function.entry, arena->capacity) <= at(function.entry, 1073741823);
            have (let integer_value: Integer = to_integer((run_lo as int32)) + to_integer((count as int32)); integer_value) <= 2147483647;
            have (let integer_value: Integer = (to_integer((end as int32)) - to_integer((count as int32))); integer_value) <= 2147483647;
            have (let integer_value: Integer = to_integer((run_lo as int32)) + to_integer((count as int32)); integer_value) >= -2147483648;
            have (let integer_value: Integer = (to_integer((end as int32)) - to_integer((count as int32))); integer_value) >= -2147483648;
            deduce(at(function.entry, st.live) < at(function.entry, 2147483647));
        }
        step();
        have region->start == start by {
            close();
        }
        have region->end == end by {
            close();
        }
        have forall (k: int32) { region->start <= k and k < region->end implies arena->occupied[k] == 1 } by {
            intro() {
                intro() {
                    have region->start <= k;
                    have k < region->end;
                    have start <= k by {
                        close();
                    }
                    have k < end by {
                        close();
                    }
                    have 0 <= start by { close(); }
                    have 0 <= k by {
                        apply(click::integer::int32_le_trans(0, start, k));
                    }
                    have k < arena->capacity by {
                        apply(integer::int32_lt_of_lt_of_le(k, end, arena->capacity));
                    }
                    have at(mark_free_run.exit, start) <= at(mark_free_run.exit, k) and at(mark_free_run.exit, k) < at(mark_free_run.exit, end);
                    instantiate(forall (j: int32) { at(mark_free_run.exit, start) <= at(mark_free_run.exit, j) and at(mark_free_run.exit, j) < at(mark_free_run.exit, end) implies at(mark_free_run.exit, arena->occupied[j]) == at(mark_free_run.exit, 1) }, k);
                    have separate(memory(*region), memory(at(mark_free_run.exit, arena->occupied)[0..at(mark_free_run.exit, arena->capacity)])) by { close(); }
                    have contains(memory(*region), memory(region->arena)) by { close(); }
                    have separate(memory(region->arena), memory(at(mark_free_run.exit, arena->occupied)[k])) by {
                        apply(selected_array_cell(memory(*region), memory(region->arena), at(mark_free_run.exit, arena->occupied), at(mark_free_run.exit, arena->capacity), k));
                    }
                    have separate(statement(14).footprint, memory(at(mark_free_run.exit, arena->occupied)[k])) by {
                        close();
                    }
                    have at(statement(14).exit, (let saved: int32* = at(mark_free_run.exit, arena->occupied); saved[k])) == at(statement(14).entry, (let saved: int32* = at(mark_free_run.exit, arena->occupied); saved[k])) by {
                        preserve(memory(at(mark_free_run.exit, arena->occupied)[k]), statement(14));
                    }
                    have separate(memory(*region), memory(at(mark_free_run.exit, arena->occupied)[0..at(mark_free_run.exit, arena->capacity)])) by { close(); }
                    have contains(memory(*region), memory(region->start)) by { close(); }
                    have separate(memory(region->start), memory(at(mark_free_run.exit, arena->occupied)[k])) by {
                        apply(selected_array_cell(memory(*region), memory(region->start), at(mark_free_run.exit, arena->occupied), at(mark_free_run.exit, arena->capacity), k));
                    }
                    have separate(statement(15).footprint, memory(at(mark_free_run.exit, arena->occupied)[k])) by {
                        close();
                    }
                    have at(statement(15).exit, (let saved: int32* = at(mark_free_run.exit, arena->occupied); saved[k])) == at(statement(15).entry, (let saved: int32* = at(mark_free_run.exit, arena->occupied); saved[k])) by {
                        preserve(memory(at(mark_free_run.exit, arena->occupied)[k]), statement(15));
                    }
                    have separate(memory(*region), memory(at(mark_free_run.exit, arena->occupied)[0..at(mark_free_run.exit, arena->capacity)])) by { close(); }
                    have contains(memory(*region), memory(region->end)) by { close(); }
                    have separate(memory(region->end), memory(at(mark_free_run.exit, arena->occupied)[k])) by {
                        apply(selected_array_cell(memory(*region), memory(region->end), at(mark_free_run.exit, arena->occupied), at(mark_free_run.exit, arena->capacity), k));
                    }
                    have separate(statement(16).footprint, memory(at(mark_free_run.exit, arena->occupied)[k])) by {
                        close();
                    }
                    have at(statement(16).exit, (let saved: int32* = at(mark_free_run.exit, arena->occupied); saved[k])) == at(statement(16).entry, (let saved: int32* = at(mark_free_run.exit, arena->occupied); saved[k])) by {
                        preserve(memory(at(mark_free_run.exit, arena->occupied)[k]), statement(16));
                    }
                    have separate(memory(*arena), memory(at(mark_free_run.exit, arena->occupied)[0..at(mark_free_run.exit, arena->capacity)])) by { close(); }
                    have contains(memory(*arena), memory(arena->live_regions)) by { close(); }
                    have separate(memory(arena->live_regions), memory(at(mark_free_run.exit, arena->occupied)[k])) by {
                        apply(selected_array_cell(memory(*arena), memory(arena->live_regions), at(mark_free_run.exit, arena->occupied), at(mark_free_run.exit, arena->capacity), k));
                    }
                    have separate(statement(17).footprint, memory(at(mark_free_run.exit, arena->occupied)[k])) by {
                        close();
                    }
                    have at(statement(17).exit, (let saved: int32* = at(mark_free_run.exit, arena->occupied); saved[k])) == at(statement(17).entry, (let saved: int32* = at(mark_free_run.exit, arena->occupied); saved[k])) by {
                        preserve(memory(at(mark_free_run.exit, arena->occupied)[k]), statement(17));
                    }
                    close();
                }
            }
        }
        have forall (k: int32) { 0 <= k and k < region->start implies arena->occupied[k] == old(arena->occupied[k]) } by {
            intro() {
                intro() {
                    have 0 <= k;
                    have k < region->start;
                    have k < start by {
                        close();
                    }
                    have k < end by {
                        deduce(at(function.entry, k) < at(function.entry, start), at(function.entry, start) < at(function.entry, end));
                    }
                    have k < arena->capacity by {
                        apply(integer::int32_lt_of_lt_of_le(k, end, arena->capacity));
                    }
                    have at(mark_free_run.exit, 0) <= at(mark_free_run.exit, k) and at(mark_free_run.exit, k) < at(mark_free_run.exit, start);
                    instantiate(forall (j: int32) { at(mark_free_run.exit, 0) <= at(mark_free_run.exit, j) and at(mark_free_run.exit, j) < at(mark_free_run.exit, start) implies at(mark_free_run.exit, arena->occupied[j]) == old(arena->occupied[j]) }, k);
                    have separate(memory(*region), memory(at(mark_free_run.exit, arena->occupied)[0..at(mark_free_run.exit, arena->capacity)])) by { close(); }
                    have contains(memory(*region), memory(region->arena)) by { close(); }
                    have separate(memory(region->arena), memory(at(mark_free_run.exit, arena->occupied)[k])) by {
                        apply(selected_array_cell(memory(*region), memory(region->arena), at(mark_free_run.exit, arena->occupied), at(mark_free_run.exit, arena->capacity), k));
                    }
                    have separate(statement(14).footprint, memory(at(mark_free_run.exit, arena->occupied)[k])) by {
                        close();
                    }
                    have at(statement(14).exit, (let saved: int32* = at(mark_free_run.exit, arena->occupied); saved[k])) == at(statement(14).entry, (let saved: int32* = at(mark_free_run.exit, arena->occupied); saved[k])) by {
                        preserve(memory(at(mark_free_run.exit, arena->occupied)[k]), statement(14));
                    }
                    have separate(memory(*region), memory(at(mark_free_run.exit, arena->occupied)[0..at(mark_free_run.exit, arena->capacity)])) by { close(); }
                    have contains(memory(*region), memory(region->start)) by { close(); }
                    have separate(memory(region->start), memory(at(mark_free_run.exit, arena->occupied)[k])) by {
                        apply(selected_array_cell(memory(*region), memory(region->start), at(mark_free_run.exit, arena->occupied), at(mark_free_run.exit, arena->capacity), k));
                    }
                    have separate(statement(15).footprint, memory(at(mark_free_run.exit, arena->occupied)[k])) by {
                        close();
                    }
                    have at(statement(15).exit, (let saved: int32* = at(mark_free_run.exit, arena->occupied); saved[k])) == at(statement(15).entry, (let saved: int32* = at(mark_free_run.exit, arena->occupied); saved[k])) by {
                        preserve(memory(at(mark_free_run.exit, arena->occupied)[k]), statement(15));
                    }
                    have separate(memory(*region), memory(at(mark_free_run.exit, arena->occupied)[0..at(mark_free_run.exit, arena->capacity)])) by { close(); }
                    have contains(memory(*region), memory(region->end)) by { close(); }
                    have separate(memory(region->end), memory(at(mark_free_run.exit, arena->occupied)[k])) by {
                        apply(selected_array_cell(memory(*region), memory(region->end), at(mark_free_run.exit, arena->occupied), at(mark_free_run.exit, arena->capacity), k));
                    }
                    have separate(statement(16).footprint, memory(at(mark_free_run.exit, arena->occupied)[k])) by {
                        close();
                    }
                    have at(statement(16).exit, (let saved: int32* = at(mark_free_run.exit, arena->occupied); saved[k])) == at(statement(16).entry, (let saved: int32* = at(mark_free_run.exit, arena->occupied); saved[k])) by {
                        preserve(memory(at(mark_free_run.exit, arena->occupied)[k]), statement(16));
                    }
                    have separate(memory(*arena), memory(at(mark_free_run.exit, arena->occupied)[0..at(mark_free_run.exit, arena->capacity)])) by { close(); }
                    have contains(memory(*arena), memory(arena->live_regions)) by { close(); }
                    have separate(memory(arena->live_regions), memory(at(mark_free_run.exit, arena->occupied)[k])) by {
                        apply(selected_array_cell(memory(*arena), memory(arena->live_regions), at(mark_free_run.exit, arena->occupied), at(mark_free_run.exit, arena->capacity), k));
                    }
                    have separate(statement(17).footprint, memory(at(mark_free_run.exit, arena->occupied)[k])) by {
                        close();
                    }
                    have at(statement(17).exit, (let saved: int32* = at(mark_free_run.exit, arena->occupied); saved[k])) == at(statement(17).entry, (let saved: int32* = at(mark_free_run.exit, arena->occupied); saved[k])) by {
                        preserve(memory(at(mark_free_run.exit, arena->occupied)[k]), statement(17));
                    }
                    close();
                }
            }
        }
        have forall (k: int32) { region->end <= k and k < arena->capacity implies arena->occupied[k] == old(arena->occupied[k]) } by {
            intro() {
                intro() {
                    have region->end <= k;
                    have k < arena->capacity;
                    have end <= k by {
                        close();
                    }
                    have 0 <= end by {
                        deduce( (at(function.entry, 0) as int32) <= (at(function.entry, count) as
                                int32), (count as int32) <= (end as int32) );
                    }
                    have 0 <= k by {
                        deduce( (at(function.entry, 0) as int32) <= (at(function.entry, end) as
                                int32), (at(function.entry, end) as int32) <= (at(function.entry, k) as
                                int32) );
                    }
                    have at(mark_free_run.exit, end) <= at(mark_free_run.exit, k) and at(mark_free_run.exit, k) < at(mark_free_run.exit, arena->capacity);
                    instantiate(forall (j: int32) { at(mark_free_run.exit, end) <= at(mark_free_run.exit, j) and at(mark_free_run.exit, j) < at(mark_free_run.exit, arena->capacity) implies at(mark_free_run.exit, arena->occupied[j]) == old(arena->occupied[j]) }, k);
                    have separate(memory(*region), memory(at(mark_free_run.exit, arena->occupied)[0..at(mark_free_run.exit, arena->capacity)])) by { close(); }
                    have contains(memory(*region), memory(region->arena)) by { close(); }
                    have separate(memory(region->arena), memory(at(mark_free_run.exit, arena->occupied)[k])) by {
                        apply(selected_array_cell(memory(*region), memory(region->arena), at(mark_free_run.exit, arena->occupied), at(mark_free_run.exit, arena->capacity), k));
                    }
                    have separate(statement(14).footprint, memory(at(mark_free_run.exit, arena->occupied)[k])) by {
                        close();
                    }
                    have at(statement(14).exit, (let saved: int32* = at(mark_free_run.exit, arena->occupied); saved[k])) == at(statement(14).entry, (let saved: int32* = at(mark_free_run.exit, arena->occupied); saved[k])) by {
                        preserve(memory(at(mark_free_run.exit, arena->occupied)[k]), statement(14));
                    }
                    have separate(memory(*region), memory(at(mark_free_run.exit, arena->occupied)[0..at(mark_free_run.exit, arena->capacity)])) by { close(); }
                    have contains(memory(*region), memory(region->start)) by { close(); }
                    have separate(memory(region->start), memory(at(mark_free_run.exit, arena->occupied)[k])) by {
                        apply(selected_array_cell(memory(*region), memory(region->start), at(mark_free_run.exit, arena->occupied), at(mark_free_run.exit, arena->capacity), k));
                    }
                    have separate(statement(15).footprint, memory(at(mark_free_run.exit, arena->occupied)[k])) by {
                        close();
                    }
                    have at(statement(15).exit, (let saved: int32* = at(mark_free_run.exit, arena->occupied); saved[k])) == at(statement(15).entry, (let saved: int32* = at(mark_free_run.exit, arena->occupied); saved[k])) by {
                        preserve(memory(at(mark_free_run.exit, arena->occupied)[k]), statement(15));
                    }
                    have separate(memory(*region), memory(at(mark_free_run.exit, arena->occupied)[0..at(mark_free_run.exit, arena->capacity)])) by { close(); }
                    have contains(memory(*region), memory(region->end)) by { close(); }
                    have separate(memory(region->end), memory(at(mark_free_run.exit, arena->occupied)[k])) by {
                        apply(selected_array_cell(memory(*region), memory(region->end), at(mark_free_run.exit, arena->occupied), at(mark_free_run.exit, arena->capacity), k));
                    }
                    have separate(statement(16).footprint, memory(at(mark_free_run.exit, arena->occupied)[k])) by {
                        close();
                    }
                    have at(statement(16).exit, (let saved: int32* = at(mark_free_run.exit, arena->occupied); saved[k])) == at(statement(16).entry, (let saved: int32* = at(mark_free_run.exit, arena->occupied); saved[k])) by {
                        preserve(memory(at(mark_free_run.exit, arena->occupied)[k]), statement(16));
                    }
                    have separate(memory(*arena), memory(at(mark_free_run.exit, arena->occupied)[0..at(mark_free_run.exit, arena->capacity)])) by { close(); }
                    have contains(memory(*arena), memory(arena->live_regions)) by { close(); }
                    have separate(memory(arena->live_regions), memory(at(mark_free_run.exit, arena->occupied)[k])) by {
                        apply(selected_array_cell(memory(*arena), memory(arena->live_regions), at(mark_free_run.exit, arena->occupied), at(mark_free_run.exit, arena->capacity), k));
                    }
                    have separate(statement(17).footprint, memory(at(mark_free_run.exit, arena->occupied)[k])) by {
                        close();
                    }
                    have at(statement(17).exit, (let saved: int32* = at(mark_free_run.exit, arena->occupied); saved[k])) == at(statement(17).entry, (let saved: int32* = at(mark_free_run.exit, arena->occupied); saved[k])) by {
                        preserve(memory(at(mark_free_run.exit, arena->occupied)[k]), statement(17));
                    }
                    close();
                }
            }
        }
        have forall (k: int32) { region->start <= k and k < region->end implies old(arena->occupied[k]) == 0 } by {
            intro() {
                intro() {
                    have region->start <= k;
                    have k < region->end;
                    have start <= k by {
                        close();
                    }
                    have k < end by {
                        close();
                    }
                    instantiate(forall (j: int32) { start <= j and j < end implies old(arena->occupied[j]) == 0 }, k);
                    close();
                }
            }
        }
        fold(arena_cells(arena->data, arena->occupied, arena->capacity));
        let allocated = fold(arena_region(region), { start: start, end: end });
        let st = fold(arena_state(arena), { live: (n + 1), capacity: arena->capacity });
        let outcome = fold(arena_alloc_result(region), { model: ArenaAllocOutcome::Success(start, end), allocated: allocated });
        step();
        have result == 1 by {
            close();
        }
        have forall (k: int32) { result == 0 and 0 <= k and k < arena->capacity implies arena->occupied[k] == old(arena->occupied[k]) } by {
            intro() {
                intro() {
                    have result == 0;
                    have not result == 0 by {
                        close();
                    }
                    close();
                }
            }
        }
        close();
        have result == 0 or result == 1 by {
            close();
        }
        close();
        have to_integer(st.live) == (to_integer(old(st.live)) + to_integer(result)) by {
            have -2147483648 <= (to_integer(old(st.live)) + 1) by {
                close();
            }
            have (to_integer(old(st.live)) + 1) <= 2147483647 by {
                close();
            }
            have to_integer(st.live) == (to_integer(old(st.live)) + 1) by {
                deduce(-2147483648 <= (to_integer(old(st.live)) + 1), (to_integer(old(st.live)) + 1) <= 2147483647);
            }
            close();
        }
        close();
        have arena->capacity == old(arena->capacity) by {
            close();
        }
        close();
        have arena->capacity <= 536870911 by {
            close();
        }
        close();
        have st.capacity == arena->capacity by {
            close();
        }
        close();
        have result == 0 implies outcome.model == ArenaAllocOutcome::Failure() by {
            intro() {
                close();
            }
        }
        close();
        have result == 1 implies outcome.model == ArenaAllocOutcome::Success(region->start, region->end) by {
            intro() {
                close();
            }
        }
        close();
        have result == 1 implies region->arena == arena by {
            intro() {
                close();
            }
        }
        close();
        have result == 1 implies to_integer(region->end) == (to_integer(region->start) + to_integer(count)) by {
            intro() {
                close();
            }
        }
        close();
        have result == 1 implies region->end <= arena->capacity by {
            intro() {
                close();
            }
        }
        close();
        have result == 1 implies 0 <= region->start by {
            intro() {
                close();
            }
        }
        close();
        have result == 1 implies region->start < region->end by {
            intro() {
                close();
            }
        }
        close();
        have forall (k: int32) { result == 1 and region->start <= k and k < region->end implies arena->occupied[k] == 1 } by {
            intro() {
                intro() {
                    have region->start <= k;
                    have k < region->end;
                    have arena->occupied[k] == 1 by {
                        have at(statement(18).entry, region->start) <= at(statement(18).entry, k) and at(statement(18).entry, k) < at(statement(18).entry, region->end);
                        instantiate(forall (j: int32) { at(statement(18).entry, region->start) <= at(statement(18).entry, j) and at(statement(18).entry, j) < at(statement(18).entry, region->end) implies at(statement(18).entry, arena->occupied[j]) == at(statement(18).entry, 1) }, k);
                        close();
                    }
                    close();
                }
            }
        }
        close();
        have forall (k: int32) { result == 1 and 0 <= k and k < region->start implies arena->occupied[k] == old(arena->occupied[k]) } by {
            intro() {
                intro() {
                    have 0 <= k;
                    have k < region->start;
                    have arena->occupied[k] == old(arena->occupied[k]) by {
                        have at(statement(18).entry, 0) <= at(statement(18).entry, k) and at(statement(18).entry, k) < at(statement(18).entry, region->start);
                        instantiate(forall (j: int32) { at(statement(18).entry, 0) <= at(statement(18).entry, j) and at(statement(18).entry, j) < at(statement(18).entry, region->start) implies at(statement(18).entry, arena->occupied[j]) == old(arena->occupied[j]) }, k);
                        close();
                    }
                    close();
                }
            }
        }
        close();
        have forall (k: int32) { result == 1 and region->end <= k and k < arena->capacity implies arena->occupied[k] == old(arena->occupied[k]) } by {
            intro() {
                intro() {
                    have region->end <= k;
                    have k < arena->capacity;
                    have arena->occupied[k] == old(arena->occupied[k]) by {
                        have at(statement(18).entry, region->end) <= at(statement(18).entry, k) and at(statement(18).entry, k) < at(statement(18).entry, arena->capacity);
                        instantiate(forall (j: int32) { at(statement(18).entry, region->end) <= at(statement(18).entry, j) and at(statement(18).entry, j) < at(statement(18).entry, arena->capacity) implies at(statement(18).entry, arena->occupied[j]) == old(arena->occupied[j]) }, k);
                        close();
                    }
                    close();
                }
            }
        }
        close();
        have forall (k: int32) { result == 1 and region->start <= k and k < region->end implies old(arena->occupied[k]) == 0 } by {
            intro() {
                intro() {
                    have region->start <= k;
                    have k < region->end;
                    have at(statement(18).entry, region->start) <= at(statement(18).entry, k) and at(statement(18).entry, k) < at(statement(18).entry, region->end);
                    instantiate(forall (j: int32) { at(statement(18).entry, region->start) <= at(statement(18).entry, j) and at(statement(18).entry, j) < at(statement(18).entry, region->end) implies old(arena->occupied[j]) == 0 }, k);
                    close();
                }
            }
        }
        close();
        close();
        close();
    }
}

verifying "arena_free.c";

void arena_free(struct region* region) {
    consumes r: arena_region(region);
    consumes st: arena_state(region->arena);
    requires 1 <= st.live;
    requires r.end <= st.capacity;
    produces *region;
    produces after: arena_state(region->arena);

    ensures region->arena == old(region->arena);
    ensures region->start == old(r.start);
    ensures region->end == old(r.end);
    ensures after.live == old(st.live) - 1;
    ensures after.capacity == old(st.capacity);
    ensures region->arena->capacity == old(region->arena->capacity);
    ensures forall (k: int32) {
        region->start <= k and k < region->end implies region->arena->occupied[k] == 0
    };
    ensures forall (k: int32) {
        0 <= k and k < region->start implies
            region->arena->occupied[k] == old(region->arena->occupied[k])
    };
    ensures forall (k: int32) {
        region->end <= k and k < region->arena->capacity implies
            region->arena->occupied[k] == old(region->arena->occupied[k])
    };
} by {
    let { live: n, capacity: c } = unfold(st);
    let { start: s, end: e } = unfold(r);
    unfold(arena_cells(region->arena->data, region->arena->occupied, region->arena->capacity));
    have viewable(region->arena->occupied[0..region->arena->capacity]) by {
        close();
    }
    have separate(memory(*region), memory(region->arena->occupied[0..region->arena->capacity])) by {
        close();
    }
    step();
    have separate(statement(0).footprint, memory(region->arena)) by {
        deduce();
    }
    have region->arena == at(statement(0).entry, region->arena) by {
        preserve(memory(region->arena), statement(0));
    }
    have separate(statement(0).footprint, memory(region->arena->data)) by {
        deduce();
    }
    have region->arena->data == at(statement(0).entry, region->arena->data) by {
        preserve(memory(region->arena->data), statement(0));
    }
    have separate(statement(0).footprint, memory(region->arena->occupied)) by {
        deduce();
    }
    have region->arena->occupied == at(statement(0).entry, region->arena->occupied) by {
        preserve(memory(region->arena->occupied), statement(0));
    }
    step();
    have separate(statement(1).footprint, memory(region->arena)) by {
        deduce();
    }
    have region->arena == at(statement(1).entry, region->arena) by {
        preserve(memory(region->arena), statement(1));
    }
    have separate(statement(1).footprint, memory(region->arena->data)) by {
        deduce();
    }
    have region->arena->data == at(statement(1).entry, region->arena->data) by {
        preserve(memory(region->arena->data), statement(1));
    }
    have separate(statement(1).footprint, memory(region->arena->occupied)) by {
        deduce();
    }
    have region->arena->occupied == at(statement(1).entry, region->arena->occupied) by {
        preserve(memory(region->arena->occupied), statement(1));
    }
    step();
    have separate(statement(2).footprint, memory(region->arena)) by {
        deduce();
    }
    have region->arena == at(statement(2).entry, region->arena) by {
        preserve(memory(region->arena), statement(2));
    }
    have separate(statement(2).footprint, memory(region->arena->data)) by {
        deduce();
    }
    have region->arena->data == at(statement(2).entry, region->arena->data) by {
        preserve(memory(region->arena->data), statement(2));
    }
    have separate(statement(2).footprint, memory(region->arena->occupied)) by {
        deduce();
    }
    have region->arena->occupied == at(statement(2).entry, region->arena->occupied) by {
        preserve(memory(region->arena->occupied), statement(2));
    }
    step();
    have separate(statement(3).footprint, memory(region->arena)) by {
        deduce();
    }
    have region->arena == at(statement(3).entry, region->arena) by {
        preserve(memory(region->arena), statement(3));
    }
    have separate(statement(3).footprint, memory(region->arena->data)) by {
        deduce();
    }
    have region->arena->data == at(statement(3).entry, region->arena->data) by {
        preserve(memory(region->arena->data), statement(3));
    }
    have separate(statement(3).footprint, memory(region->arena->occupied)) by {
        deduce();
    }
    have region->arena->occupied == at(statement(3).entry, region->arena->occupied) by {
        preserve(memory(region->arena->occupied), statement(3));
    }
    have arena == region->arena by {
        close();
    }
    have e <= c by {
        close();
    }
    have arena->capacity == c by {
        close();
    }
    have e <= arena->capacity by {
        close();
    }
    have forall (k: int32) { region->start <= k and k < region->start implies arena->occupied[k] == 0 } by {
        intro() {
            intro() {
                have region->start <= k;
                have k < region->start;
                have not k < region->start by {
                    close();
                }
                close();
            }
        }
    }
    have viewable(arena->occupied[0..arena->capacity]) by {
        observe(at(statement(0).entry, region->arena->occupied)[0..at(statement(0).entry, region->arena->capacity)]);
    }
    have forall (k: int32) { 0 <= k and k < arena->capacity implies arena->occupied[k] == old(region->arena->occupied[k]) } by {
        intro() {
            intro() {
                have 0 <= k;
                have k < arena->capacity;
                have separate(statement(0).footprint, memory(at(statement(0).entry, region->arena->occupied)[k])) by {
                    deduce();
                }
                have at(statement(0).exit, (let saved: int32* = at(statement(0).entry, region->arena->occupied); saved[k])) == at(statement(0).entry, (let saved: int32* = at(statement(0).entry, region->arena->occupied); saved[k])) by {
                    preserve(memory(at(statement(0).entry, region->arena->occupied)[k]), statement(0));
                }
                have separate(statement(1).footprint, memory(at(statement(0).entry, region->arena->occupied)[k])) by {
                    deduce();
                }
                have at(statement(1).exit, (let saved: int32* = at(statement(0).entry, region->arena->occupied); saved[k])) == at(statement(1).entry, (let saved: int32* = at(statement(0).entry, region->arena->occupied); saved[k])) by {
                    preserve(memory(at(statement(0).entry, region->arena->occupied)[k]), statement(1));
                }
                have separate(statement(2).footprint, memory(at(statement(0).entry, region->arena->occupied)[k])) by {
                    deduce();
                }
                have at(statement(2).exit, (let saved: int32* = at(statement(0).entry, region->arena->occupied); saved[k])) == at(statement(2).entry, (let saved: int32* = at(statement(0).entry, region->arena->occupied); saved[k])) by {
                    preserve(memory(at(statement(0).entry, region->arena->occupied)[k]), statement(2));
                }
                have separate(statement(3).footprint, memory(at(statement(0).entry, region->arena->occupied)[k])) by {
                    deduce();
                }
                have at(statement(3).exit, (let saved: int32* = at(statement(0).entry, region->arena->occupied); saved[k])) == at(statement(3).entry, (let saved: int32* = at(statement(0).entry, region->arena->occupied); saved[k])) by {
                    preserve(memory(at(statement(0).entry, region->arena->occupied)[k]), statement(3));
                }
                close();
            }
        }
    }
    let w = fold(arena_clear_window(arena->data, arena->occupied, arena->capacity, region->start, region->end), { next: region->start });
    loop clear_occupied {
        decreases (to_integer(region->end) - to_integer(i));
        owns w: arena_clear_window(arena->data, arena->occupied, arena->capacity, region->start, region->end);
        invariant w.next == i;
        invariant forall (k: int32) { 0 <= k and k < region->start implies arena->occupied[k] == at(clear_occupied.entry, arena->occupied[k]) };
        invariant forall (k: int32) { region->end <= k and k < arena->capacity implies arena->occupied[k] == at(clear_occupied.entry, arena->occupied[k]) };
        invariant arena->data == at(clear_occupied.entry, arena->data);
        invariant arena->occupied == at(clear_occupied.entry, arena->occupied);
        invariant region->arena == old(region->arena);
        initialize by {
            have w.next == i by {
                close();
            }
            have forall (k: int32) { 0 <= k and k < region->start implies arena->occupied[k] == at(clear_occupied.entry, arena->occupied[k]) } by {
                intro() {
                    intro() {
                        close();
                    }
                }
            }
            have forall (k: int32) { region->end <= k and k < arena->capacity implies arena->occupied[k] == at(clear_occupied.entry, arena->occupied[k]) } by {
                intro() {
                    intro() {
                        close();
                    }
                }
            }
            have arena->data == at(clear_occupied.entry, arena->data) by {
                close();
            }
            have arena->occupied == at(clear_occupied.entry, arena->occupied) by {
                close();
            }
            have region->arena == old(region->arena) by {
                close();
            }
        }
        maintain by {
            let { next: m } = unfold(w);
            have m == i by {
                close();
            }
            have 0 <= region->start by {
                close();
            }
            have region->start <= m by {
                close();
            }
            have region->start <= i by {
                close();
            }
            have 0 <= i by {
                deduce(at(function.entry, 0) <= at(function.entry, region->start), at(function.entry, region->start) <= at(function.entry, i));
            }
            have region->end <= arena->capacity by {
                close();
            }
            have i < arena->capacity by {
                apply(integer::int32_lt_of_lt_of_le(i, region->end, arena->capacity));
            }
            have contains(memory(*arena), memory(arena->occupied)) by {
                close();
            }
            have separate(memory(arena->occupied), memory(arena->occupied[i])) by {
                apply(selected_array_cell(memory(*arena), memory(arena->occupied), arena->occupied, arena->capacity, i));
            }
            have separate(memory(arena->occupied), memory(at(clear_occupied.entry, arena->occupied)[i])) by {
                rewrite(at(clear_occupied.entry, arena->occupied), arena->occupied);
                close();
            }
            have contains(memory(*arena), memory(arena->data)) by {
                close();
            }
            have separate(memory(arena->data), memory(arena->occupied[i])) by {
                apply(selected_array_cell(memory(*arena), memory(arena->data), arena->occupied, arena->capacity, i));
            }
            have separate(memory(arena->data), memory(at(clear_occupied.entry, arena->occupied)[i])) by {
                rewrite(at(clear_occupied.entry, arena->occupied), arena->occupied);
                close();
            }
            have contains(memory(*region), memory(region->arena)) by {
                close();
            }
            have separate(memory(region->arena), memory(arena->occupied[i])) by {
                apply(selected_array_cell(memory(*region), memory(region->arena), arena->occupied, arena->capacity, i));
            }
            have separate(memory(region->arena), memory(at(clear_occupied.entry, arena->occupied)[i])) by {
                rewrite(at(clear_occupied.entry, arena->occupied), arena->occupied);
                close();
            }
            have contains(memory(*region), memory(region->start)) by { close(); }
            have separate(memory(region->start), memory(arena->occupied[i])) by {
                apply(selected_array_cell(memory(*region), memory(region->start), arena->occupied, arena->capacity, i));
            }
            have contains(memory(*region), memory(region->end)) by { close(); }
            have separate(memory(region->end), memory(arena->occupied[i])) by {
                apply(selected_array_cell(memory(*region), memory(region->end), arena->occupied, arena->capacity, i));
            }
            have contains(memory(*arena), memory(arena->capacity)) by { close(); }
            have separate(memory(arena->capacity), memory(arena->occupied[i])) by {
                apply(selected_array_cell(memory(*arena), memory(arena->capacity), arena->occupied, arena->capacity, i));
            }
            step();
            have at(clear_occupied.head, separate(loop(0).statement(0).footprint, memory(region->start))) by { close(); }
            have region->start == at(clear_occupied.head, region->start) by {
                preserve(at(clear_occupied.head, memory(region->start)), loop(0).statement(0));
            }
            have at(clear_occupied.head, separate(loop(0).statement(0).footprint, memory(region->end))) by { close(); }
            have region->end == at(clear_occupied.head, region->end) by {
                preserve(at(clear_occupied.head, memory(region->end)), loop(0).statement(0));
            }
            have separate(statement(4).statement(0).footprint, memory(arena->occupied)) by {
                deduce(at(clear_occupied.head, separate(memory(arena->occupied), memory(arena->occupied[i]))));
            }
            have arena->occupied == at(clear_occupied.head, arena->occupied) by {
                preserve(memory(arena->occupied), statement(4).statement(0));
            }
            have separate(statement(4).statement(0).footprint, memory(arena->data)) by {
                deduce(at(clear_occupied.head, separate(memory(arena->data), memory(arena->occupied[i]))));
            }
            have arena->data == at(clear_occupied.head, arena->data) by {
                preserve(memory(arena->data), statement(4).statement(0));
            }
            have at(clear_occupied.head, separate(loop(0).statement(0).footprint, memory(arena->capacity))) by { close(); }
            have arena->capacity == at(clear_occupied.head, arena->capacity) by {
                preserve(at(clear_occupied.head, memory(arena->capacity)), loop(0).statement(0));
            }
            have separate(statement(4).statement(0).footprint, memory(region->arena)) by {
                deduce(at(clear_occupied.head, separate(memory(region->arena), memory(arena->occupied[i]))));
            }
            have region->arena == at(clear_occupied.head, region->arena) by {
                preserve(memory(region->arena), statement(4).statement(0));
            }
            fold(at(clear_occupied.head, arena_clear_window(arena->data, arena->occupied, arena->capacity, region->start, region->end))[i]);
            step();
            have to_integer(region->start) <= (to_integer(at(clear_occupied.head, i)) + 1) by {
                deduce(to_integer(old(region->start)) <= to_integer(at(clear_occupied.head, i)), to_integer(region->start) == to_integer(old(region->start)));
            }
            have forall (k: int32) { region->start <= k and to_integer(k) < (to_integer(at(clear_occupied.head, i)) + 1) implies arena->occupied[k] == 0 } by {
                intro() {
                    intro() {
                        have region->start <= k;
                        have to_integer(k) < (to_integer(at(clear_occupied.head, i)) + 1);
                        if k < at(clear_occupied.head, i) {
                            have k < m by {
                                close();
                            }
                            have at(clear_occupied.head, arena->occupied[k]) == 0 by {
                                have at(clear_occupied.head, region->start) <= at(clear_occupied.head, k) and at(clear_occupied.head, k) < at(clear_occupied.head, m);
                                instantiate(forall (j: int32) { at(clear_occupied.head, region->start) <= at(clear_occupied.head, j) and at(clear_occupied.head, j) < at(clear_occupied.head, m) implies at(clear_occupied.head, arena->occupied[j]) == at(clear_occupied.head, 0) }, k);
                                close();
                            }
                            have 0 <= k by {
                                deduce( (at(function.entry, 0) as int32) <= (at(function.entry,
                                        region->start) as int32), (region->start as int32) <= (k as int32), (region->start as int32) == (at(clear_occupied.head, region->start) as
                                        int32) );
                            }
                            have k < at(clear_occupied.head, arena->capacity) by {
                                deduce( at(region(5).entry, i) < at(region(5).entry, region->end), at(function.entry, region->end) <= at(function.entry,
                                        arena->capacity), k < at(region(5).entry, i) );
                            }
                            have at(clear_occupied.head, i) != k by { deduce(k < at(clear_occupied.head, i)); }
                            have at(clear_occupied.head, separate(memory(arena->occupied[i]), memory(arena->occupied[k]))) by {
                                apply(separation::separate_elements(at(clear_occupied.head, arena->occupied), at(clear_occupied.head, i), k));
                            }
                            have separate(loop(0).statement(0).footprint, memory(at(clear_occupied.head, arena->occupied)[k])) by {
                                close();
                            }
                            have at(loop(0).statement(0).exit, (let saved: int32* = at(clear_occupied.head, arena->occupied); saved[k]))
                                == at(loop(0).statement(0).entry, (let saved: int32* = at(clear_occupied.head, arena->occupied); saved[k])) by {
                                preserve(memory(at(clear_occupied.head, arena->occupied)[k]), loop(0).statement(0));
                            }
                            rewrite(arena->occupied, at(clear_occupied.head, arena->occupied));
                            close();
                        } else {
                            have to_integer(k) == to_integer(at(clear_occupied.head, i)) by {
                                deduce(to_integer(k) < (to_integer(at(clear_occupied.head, i)) + 1), not k < at(clear_occupied.head, i));
                            }
                            rewrite(k, at(clear_occupied.head, i));
                            rewrite(arena->occupied, at(clear_occupied.head, arena->occupied));
                            close();
                        }
                    }
                }
            }
            have forall (k: int32) { 0 <= k and k < region->start implies arena->occupied[k] == at(clear_occupied.entry, arena->occupied[k]) } by {
                intro() {
                    intro() {
                        have 0 <= k;
                        have k < region->start;
                        have at(clear_occupied.head, arena->occupied[k]) == at(clear_occupied.entry, arena->occupied[k]) by {
                            have at(clear_occupied.head, 0) <= at(clear_occupied.head, k) and at(clear_occupied.head, k) < at(clear_occupied.head, region->start);
                            instantiate(forall (j: int32) { at(clear_occupied.head, 0) <= at(clear_occupied.head, j) and at(clear_occupied.head, j) < at(clear_occupied.head, region->start) implies at(clear_occupied.head, arena->occupied[j]) == at(clear_occupied.entry, arena->occupied[j]) }, k);
                            close();
                        }
                        have k < at(clear_occupied.head, i) by {
                            deduce(at(region(3).exit, i) <= at(region(5).entry, i), region->start == at(clear_occupied.head, region->start), k < region->start);
                        }
                        have at(clear_occupied.head, i) != k by { deduce(k < at(clear_occupied.head, i)); }
                        have at(clear_occupied.head, separate(memory(arena->occupied[i]), memory(arena->occupied[k]))) by {
                            apply(separation::separate_elements(at(clear_occupied.head, arena->occupied), at(clear_occupied.head, i), k));
                        }
                        have separate(loop(0).statement(0).footprint, memory(at(clear_occupied.head, arena->occupied)[k])) by {
                            close();
                        }
                        have at(loop(0).statement(0).exit, (let saved: int32* = at(clear_occupied.head, arena->occupied); saved[k]))
                            == at(loop(0).statement(0).entry, (let saved: int32* = at(clear_occupied.head, arena->occupied); saved[k])) by {
                            preserve(memory(at(clear_occupied.head, arena->occupied)[k]), loop(0).statement(0));
                        }
                        rewrite(arena->occupied, at(clear_occupied.head, arena->occupied));
                        close();
                    }
                }
            }
            have forall (k: int32) { region->end <= k and k < arena->capacity implies arena->occupied[k] == at(clear_occupied.entry, arena->occupied[k]) } by {
                intro() {
                    intro() {
                        have region->end <= k;
                        have k < arena->capacity;
                        have at(clear_occupied.head, arena->occupied[k]) == at(clear_occupied.entry, arena->occupied[k]) by {
                            have at(clear_occupied.head, region->end) <= at(clear_occupied.head, k) and at(clear_occupied.head, k) < at(clear_occupied.head, arena->capacity);
                            instantiate(forall (j: int32) { at(clear_occupied.head, region->end) <= at(clear_occupied.head, j) and at(clear_occupied.head, j) < at(clear_occupied.head, arena->capacity) implies at(clear_occupied.head, arena->occupied[j]) == at(clear_occupied.entry, arena->occupied[j]) }, k);
                            close();
                        }
                        have at(clear_occupied.head, i) < k by {
                            deduce(region->end <= k, region->end == at(clear_occupied.head, region->end), at(region(5).entry, i) < at(region(5).entry, region->end));
                        }
                        have at(clear_occupied.head, i) <= k by {
                            apply(integer::int32_le_of_lt(at(clear_occupied.head, i), k));
                        }
                        have 0 <= k by {
                            deduce((0 as int32) <= (at(region(5).entry, i) as int32), (at(clear_occupied.head, i) as int32) <= (k as int32));
                        }
                        have at(clear_occupied.head, i) != k by { deduce(at(clear_occupied.head, i) < k); }
                        have at(clear_occupied.head, separate(memory(arena->occupied[i]), memory(arena->occupied[k]))) by {
                            apply(separation::separate_elements(at(clear_occupied.head, arena->occupied), at(clear_occupied.head, i), k));
                        }
                        have separate(loop(0).statement(0).footprint, memory(at(clear_occupied.head, arena->occupied)[k])) by {
                            close();
                        }
                        have at(loop(0).statement(0).exit, (let saved: int32* = at(clear_occupied.head, arena->occupied); saved[k]))
                            == at(loop(0).statement(0).entry, (let saved: int32* = at(clear_occupied.head, arena->occupied); saved[k])) by {
                            preserve(memory(at(clear_occupied.head, arena->occupied)[k]), loop(0).statement(0));
                        }
                        rewrite(arena->occupied, at(clear_occupied.head, arena->occupied));
                        close();
                    }
                }
            }
            have forall (k: int32) { region->start <= k and k < i implies arena->occupied[k] == 0 } by {
                intro() {
                    intro() {
                        have region->start <= k;
                        have k < i;
                        have to_integer(k) < (to_integer(at(clear_occupied.head, i)) + 1) by {
                            have -2147483648 <= (to_integer(at(clear_occupied.head, i)) + 1) by {
                                deduce(0 <= to_integer(at(clear_occupied.head, i)));
                            }
                            have (to_integer(at(clear_occupied.head, i)) + 1) <= 2147483647 by {
                                deduce( to_integer(at(clear_occupied.head, i)) < to_integer(at(region(5).entry,
                                        arena->capacity)), to_integer(at(region(5).entry, arena->capacity)) <= 536870911 );
                            }
                            have to_integer((i as int32)) == (to_integer(at(clear_occupied.head, i)) + 1) by {
                                deduce(-2147483648 <= (to_integer(at(clear_occupied.head, i)) + 1), (to_integer(at(clear_occupied.head, i)) + 1) <= 2147483647);
                            }
                            deduce(to_integer((i as int32)) == (to_integer(at(clear_occupied.head, i)) + 1), to_integer(k) < to_integer((i as int32)));
                        }
                        instantiate(forall (j: int32) { region->start <= j and to_integer(j) < (to_integer(at(clear_occupied.head, i)) + 1) implies arena->occupied[j] == 0 }, k);
                        close();
                    }
                }
            }
            have arena->occupied == old(region->arena->occupied) by {
                close();
            }
            have arena->data == old(region->arena->data) by {
                close();
            }
            have arena->capacity == old(region->arena->capacity) by {
                close();
            }
            have region->start == old(region->start) by {
                close();
            }
            have forall (k: int32) { old(region->start) <= k and k < i implies (let saved: int32* = old(region->arena->occupied); saved[k]) == 0 } by {
                intro() {
                    intro() {
                        have old(region->start) <= k;
                        have k < i;
                        have region->start <= k and k < i;
                        instantiate(forall (j: int32) { region->start <= j and j < i implies arena->occupied[j] == 0 }, k);
                        rewrite(old(region->arena->occupied), arena->occupied);
                        close();
                    }
                }
            }
            let w = fold(arena_clear_window(old(region->arena->data), old(region->arena->occupied), old(region->arena->capacity), old(region->start), old(region->end)), { next: i });
            have region->start <= region->end by {
                close();
            }
            have region->arena == at(clear_occupied.head, region->arena) by {
                have separate(loop(0).statement(1).footprint, memory(region->arena)) by { close(); }
                have region->arena == at(statement(4).statement(1).entry, region->arena) by {
                    preserve(memory(region->arena), loop(0).statement(1));
                }
                close();
            }
            have region->arena == old(region->arena) by {
                close();
            }
            have to_integer(i) == (to_integer(at(clear_occupied.head, i)) + 1) by {
                have -2147483648 <= (to_integer(at(clear_occupied.head, i)) + 1) by {
                    deduce(0 <= to_integer(at(clear_occupied.head, i)));
                }
                have (to_integer(at(clear_occupied.head, i)) + 1) <= 2147483647 by {
                    deduce( to_integer(at(clear_occupied.head, i)) < to_integer(at(region(5).entry,
                            arena->capacity)), to_integer(at(region(5).entry, arena->capacity)) <= 536870911 );
                }
                have to_integer(i) == (to_integer(at(clear_occupied.head, i)) + 1) by {
                    deduce(-2147483648 <= (to_integer(at(clear_occupied.head, i)) + 1), (to_integer(at(clear_occupied.head, i)) + 1) <= 2147483647);
                }
                close();
            }
            have 0 <= (to_integer(region->end) - to_integer(i)) by {
                deduce(to_integer(i) <= to_integer(old(region->end)), to_integer(region->end) == to_integer(old(region->end)));
            }
            have (to_integer(region->end) - to_integer(i)) < (to_integer(region->end) - to_integer(at(clear_occupied.head, i))) by {
                rewrite(to_integer(i), (to_integer(at(clear_occupied.head, i)) + 1));
                close();
            }
            have w.next == i by {
                close();
            }
            have w.next == i implies forall (k: int32) { 0 <= k and k < region->start implies arena->occupied[k] == at(clear_occupied.entry, arena->occupied[k]) } by {
                intro() {
                    close();
                }
            }
            have w.next == i implies forall (k: int32) { 0 <= k and k < region->start implies arena->occupied[k] == at(clear_occupied.entry, arena->occupied[k]) } implies forall (k: int32) { region->end <= k and k < arena->capacity implies arena->occupied[k] == at(clear_occupied.entry, arena->occupied[k]) } by {
                intro() {
                    intro() {
                        close();
                    }
                }
            }
            have w.next == i implies forall (k: int32) { 0 <= k and k < region->start implies arena->occupied[k] == at(clear_occupied.entry, arena->occupied[k]) } implies forall (k: int32) { region->end <= k and k < arena->capacity implies arena->occupied[k] == at(clear_occupied.entry, arena->occupied[k]) } implies arena->data == at(clear_occupied.entry, arena->data) by {
                intro() {
                    intro() {
                        intro() {
                            close();
                        }
                    }
                }
            }
            have w.next == i implies forall (k: int32) { 0 <= k and k < region->start implies arena->occupied[k] == at(clear_occupied.entry, arena->occupied[k]) } implies forall (k: int32) { region->end <= k and k < arena->capacity implies arena->occupied[k] == at(clear_occupied.entry, arena->occupied[k]) } implies arena->data == at(clear_occupied.entry, arena->data) implies arena->occupied == at(clear_occupied.entry, arena->occupied) by {
                intro() {
                    intro() {
                        intro() {
                            intro() {
                                close();
                            }
                        }
                    }
                }
            }
            have w.next == i implies forall (k: int32) { 0 <= k and k < region->start implies arena->occupied[k] == at(clear_occupied.entry, arena->occupied[k]) } implies forall (k: int32) { region->end <= k and k < arena->capacity implies arena->occupied[k] == at(clear_occupied.entry, arena->occupied[k]) } implies arena->data == at(clear_occupied.entry, arena->data) implies arena->occupied == at(clear_occupied.entry, arena->occupied) implies region->arena == old(region->arena) by {
                intro() {
                    intro() {
                        intro() {
                            intro() {
                                intro() {
                                    close();
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    let { next: m } = unfold(w);
    have m <= region->end by {
        close();
    }
    have not i < region->end by {
        close();
    }
    have not m < region->end by {
        close();
    }
    have m == region->end by {
        deduce(at(function.entry, m) <= at(function.entry, region->end), not at(function.entry, m) < at(function.entry, region->end));
    }
    have region->start <= region->end by {
        close();
    }
    have 0 <= region->end by {
        deduce(at(region(3).exit, i) <= m, at(function.entry, m) <= at(function.entry, region->end), at(function.entry, 0) <= at(function.entry, region->start));
    }
    have region->end <= arena->capacity by {
        close();
    }
    have forall (k: int32) { region->start <= k and k < region->end implies arena->occupied[k] == 0 } by {
        intro() {
            intro() {
                have region->start <= k;
                have k < region->end;
                have k < m by {
                    close();
                }
                instantiate(forall (j: int32) { region->start <= j and j < m implies arena->occupied[j] == 0 }, k);
                close();
            }
        }
    }
    have forall (k: int32) { 0 <= k and k < region->start implies arena->occupied[k] == old(region->arena->occupied[k]) } by {
        intro() {
            intro() {
                have 0 <= k;
                have k < region->start;
                have arena->occupied[k] == old(region->arena->occupied[k]) by {
                    instantiate(forall (j: int32) { 0 <= j and j < region->start implies arena->occupied[j] == at(clear_occupied.entry, arena->occupied[j]) }, k);
                    close();
                }
                have k < region->end by {
                    deduce(at(region(3).exit, i) <= m, at(function.entry, m) <= at(function.entry, region->end), k < at(region(3).exit, i));
                }
                have k < arena->capacity by {
                    apply(integer::int32_lt_of_lt_of_le(k, region->end, arena->capacity));
                }
                have at(clear_occupied.entry, 0) <= at(clear_occupied.entry, k) and at(clear_occupied.entry, k) < at(clear_occupied.entry, arena->capacity);
                instantiate(forall (j: int32) { at(clear_occupied.entry, 0) <= at(clear_occupied.entry, j) and at(clear_occupied.entry, j) < at(clear_occupied.entry, arena->capacity) implies at(clear_occupied.entry, arena->occupied[j]) == old(region->arena->occupied[j]) }, k);
                deduce(
                    arena->occupied[k] == at(clear_occupied.entry, arena->occupied[k]),
                    at(clear_occupied.entry, arena->occupied[k]) == old(region->arena->occupied[k])
                );
            }
        }
    }
    have forall (k: int32) { region->end <= k and k < arena->capacity implies arena->occupied[k] == old(region->arena->occupied[k]) } by {
        intro() {
            intro() {
                have region->end <= k;
                have k < arena->capacity;
                have arena->occupied[k] == old(region->arena->occupied[k]) by {
                    instantiate(forall (j: int32) { region->end <= j and j < arena->capacity implies arena->occupied[j] == at(clear_occupied.entry, arena->occupied[j]) }, k);
                    close();
                }
                have 0 <= k by {
                    deduce(at(function.entry, 0) <= at(function.entry, region->end), at(region(0).entry, region->end) <= k);
                }
                have at(clear_occupied.entry, 0) <= at(clear_occupied.entry, k) and at(clear_occupied.entry, k) < at(clear_occupied.entry, arena->capacity);
                instantiate(forall (j: int32) { at(clear_occupied.entry, 0) <= at(clear_occupied.entry, j) and at(clear_occupied.entry, j) < at(clear_occupied.entry, arena->capacity) implies at(clear_occupied.entry, arena->occupied[j]) == old(region->arena->occupied[j]) }, k);
                deduce(
                    arena->occupied[k] == at(clear_occupied.entry, arena->occupied[k]),
                    at(clear_occupied.entry, arena->occupied[k]) == old(region->arena->occupied[k])
                );
            }
        }
    }
    have at(clear_occupied.exit, separate(memory(arena->live_regions), memory(region->arena))) by {
        close();
    }
    have at(clear_occupied.exit, separate(memory(arena->live_regions), memory(arena->data))) by {
        close();
    }
    have at(clear_occupied.exit, separate(memory(arena->live_regions), memory(arena->occupied))) by {
        close();
    }
    have 1 <= n by {
        close();
    }
    step();
    have separate(statement(5).footprint, memory(region->arena)) by {
        deduce(
            at(clear_occupied.exit, separate(memory(arena->live_regions), memory(region->arena)))
        );
    }
    have region->arena == at(clear_occupied.exit, region->arena) by {
        preserve(memory(region->arena), statement(5));
    }
    have separate(statement(5).footprint, memory(arena->data)) by {
        deduce(
            at(clear_occupied.exit, separate(memory(arena->live_regions), memory(arena->data)))
        );
    }
    have arena->data == at(clear_occupied.exit, arena->data) by {
        preserve(memory(arena->data), statement(5));
    }
    have separate(statement(5).footprint, memory(arena->occupied)) by {
        deduce(
            at(clear_occupied.exit, separate(memory(arena->live_regions), memory(arena->occupied)))
        );
    }
    have arena->occupied == at(clear_occupied.exit, arena->occupied) by {
        preserve(memory(arena->occupied), statement(5));
    }
    have forall (k: int32) { region->start <= k and k < region->end implies region->arena->occupied[k] == 0 } by {
        intro() {
            intro() {
                have region->start <= k;
                have k < region->end;
                have 0 <= k by {
                    deduce(at(function.entry, 0) <= at(function.entry, region->start), at(region(3).exit, i) <= k);
                }
                have k < arena->capacity by {
                    apply(integer::int32_lt_of_lt_of_le(k, region->end, arena->capacity));
                }
                have at(clear_occupied.exit, region->start) <= at(clear_occupied.exit, k) and at(clear_occupied.exit, k) < at(clear_occupied.exit, region->end);
                instantiate(forall (j: int32) { at(clear_occupied.exit, region->start) <= at(clear_occupied.exit, j) and at(clear_occupied.exit, j) < at(clear_occupied.exit, region->end) implies at(clear_occupied.exit, arena->occupied[j]) == at(clear_occupied.exit, 0) }, k);
                have contains(memory(*arena), memory(arena->live_regions)) by { close(); }
                have separate(memory(arena->live_regions), memory(arena->occupied[k])) by {
                    apply(selected_array_cell(memory(*arena), memory(arena->live_regions), arena->occupied, arena->capacity, k));
                }
                have separate(statement(5).footprint, memory(at(clear_occupied.exit, arena->occupied)[k])) by {
                    deduce(separate(memory(arena->live_regions), memory(arena->occupied[k])), arena->occupied == at(clear_occupied.exit, arena->occupied));
                }
                have at(statement(5).exit, (let saved: int32* = at(clear_occupied.exit, arena->occupied); saved[k]))
                    == at(statement(5).entry, (let saved: int32* = at(clear_occupied.exit, arena->occupied); saved[k])) by {
                    preserve(memory(at(clear_occupied.exit, arena->occupied)[k]), statement(5));
                }
                rewrite(region->arena, arena);
                rewrite(arena->occupied, at(clear_occupied.exit, arena->occupied));
                close();
            }
        }
    }
    have forall (k: int32) { 0 <= k and k < region->start implies region->arena->occupied[k] == old(region->arena->occupied[k]) } by {
        intro() {
            intro() {
                have 0 <= k;
                have k < region->start;
                have k < region->end by {
                    deduce(at(region(3).exit, i) <= m, at(function.entry, m) <= at(function.entry, region->end), k < at(region(3).exit, i));
                }
                have k < arena->capacity by {
                    apply(integer::int32_lt_of_lt_of_le(k, region->end, arena->capacity));
                }
                have at(clear_occupied.exit, 0) <= at(clear_occupied.exit, k) and at(clear_occupied.exit, k) < at(clear_occupied.exit, region->start);
                instantiate(forall (j: int32) { at(clear_occupied.exit, 0) <= at(clear_occupied.exit, j) and at(clear_occupied.exit, j) < at(clear_occupied.exit, region->start) implies at(clear_occupied.exit, arena->occupied[j]) == old(region->arena->occupied[j]) }, k);
                have contains(memory(*arena), memory(arena->live_regions)) by { close(); }
                have separate(memory(arena->live_regions), memory(arena->occupied[k])) by {
                    apply(selected_array_cell(memory(*arena), memory(arena->live_regions), arena->occupied, arena->capacity, k));
                }
                have separate(statement(5).footprint, memory(at(clear_occupied.exit, arena->occupied)[k])) by {
                    deduce(separate(memory(arena->live_regions), memory(arena->occupied[k])), arena->occupied == at(clear_occupied.exit, arena->occupied));
                }
                have at(statement(5).exit, (let saved: int32* = at(clear_occupied.exit, arena->occupied); saved[k]))
                    == at(statement(5).entry, (let saved: int32* = at(clear_occupied.exit, arena->occupied); saved[k])) by {
                    preserve(memory(at(clear_occupied.exit, arena->occupied)[k]), statement(5));
                }
                rewrite(region->arena, arena);
                rewrite(arena->occupied, at(clear_occupied.exit, arena->occupied));
                close();
            }
        }
    }
    have forall (k: int32) { region->end <= k and k < arena->capacity implies region->arena->occupied[k] == old(region->arena->occupied[k]) } by {
        intro() {
            intro() {
                have region->end <= k;
                have k < arena->capacity;
                have 0 <= k by {
                    deduce(at(function.entry, 0) <= at(function.entry, region->end), at(region(0).entry, region->end) <= k);
                }
                have at(clear_occupied.exit, region->end) <= at(clear_occupied.exit, k) and at(clear_occupied.exit, k) < at(clear_occupied.exit, arena->capacity);
                instantiate(forall (j: int32) { at(clear_occupied.exit, region->end) <= at(clear_occupied.exit, j) and at(clear_occupied.exit, j) < at(clear_occupied.exit, arena->capacity) implies at(clear_occupied.exit, arena->occupied[j]) == old(region->arena->occupied[j]) }, k);
                have contains(memory(*arena), memory(arena->live_regions)) by { close(); }
                have separate(memory(arena->live_regions), memory(arena->occupied[k])) by {
                    apply(selected_array_cell(memory(*arena), memory(arena->live_regions), arena->occupied, arena->capacity, k));
                }
                have separate(statement(5).footprint, memory(at(clear_occupied.exit, arena->occupied)[k])) by {
                    deduce(separate(memory(arena->live_regions), memory(arena->occupied[k])), arena->occupied == at(clear_occupied.exit, arena->occupied));
                }
                have at(statement(5).exit, (let saved: int32* = at(clear_occupied.exit, arena->occupied); saved[k]))
                    == at(statement(5).entry, (let saved: int32* = at(clear_occupied.exit, arena->occupied); saved[k])) by {
                    preserve(memory(at(clear_occupied.exit, arena->occupied)[k]), statement(5));
                }
                rewrite(region->arena, arena);
                rewrite(arena->occupied, at(clear_occupied.exit, arena->occupied));
                close();
            }
        }
    }
    // The window's separation was stated at the loop's head; the loop
    // wrote neither array's pointer nor the capacity.
    have separate(memory(at(clear_occupied.head, arena->occupied)[0..at(clear_occupied.head, arena->capacity)]), memory(at(clear_occupied.head, arena->data)[0..at(clear_occupied.head, arena->capacity)])) by {
        close();
    }
    have arena->occupied == at(clear_occupied.head, arena->occupied) by { close(); }
    have arena->data == at(clear_occupied.head, arena->data) by { close(); }
    have arena->capacity == at(clear_occupied.head, arena->capacity) by { close(); }
    have separate(memory(arena->occupied[0..arena->capacity]), memory(arena->data[0..arena->capacity])) by {
        rewrite(arena->occupied, at(clear_occupied.head, arena->occupied));
        rewrite(arena->data, at(clear_occupied.head, arena->data));
        rewrite(arena->capacity, at(clear_occupied.head, arena->capacity));
        close();
    }
    fold(arena_cells(arena->data, arena->occupied, arena->capacity));
    have defined(n - 1) by { close(); }
    let after = fold(arena_state(arena), { live: (n - 1), capacity: c });
    step();
    close();
    have region->start == old(r.start) by {
        close();
    }
    have region->end == old(r.end) by {
        close();
    }
    have to_integer(after.live) == (to_integer(old(st.live)) - 1) by {
        have -2147483648 <= (to_integer(old(st.live)) - 1) by {
            deduce(0 <= to_integer(old(st.live)));
        }
        have (to_integer(old(st.live)) - 1) <= 2147483647 by {
            deduce();
        }
        have to_integer(after.live) == (to_integer(old(st.live)) - 1) by {
            deduce(-2147483648 <= (to_integer(old(st.live)) - 1), (to_integer(old(st.live)) - 1) <= 2147483647);
        }
        close();
    }
    have forall (k: int32) { region->start <= k and k < region->end implies region->arena->occupied[k] == 0 } by {
        close();
    }
    have forall (k: int32) { 0 <= k and k < region->start implies region->arena->occupied[k] == old(region->arena->occupied[k]) } by {
        close();
    }
    have forall (k: int32) { region->end <= k and k < region->arena->capacity implies region->arena->occupied[k] == old(region->arena->occupied[k]) } by {
        close();
    }
    close();
    close();
    close();
    close();
    close();
    close();
    close();
    close();
    close();
    close();
}

verifying "arena_write.c";

void arena_write(struct region* region, int32 index, int32 value) {
    owns r: arena_region(region);
    owns st: arena_state(old(region->arena));
    requires 0 <= index;
    requires defined(r.start + index) and r.start + index < r.end;
    requires r.end <= st.capacity;

    ensures r.start == old(r.start);
    ensures r.end == old(r.end);
    ensures st.capacity == old(st.capacity);
    ensures r.end <= st.capacity;
    ensures st.live == old(st.live);
    ensures region->arena == old(region->arena);
    ensures region->arena->capacity == old(region->arena->capacity);
    ensures region->arena->data == old(region->arena->data);
    ensures region->arena->data[region->start + index] == value;
    ensures region->arena->data[r.start + index] == value;
    ensures forall (k: int32) {
        0 <= k and k < region->arena->capacity implies
            region->arena->occupied[k] == old(region->arena->occupied[k])
    };
} by {
    let { live: n, capacity: c } = unfold(st);
    let { start: s, end: e } = unfold(r);
    have defined(s + index);
    have s + index < e;
    have s <= s + index;
    have s + index + 1 <= e;
    have region->start == s;
    have region->start + index + 1 <= e;
    have 0 <= region->start + index;
    have region->arena->capacity == c;
    have region->start + index < region->arena->capacity;
    have 0 <= to_integer(region->start + index);
    have to_integer(region->start + index) < to_integer(region->arena->capacity);
    have to_integer(s) <= to_integer(s + index);
    have to_integer(s + index) < to_integer(e);
    have separate(
        memory(*region),
        memory(*(region->arena->data + (region->start + index)))
    );
    have separate(memory(*region->arena), memory(region->arena->data[0..region->arena->capacity])) by close();
    have separate(memory(*region->arena), memory(region->arena->occupied[0..region->arena->capacity])) by close();
    step();
    have separate(statement(0).footprint, memory(region->arena)) by { close(); }
    have region->arena == at(statement(0).entry, region->arena) by {
        preserve(memory(region->arena), statement(0));
    }
    have separate(statement(0).footprint, memory(region->arena->data)) by { close(); }
    have region->arena->data == at(statement(0).entry, region->arena->data) by {
        preserve(memory(region->arena->data), statement(0));
    }
    have separate(statement(0).footprint, memory(region->arena->occupied)) by { close(); }
    have region->arena->occupied == at(statement(0).entry, region->arena->occupied) by {
        preserve(memory(region->arena->occupied), statement(0));
    }
    step();
    have separate(statement(1).footprint, memory(region->arena)) by { close(); }
    have region->arena == at(statement(1).entry, region->arena) by {
        preserve(memory(region->arena), statement(1));
    }
    have separate(statement(1).footprint, memory(region->arena->data)) by { close(); }
    have region->arena->data == at(statement(1).entry, region->arena->data) by {
        preserve(memory(region->arena->data), statement(1));
    }
    have separate(statement(1).footprint, memory(region->arena->occupied)) by { close(); }
    have region->arena->occupied == at(statement(1).entry, region->arena->occupied) by {
        preserve(memory(region->arena->occupied), statement(1));
    }
    have at(statement(2).entry, separate(memory(region->arena->data[region->start + index]), memory(region->arena)));
    have at(statement(2).entry, separate(memory(region->arena->data[region->start + index]), memory(region->arena->data)));
    have at(statement(2).entry, separate(memory(region->arena->data[region->start + index]), memory(region->arena->occupied)));
    have at(statement(2).entry, separate(memory(region->arena->data[region->start + index]), memory(region->arena->capacity)));
    step();
    have separate(statement(2).footprint, memory(region->arena->capacity)) by {
        close();
    }
    have region->arena->capacity == at(statement(2).entry, region->arena->capacity) by {
        preserve(memory(region->arena->capacity), statement(2));
    }
    have separate(statement(2).footprint, memory(region->arena)) by { close(); }
    have region->arena == at(statement(2).entry, region->arena) by {
        preserve(memory(region->arena), statement(2));
    }
    have separate(statement(2).footprint, memory(region->arena->data)) by { close(); }
    have region->arena->data == at(statement(2).entry, region->arena->data) by {
        preserve(memory(region->arena->data), statement(2));
    }
    have separate(statement(2).footprint, memory(region->arena->occupied)) by { close(); }
    have region->arena->occupied == at(statement(2).entry, region->arena->occupied) by {
        preserve(memory(region->arena->occupied), statement(2));
    }

    have region->arena == old(region->arena);
    have region->arena->data == old(region->arena->data);
    have region->arena->occupied == old(region->arena->occupied);
    have region->arena->capacity == old(region->arena->capacity);
    have separate(memory(region->arena->occupied[0..region->arena->capacity]), memory(region->arena->data[0..region->arena->capacity])) by {
        rewrite(region->arena->occupied, old(region->arena->occupied));
        rewrite(region->arena->data, old(region->arena->data));
        rewrite(region->arena->capacity, old(region->arena->capacity));
        close();
    }

    have forall (k: int32) {
        0 <= k and k < at(statement(0).entry, region->arena->capacity) implies
            at(statement(0).entry, region->arena->occupied[k]) == region->arena->occupied[k]
    } by {
        intro() {
            intro() {
                have 0 <= k;
                have k < at(statement(0).entry, region->arena->capacity);
                have k < region->arena->capacity by { close(); }
                have contains(memory(region->arena->occupied[0..region->arena->capacity]), memory(region->arena->occupied[k])) by {
                    apply(separation::contains_element(region->arena->occupied, 0, region->arena->capacity, k));
                }
                have 0 <= at(statement(2).entry, region->start + index) by { close(); }
                have at(statement(2).entry, region->start + index) < region->arena->capacity by { close(); }
                have 0 <= to_integer(at(statement(2).entry, region->start + index)) by { close(); }
                have to_integer(at(statement(2).entry, region->start + index)) < to_integer(region->arena->capacity) by { close(); }
                have at(statement(2).entry, region->arena->data) == region->arena->data by { close(); }
                have contains(memory(at(statement(2).entry, region->arena->data)[0..region->arena->capacity]), memory(at(statement(2).entry, region->arena->data)[at(statement(2).entry, region->start + index)])) by {
                    apply(separation::contains_element(at(statement(2).entry, region->arena->data), 0, region->arena->capacity, at(statement(2).entry, region->start + index)));
                }
                have contains(memory(region->arena->data[0..region->arena->capacity]), memory(at(statement(2).entry, region->arena->data)[at(statement(2).entry, region->start + index)])) by { rewrite(region->arena->data, at(statement(2).entry, region->arena->data)); close(); }
                have separate(memory(at(statement(2).entry, region->arena->data)[at(statement(2).entry, region->start + index)]), memory(region->arena->occupied[k])) by {
                    apply(separation::separate_symm(memory(region->arena->occupied[0..region->arena->capacity]), memory(region->arena->data[0..region->arena->capacity])));
                    apply(separation::separate_restrict(memory(region->arena->data[0..region->arena->capacity]), memory(region->arena->occupied[0..region->arena->capacity]), memory(at(statement(2).entry, region->arena->data)[at(statement(2).entry, region->start + index)]), memory(region->arena->occupied[k])));
                }
                have separate(statement(0).footprint, memory(old(region->arena->occupied)[k])) by { close(); }
                have at(statement(0).exit, (let saved: int32* = old(region->arena->occupied); saved[k]))
                    == at(statement(0).entry, (let saved: int32* = old(region->arena->occupied); saved[k])) by {
                    preserve(memory(old(region->arena->occupied)[k]), statement(0));
                }
                have separate(statement(1).footprint, memory(old(region->arena->occupied)[k])) by { close(); }
                have at(statement(1).exit, (let saved: int32* = old(region->arena->occupied); saved[k]))
                    == at(statement(1).entry, (let saved: int32* = old(region->arena->occupied); saved[k])) by {
                    preserve(memory(old(region->arena->occupied)[k]), statement(1));
                }
                have separate(statement(2).footprint, memory(old(region->arena->occupied)[k])) by { close(); }
                have at(statement(2).exit, (let saved: int32* = old(region->arena->occupied); saved[k]))
                    == at(statement(2).entry, (let saved: int32* = old(region->arena->occupied); saved[k])) by {
                    preserve(memory(old(region->arena->occupied)[k]), statement(2));
                }
                close();
            }
        }
    }
    have region->arena->capacity == old(region->arena->capacity) by close();
    have separate(memory(*region->arena), memory(region->arena->data[0..region->arena->capacity])) by {
        rewrite(region->arena->capacity, old(region->arena->capacity));
        rewrite(region->arena->data, old(region->arena->data));
        rewrite(region->arena, old(region->arena));
        close();
    }
    have region->arena->occupied == old(region->arena->occupied) by close();
    have separate(memory(*region->arena), memory(region->arena->occupied[0..region->arena->capacity])) by {
        rewrite(region->arena->capacity, old(region->arena->capacity));
        rewrite(region->arena->occupied, old(region->arena->occupied));
        rewrite(region->arena, old(region->arena));
        close();
    }
    have separate(memory(region->arena->occupied[0..region->arena->capacity]), memory(region->arena->data[0..region->arena->capacity])) by {
        rewrite(region->arena->capacity, old(region->arena->capacity));
        rewrite(region->arena->occupied, old(region->arena->occupied));
        rewrite(region->arena->data, old(region->arena->data));
        close();
    }
    let r = fold(arena_region(region), { start: s, end: e });
    let st = fold(arena_state(region->arena), { live: n, capacity: c });
    step_until(function.exit);
    close();
}

verifying "arena_read.c";

int32 arena_read(struct region* region, int32 index) {
    owns r: arena_region(region);
    owns st: arena_state(old(region->arena));
    requires 0 <= index;
    requires defined(r.start + index) and r.start + index < r.end;
    requires r.end <= st.capacity;

    ensures r.start == old(r.start);
    ensures r.end == old(r.end);
    ensures st.capacity == old(st.capacity);
    ensures r.end <= st.capacity;
    ensures st.live == old(st.live);
    ensures region->arena == old(region->arena);
    ensures region->arena->capacity == old(region->arena->capacity);
    ensures region->arena->data == old(region->arena->data);
    ensures result == region->arena->data[region->start + index];
    ensures result == old(region->arena->data[region->start + index]);
    ensures result == old(region->arena->data[r.start + index]);
    ensures forall (k: int32) {
        0 <= k and k < region->arena->capacity implies
            region->arena->occupied[k] == old(region->arena->occupied[k])
    };
} by {
    let { live: n, capacity: c } = unfold(st);
    let { start: s, end: e } = unfold(r);
    have defined(s + index);
    have s + index < e;
    have s <= s + index;
    have s + index + 1 <= e;
    have region->start + index + 1 <= e;
    have s + index < c;
    have region->start + index < region->arena->capacity;
    have 0 <= to_integer(s) + to_integer(index) by {
        deduce(0 <= s, 0 <= index);
    }
    have to_integer(region->start + index) == to_integer(s) + to_integer(index) by {
        rewrite(region->start, s);
        apply(click::integer::int32_add_to_integer(s, index));
    }
    have 0 <= to_integer(region->start + index) by {
        rewrite(to_integer(region->start + index), to_integer(s) + to_integer(index));
        close();
    }
    have to_integer(region->start + index) < to_integer(region->arena->capacity);
    have to_integer(s) <= to_integer(s + index);
    have to_integer(s + index) < to_integer(e);
    step();
    have separate(statement(0).footprint, memory(region->arena)) by { close(); }
    have region->arena == at(statement(0).entry, region->arena) by {
        preserve(memory(region->arena), statement(0));
    }
    have separate(statement(0).footprint, memory(region->arena->data)) by { close(); }
    have region->arena->data == at(statement(0).entry, region->arena->data) by {
        preserve(memory(region->arena->data), statement(0));
    }
    have separate(statement(0).footprint, memory(region->arena->occupied)) by { close(); }
    have region->arena->occupied == at(statement(0).entry, region->arena->occupied) by {
        preserve(memory(region->arena->occupied), statement(0));
    }
    step();
    have separate(statement(1).footprint, memory(region->arena)) by { close(); }
    have region->arena == at(statement(1).entry, region->arena) by {
        preserve(memory(region->arena), statement(1));
    }
    have separate(statement(1).footprint, memory(region->arena->data)) by { close(); }
    have region->arena->data == at(statement(1).entry, region->arena->data) by {
        preserve(memory(region->arena->data), statement(1));
    }
    have separate(statement(1).footprint, memory(region->arena->occupied)) by { close(); }
    have region->arena->occupied == at(statement(1).entry, region->arena->occupied) by {
        preserve(memory(region->arena->occupied), statement(1));
    }
    step();
    have region->arena == at(statement(2).entry, region->arena) by { close(); }
    have region->arena->data == at(statement(2).entry, region->arena->data) by { close(); }
    have region->arena->occupied == at(statement(2).entry, region->arena->occupied) by { close(); }
    have forall (k: int32) {
        0 <= k and k < at(statement(0).entry, region->arena->capacity) implies
            at(statement(0).entry, region->arena->occupied[k]) == region->arena->occupied[k]
    } by {
        intro() {
            intro() {
                have 0 <= k;
                have k < at(statement(0).entry, region->arena->capacity);
                close();
            }
        }
    }
    let r = fold(arena_region(region), { start: s, end: e });
    let st = fold(arena_state(region->arena), { live: n, capacity: c });
    close();
}

verifying "arena_destroy.c";

void arena_destroy(struct arena* arena) {
    consumes st: arena_state(arena);
    requires forall (k: int32) {
        0 <= k and k < arena->capacity implies arena->occupied[k] == 0
    };
    produces *arena;

    ensures arena->data == 0;
    ensures arena->occupied == 0;
    ensures arena->capacity == 0;
    ensures arena->live_regions == 0;
} by {
    let { live: n } = unfold(st);
    unfold(arena_initialized_storage(
        arena->data,
        arena->occupied,
        arena->capacity,
        1
    ));
    unfold(arena_cells(arena->data, arena->occupied, arena->capacity));
    unfold(arena_cells(arena->data, arena->occupied, arena->capacity)[..]);
    step_until(function.exit);
    close();
}

verifying "arena_region_length.c";

int32 arena_region_length(struct region* region) {
    owns r: arena_region(region);
    owns st: arena_state(old(region->arena));
    ensures result == r.end - r.start;
    ensures st.live == old(st.live);
    ensures r.start == old(r.start);
    ensures r.end == old(r.end);
} by {
    let { live: n } = unfold(st);
    let { start: s, end: e } = unfold(r);
    have region->start == s by close();
    step_until(function.exit);
    have result == e - s;
    let r = fold(arena_region(region), { start: s, end: e });
    let st = fold(arena_state(region->arena), { live: n, capacity: region->arena->capacity });
    close();
}

verifying "arena_pipeline.c";

theorem arena_read_from_equal_array_addresses(p: int32*, q: int32*, capacity: int32, k: int32) {
    requires p == q;
    requires 0 <= k;
    requires k < capacity;
    requires viewable(p[0..capacity]);
    ensures q[k] == p[k] by {
        rewrite(q, p);
        close();
    }
}


int32 arena_pipeline(
    struct arena* arena,
    struct region* first,
    struct region* second,
    struct region* combined
) {
    owns *arena;
    owns *first;
    owns *second;
    owns *combined;

    ensures result == 0 or result == 33;
} by {
    step();
    step();
    step();
    step();
    step();
    let { outcome: o0 } = step(arena_init);
    step();
    if at(region(7).entry, initialized) == at(region(7).entry, 0) {
        step();
        have o0.model == ArenaInitOutcome::Failure() by close();
        unfold(o0);
        step();
        close();
        have result == 0 or result == 33 by {
            close();
        }
        close();
        close();
        close();
        close();
    } else {
        step();
        step();
    }
    have initialized == 1 by {
        cases {
            initialized == 0 => {
                close();
            }
            initialized == 1 => {
                close();
            }
        }
    }
    have o0.model == ArenaInitOutcome::Success(0, 8) by close();
    let { state: s0 } = unfold(o0);
    have forall (k: int32) { 0 <= k and k < arena->capacity implies arena->occupied[k] == 0 } by {
        intro() {
            intro() {
                have 0 <= k;
                have k < arena->capacity;
                instantiate(forall (j: int32) { initialized == 1 and 0 <= j and j < arena->capacity implies arena->occupied[j] == 0 }, k);
                close();
            }
        }
    }
    let { outcome: o1 } = step(arena_alloc, { st: s0 });
    step();
    have separate(memory(allocated), memory(first->arena)) by { close(); }
    have separate(statement(7).assignment(allocated, 0).footprint, memory(first->arena)) by {
        deduce(separate(memory(allocated), memory(first->arena)));
    }
    have first->arena == at(statement(7).region(1).entry, first->arena) by {
        preserve(memory(first->arena), statement(7).assignment(allocated, 0));
    }
    have allocated == 1 implies first->arena == arena by {
        intro() {
            have at(statement(7).region(1).entry, first->arena) == arena;
            close();
        }
    }
    have arena->capacity == at(statement(7).entry, arena->capacity) by {
        close();
    }
    if at(region(12).entry, allocated) == at(region(12).entry, 0) {
        step();
        have o1.model == ArenaAllocOutcome::Failure() by close();
        have forall (k: int32) { 0 <= k and k < arena->capacity implies arena->occupied[k] == 0 } by {
            intro() {
                intro() {
                    have 0 <= k;
                    have k < arena->capacity;
                    have arena->occupied[k] == at(statement(7).entry, arena->occupied[k]) by {
                        instantiate(forall (j: int32) { allocated == 0 and 0 <= j and j < arena->capacity implies arena->occupied[j] == at(statement(7).entry, arena->occupied[j]) }, k);
                        close();
                    }
                    have k < at(statement(7).entry, arena->capacity) by {
                        close();
                    }
                    have at(statement(7).entry, arena->occupied[k]) == 0 by {
                        instantiate(forall (j: int32) { 0 <= j and j < at(statement(7).entry, arena->capacity) implies at(statement(7).entry, arena->occupied[j]) == 0 }, k);
                        close();
                    }
                    close();
                }
            }
        }
        step(arena_destroy, { st: s0 });
        unfold(o1);
        step();
        close();
        have result == 0 or result == 33 by {
            close();
        }
        close();
        close();
        close();
        close();
    } else {
        step();
        step();
    }
    have allocated == 1 by {
        cases {
            allocated == 0 => {
                close();
            }
            allocated == 1 => {
                close();
            }
        }
    }
    have o1.model == ArenaAllocOutcome::Success(first->start, first->end) by close();
    have first->end <= arena->capacity by close();
    let { allocated: r1 } = unfold(o1);
    have first->arena == arena by close();
    have r1.start == at(statement(9).entry, first->start) by {
        close();
    }
    have r1.end == at(statement(9).entry, first->end) by {
        close();
    }
    have forall (k: int32) { 0 <= k and k < arena->capacity and (k < at(statement(9).entry, first->start) or at(statement(9).entry, first->end) <= k) implies arena->occupied[k] == 0 } by {
        intro() {
            intro() {
                have 0 <= k;
                have k < arena->capacity;
                have k < at(statement(9).entry, first->start) or at(statement(9).entry, first->end) <= k;
                have k < at(statement(7).entry, arena->capacity) by {
                    close();
                }
                have at(statement(7).entry, arena->occupied[k]) == 0 by {
                    instantiate(forall (j: int32) { 0 <= j and j < at(statement(7).entry, arena->capacity) implies at(statement(7).entry, arena->occupied[j]) == 0 }, k);
                    close();
                }
                cases {
                    k < at(statement(9).entry, first->start) => {
                        have k < first->start by {
                            close();
                        }
                        have arena->occupied[k] == at(statement(7).entry, arena->occupied[k]) by {
                            instantiate(forall (j: int32) { allocated == 1 and 0 <= j and j < first->start implies arena->occupied[j] == at(statement(7).entry, arena->occupied[j]) }, k);
                            close();
                        }
                        close();
                    }
                    at(statement(9).entry, first->end) <= k => {
                        have first->end <= k by {
                            close();
                        }
                        have arena->occupied[k] == at(statement(7).entry, arena->occupied[k]) by {
                            instantiate(forall (j: int32) { allocated == 1 and first->end <= j and j < arena->capacity implies arena->occupied[j] == at(statement(7).entry, arena->occupied[j]) }, k);
                            close();
                        }
                        close();
                    }
                }
            }
        }
    }
    have at(statement(7).entry, s0.live) == 0 by {
        close();
    }
    have s0.live == 1 by {
        close();
    }
    // Expose only the selected region to record its descriptor separation.
    // Keep the region folded across the call; preserve the selected read explicitly.
    let { live: retained_live, capacity: retained_capacity } = unfold(s0);
    let { start: retained_first_start, end: retained_first_end } = unfold(r1);
    let s0 = fold(arena_state(arena), { live: retained_live, capacity: retained_capacity }) {
        requires arena->capacity <= 536870911 by close();
        requires arena->capacity == (retained_capacity as int32) by close();
        requires arena->live_regions == (retained_live as int32) by close();
        requires 0 <= (retained_live as int32) by close();
        requires separate(memory(arena->occupied[0..arena->capacity]), memory(arena->data[0..arena->capacity])) by close();
        requires separate(memory(*arena), memory(arena->data[0..arena->capacity])) by close();
        requires separate(memory(*arena), memory(arena->occupied[0..arena->capacity])) by close();
    };
    have separate(s0, memory(*first)) by { close(); }
    have separate(memory(*second), memory(*first)) by { close(); }
    have separate(s0 * memory(*second), memory(*first)) by {
        apply(separation::separate_star(s0, memory(*second), memory(*first)));
    }
    let r1 = fold(arena_region(first), { start: retained_first_start, end: retained_first_end }) {
        requires first->start == (retained_first_start as int32) by close();
        requires first->end == (retained_first_end as int32) by close();
        requires 0 <= (retained_first_start as int32) by close();
        requires (retained_first_start as int32) < (retained_first_end as int32) by close();
    };
    let { outcome: o2 } = step(arena_alloc, { st: s0 });
    have contains(at(statement(9).entry, s0) * memory(*second), statement(9).call(0).footprint) by { close(); }
    have contains(memory(*first), memory(first->arena)) by { close(); }
    have separate(statement(9).call(0).footprint, memory(first->arena)) by {
        apply(separation::separate_restrict(at(statement(9).entry, s0) * memory(*second), memory(*first), statement(9).call(0).footprint, memory(first->arena)));
    }
    have first->arena == at(statement(9).entry, first->arena) by {
        preserve(memory(first->arena), statement(9).call(0));
    }
    step();
    have separate(memory(allocated), memory(second->arena)) by { close(); }
    have separate(statement(9).assignment(allocated, 0).footprint, memory(second->arena)) by {
        deduce(separate(memory(allocated), memory(second->arena)));
    }
    have second->arena == at(statement(9).region(1).entry, second->arena) by {
        preserve(memory(second->arena), statement(9).assignment(allocated, 0));
    }
    have allocated == 1 implies second->arena == arena by {
        intro() {
            have at(statement(9).region(1).entry, second->arena) == arena;
            close();
        }
    }
    have arena->capacity == at(statement(9).entry, arena->capacity) by {
        close();
    }
    if at(region(18).entry, allocated) == at(region(18).entry, 0) {
        step();
        have o2.model == ArenaAllocOutcome::Failure() by close();
        have forall (k: int32) { 0 <= k and k < arena->capacity and (k < at(statement(9).entry, first->start) or at(statement(9).entry, first->end) <= k) implies arena->occupied[k] == 0 } by {
            intro() {
                intro() {
                    have 0 <= k;
                    have k < arena->capacity;
                    have k < at(statement(9).entry, first->start) or at(statement(9).entry, first->end) <= k;
                    have arena->occupied[k] == at(statement(9).entry, arena->occupied[k]) by {
                        instantiate(forall (j: int32) { allocated == 0 and 0 <= j and j < arena->capacity implies arena->occupied[j] == at(statement(9).entry, arena->occupied[j]) }, k);
                        close();
                    }
                    have k < at(statement(9).entry, arena->capacity) by {
                        close();
                    }
                    have at(statement(9).entry, arena->occupied[k]) == 0 by {
                        instantiate(forall (j: int32) { 0 <= j and j < at(statement(9).entry, arena->capacity) and (j < at(statement(9).entry, first->start) or at(statement(9).entry, first->end) <= j) implies at(statement(9).entry, arena->occupied[j]) == 0 }, k);
                        close();
                    }
                    close();
                }
            }
        }
        have at(statement(9).entry, s0.live) == 1 by {
            close();
        }
        have s0.live == 1 by {
            close();
        }
        have r1.end <= at(statement(9).entry, arena->capacity) by {
            close();
        }
        have s0.capacity == arena->capacity by {
            close();
        }
        have r1.end <= s0.capacity by {
            close();
        }
        have 1 <= s0.live by {
            deduce( (at(region(19).entry, s0.live) as int32) == (at(region(19).entry, 1) as
                    int32) );
        }
        have first->arena == arena by {
            close();
        }
        let f1 = statement(10).statement(0).entry;
        let { after: g1 } = step(arena_free, { r: r1, st: s0 });
        have first->arena == arena by {
            close();
        }
        have first->arena->capacity == at(f1, first->arena->capacity) by {
            close();
        }
        have arena->capacity == first->arena->capacity by {
            close();
        }
        have at(f1, first->arena->capacity) == at(f1, arena->capacity) by {
            close();
        }
        have arena->capacity == at(f1, arena->capacity) by {
            close();
        }
        have first->start == at(statement(9).entry, first->start) by {
            close();
        }
        have first->end == at(statement(9).entry, first->end) by {
            close();
        }
        have forall (k: int32) { 0 <= k and k < arena->capacity implies arena->occupied[k] == 0 } by {
            intro() {
                intro() {
                    have 0 <= k;
                    have k < arena->capacity;
                    have k < first->start implies arena->occupied[k] == 0 by {
                        intro() {
                            have first->arena->occupied[k] == at(f1, first->arena->occupied[k]) by {
                                instantiate(forall (j: int32) { 0 <= j and j < first->start implies first->arena->occupied[j] == at(f1, first->arena->occupied[j]) }, k);
                                close();
                            }
                            have at(f1, first->arena->occupied[k]) == at(f1, arena->occupied[k]) by {
                                close();
                            }
                            have k < at(f1, arena->capacity) by {
                                close();
                            }
                            have k < at(statement(9).entry, first->start) by {
                                close();
                            }
                            have k < at(statement(9).entry, first->start) or at(statement(9).entry, first->end) <= k by {
                                close();
                            }
                            have at(f1, arena->occupied[k]) == 0 by {
                                instantiate(forall (j: int32) { 0 <= j and j < at(f1, arena->capacity) and (j < at(statement(9).entry, first->start) or at(statement(9).entry, first->end) <= j) implies at(f1, arena->occupied[j]) == 0 }, k);
                                close();
                            }
                            rewrite(arena, first->arena);
                            rewrite(first->arena->occupied[k], at(f1, first->arena->occupied[k]));
                            rewrite(at(f1, first->arena->occupied[k]), at(f1, arena->occupied[k]));
                            rewrite(at(f1, arena->occupied[k]), 0);
                            close();
                        }
                    }
                    have first->start <= k and k < first->end implies arena->occupied[k] == 0 by {
                        intro() {
                            have first->start <= k;
                            have k < first->end;
                            have arena->occupied[k] == 0 by {
                                instantiate(forall (j: int32) { first->start <= j and j < first->end implies first->arena->occupied[j] == 0 }, k);
                                rewrite(arena, first->arena);
                                close();
                            }
                            close();
                        }
                    }
                    have first->end <= k implies arena->occupied[k] == 0 by {
                        intro() {
                            have k < first->arena->capacity by {
                                close();
                            }
                            have first->arena->occupied[k] == at(f1, first->arena->occupied[k]) by {
                                instantiate(forall (j: int32) { first->end <= j and j < first->arena->capacity implies first->arena->occupied[j] == at(f1, first->arena->occupied[j]) }, k);
                                close();
                            }
                            have at(f1, first->arena->occupied[k]) == at(f1, arena->occupied[k]) by {
                                close();
                            }
                            have k < at(f1, arena->capacity) by {
                                close();
                            }
                            have at(statement(9).entry, first->end) <= k by {
                                close();
                            }
                            have k < at(statement(9).entry, first->start) or at(statement(9).entry, first->end) <= k by {
                                close();
                            }
                            have at(f1, arena->occupied[k]) == 0 by {
                                instantiate(forall (j: int32) { 0 <= j and j < at(f1, arena->capacity) and (j < at(statement(9).entry, first->start) or at(statement(9).entry, first->end) <= j) implies at(f1, arena->occupied[j]) == 0 }, k);
                                close();
                            }
                            rewrite(arena, first->arena);
                            rewrite(first->arena->occupied[k], at(f1, first->arena->occupied[k]));
                            rewrite(at(f1, first->arena->occupied[k]), at(f1, arena->occupied[k]));
                            rewrite(at(f1, arena->occupied[k]), 0);
                            close();
                        }
                    }
                    if k < first->start {
                        have k < first->start by {
                            close();
                        }
                        have arena->occupied[k] == 0; close();
                    } else {
                        have first->start <= k by {
                            close();
                        }
                        if k < first->end {
                            have first->start <= k and k < first->end by {
                                close();
                            }
                            have arena->occupied[k] == 0; close();
                        } else {
                            have first->end <= k by {
                                close();
                            }
                            have arena->occupied[k] == 0; close();
                        }
                    }
                }
            }
        }
        step(arena_destroy, { st: g1 });
        unfold(o2);
        step();
        close();
        have result == 0 or result == 33 by {
            close();
        }
        close();
        close();
        close();
        close();
    } else {
        step();
        step();
    }
    have allocated == 1 by {
        cases {
            allocated == 0 => {
                close();
            }
            allocated == 1 => {
                close();
            }
        }
    }
    have o2.model == ArenaAllocOutcome::Success(second->start, second->end) by close();
    have second->end <= arena->capacity by close();
    let { allocated: r2 } = unfold(o2);
    have second->arena == arena by close();
    have at(statement(9).entry, s0.live) == 1 by {
        close();
    }
    have s0.live == 2 by {
        close();
    }
    have r2.start == at(statement(11).entry, second->start) by {
        close();
    }
    have r2.end == at(statement(11).entry, second->end) by {
        close();
    }
    have forall (k: int32) { 0 <= k and k < arena->capacity and (k < at(statement(9).entry, first->start) or at(statement(9).entry, first->end) <= k) and (k < at(statement(11).entry, second->start) or at(statement(11).entry, second->end) <= k) implies arena->occupied[k] == 0 } by {
        intro() {
            intro() {
                have 0 <= k;
                have k < arena->capacity;
                have k < at(statement(9).entry, first->start) or at(statement(9).entry, first->end) <= k;
                have k < at(statement(11).entry, second->start) or at(statement(11).entry, second->end) <= k;
                have k < at(statement(9).entry, arena->capacity) by {
                    close();
                }
                have at(statement(9).entry, arena->occupied[k]) == 0 by {
                    instantiate(forall (j: int32) { 0 <= j and j < at(statement(9).entry, arena->capacity) and (j < at(statement(9).entry, first->start) or at(statement(9).entry, first->end) <= j) implies at(statement(9).entry, arena->occupied[j]) == 0 }, k);
                    close();
                }
                cases {
                    k < at(statement(11).entry, second->start) => {
                        have k < second->start by {
                            close();
                        }
                        have arena->occupied[k] == at(statement(9).entry, arena->occupied[k]) by {
                            instantiate(forall (j: int32) { allocated == 1 and 0 <= j and j < second->start implies arena->occupied[j] == at(statement(9).entry, arena->occupied[j]) }, k);
                            close();
                        }
                        close();
                    }
                    at(statement(11).entry, second->end) <= k => {
                        have second->end <= k by {
                            close();
                        }
                        have arena->occupied[k] == at(statement(9).entry, arena->occupied[k]) by {
                            instantiate(forall (j: int32) { allocated == 1 and second->end <= j and j < arena->capacity implies arena->occupied[j] == at(statement(9).entry, arena->occupied[j]) }, k);
                            close();
                        }
                        close();
                    }
                }
            }
        }
    }
    have first->arena == arena by {
        close();
    }
    have r1.start < r1.end by close();
    have r1.end <= at(statement(9).entry, arena->capacity) by {
        close();
    }
    have s0.capacity == arena->capacity by {
        close();
    }
    have arena->capacity == at(statement(9).entry, arena->capacity) by {
        close();
    }
    have r1.end <= s0.capacity by {
        close();
    }
    have first->arena == arena by {
        close();
    }
    let { live: w1_live, capacity: w1_capacity } = unfold(s0);
    let { start: w1_start, end: w1_end } = unfold(r2);
    let s0 = fold(arena_state(arena), { live: w1_live, capacity: w1_capacity });
    have separate(r1, memory(*second)) by { close(); }
    have separate(s0, memory(*second)) by { close(); }
    have separate(r1 * s0, memory(*second)) by {
        apply(separation::separate_star(r1, s0, memory(*second)));
    }
    let r2 = fold(arena_region(second), { start: w1_start, end: w1_end });
    step(arena_write, { r: r1, st: s0 }) {
        requires 0 <= 0 by { close(); }
        requires r1.end <= s0.capacity by close();
        requires defined(r1.start + 0) and (to_integer(r1.start) + to_integer(0)) < to_integer(r1.end) by {
            all {
                defined(r1.start + 0) => {
                    close();
                }
                (to_integer(r1.start) + to_integer(0)) < to_integer(r1.end) => {
                    deduce(to_integer(r1.start) < to_integer(r1.end));
                }
            }
        }
    }
    have contains(at(statement(11).entry, r1) * at(statement(11).entry, s0), statement(11).footprint) by { close(); }
    have contains(memory(*second), memory(second->arena)) by { close(); }
    have separate(statement(11).footprint, memory(second->arena)) by {
        apply(separation::separate_restrict(at(statement(11).entry, r1) * at(statement(11).entry, s0), memory(*second), statement(11).footprint, memory(second->arena)));
    }
    have second->arena == at(statement(11).entry, second->arena) by {
        preserve(memory(second->arena), statement(11));
    }
    have r1.start == at(statement(11).entry, r1.start) by {
        close();
    }
    have at(statement(11).entry, r1.start) == at(statement(9).entry, first->start) by {
        close();
    }
    have r1.start == at(statement(9).entry, first->start) by {
        deduce(
            r1.start == at(statement(11).entry, r1.start),
            at(statement(11).entry, r1.start) == at(statement(9).entry, first->start)
        );
    }
    have r1.end == at(statement(11).entry, r1.end) by {
        close();
    }
    have at(statement(11).entry, r1.end) == at(statement(9).entry, first->end) by {
        close();
    }
    have r1.end == at(statement(9).entry, first->end) by {
        deduce(
            r1.end == at(statement(11).entry, r1.end),
            at(statement(11).entry, r1.end) == at(statement(9).entry, first->end)
        );
    }
    have s0.live == at(statement(11).entry, s0.live) by {
        close();
    }
    have at(statement(11).entry, s0.live) == 2 by {
        close();
    }
    have s0.live == 2 by {
        deduce(
            s0.live == at(statement(11).entry, s0.live),
            at(statement(11).entry, s0.live) == 2
        );
    }
    have r2.start == at(statement(11).entry, r2.start) by {
        close();
    }
    have at(statement(11).entry, r2.start) == at(statement(11).entry, second->start) by {
        close();
    }
    have r2.start == at(statement(11).entry, second->start) by {
        deduce(
            r2.start == at(statement(11).entry, r2.start),
            at(statement(11).entry, r2.start) == at(statement(11).entry, second->start)
        );
    }
    have r2.end == at(statement(11).entry, r2.end) by {
        close();
    }
    have at(statement(11).entry, r2.end) == at(statement(11).entry, second->end) by {
        close();
    }
    have r2.end == at(statement(11).entry, second->end) by {
        deduce(
            r2.end == at(statement(11).entry, r2.end),
            at(statement(11).entry, r2.end) == at(statement(11).entry, second->end)
        );
    }
    have first->arena == arena by {
        close();
    }
    have first->arena->capacity == at(statement(11).entry, first->arena->capacity) by {
        close();
    }
    have arena->capacity == first->arena->capacity by {
        close();
    }
    have at(statement(11).entry, first->arena->capacity) == at(statement(11).entry, arena->capacity) by {
        close();
    }
    have arena->capacity == at(statement(11).entry, arena->capacity) by {
        close();
    }
    have forall (k: int32) { 0 <= k and k < arena->capacity and (k < at(statement(9).entry, first->start) or at(statement(9).entry, first->end) <= k) and (k < at(statement(11).entry, second->start) or at(statement(11).entry, second->end) <= k) implies arena->occupied[k] == 0 } by {
        intro() {
            intro() {
                have 0 <= k;
                have k < arena->capacity;
                have k < at(statement(9).entry, first->start) or at(statement(9).entry, first->end) <= k;
                have k < at(statement(11).entry, second->start) or at(statement(11).entry, second->end) <= k;
                have k < first->arena->capacity by {
                    close();
                }
                have first->arena->occupied[k] == at(statement(11).entry, first->arena->occupied[k]) by {
                    instantiate(forall (j: int32) { 0 <= j and j < first->arena->capacity implies first->arena->occupied[j] == at(statement(11).entry, first->arena->occupied[j]) }, k);
                    close();
                }
                have at(statement(11).entry, first->arena->occupied[k]) == at(statement(11).entry, arena->occupied[k]) by {
                    close();
                }
                have k < at(statement(11).entry, arena->capacity) by {
                    close();
                }
                have at(statement(11).entry, arena->occupied[k]) == 0 by {
                    instantiate(forall (j: int32) { 0 <= j and j < at(statement(11).entry, arena->capacity) and (j < at(statement(9).entry, first->start) or at(statement(9).entry, first->end) <= j) and (j < at(statement(11).entry, second->start) or at(statement(11).entry, second->end) <= j) implies at(statement(11).entry, arena->occupied[j]) == 0 }, k);
                    close();
                }
                rewrite(arena, first->arena);
                rewrite(first->arena->occupied[k], at(statement(11).entry, first->arena->occupied[k]));
                rewrite(at(statement(11).entry, first->arena->occupied[k]), at(statement(11).entry, arena->occupied[k]));
                rewrite(at(statement(11).entry, arena->occupied[k]), 0);
                close();
            }
        }
    }
    have second->arena == arena by {
        close();
    }
    have r2.start < r2.end by close();
    have r2.end <= at(statement(11).entry, arena->capacity) by {
        close();
    }
    have s0.capacity == at(statement(11).entry, s0.capacity) by {
        close();
    }
    have at(statement(11).entry, s0.capacity) == at(statement(11).entry, arena->capacity) by {
        close();
    }
    have s0.capacity == arena->capacity by {
        close();
    }
    have arena->capacity == at(statement(11).entry, arena->capacity) by {
        close();
    }
    have r2.end <= s0.capacity by {
        close();
    }
    have first->arena->data == second->arena->data by {
        close();
    }
    let { live: w2_live, capacity: w2_capacity } = unfold(s0);
    let { start: w2_start, end: w2_end } = unfold(r1);
    have first->arena->data == at(statement(12).entry, arena->data) by {
        rewrite(first->arena, arena);
        close();
    }
    let s0 = fold(arena_state(arena), { live: w2_live, capacity: w2_capacity });
    have separate(r2, memory(*first)) by { close(); }
    have separate(s0, memory(*first)) by { close(); }
    have separate(r2 * s0, memory(*first)) by {
        apply(separation::separate_star(r2, s0, memory(*first)));
    }
    have separate(r2, memory(at(statement(12).entry, arena->data)[(w2_start as int32)..(w2_end as int32)])) by {
        rewrite(at(statement(12).entry, arena->data), first->arena->data);
        close();
    }
    have separate(s0, memory(at(statement(12).entry, arena->data)[(w2_start as int32)..(w2_end as int32)])) by {
        rewrite(at(statement(12).entry, arena->data), first->arena->data);
        close();
    }
    have separate(r2 * s0, memory(at(statement(12).entry, arena->data)[(w2_start as int32)..(w2_end as int32)])) by {
        apply(separation::separate_star(r2, s0, memory(at(statement(12).entry, arena->data)[(w2_start as int32)..(w2_end as int32)])));
    }
    have (w2_start as int32) <= ((first->start + 0) as int32) by { close(); }
    have ((first->start + 0) as int32) < (w2_end as int32) by { close(); }
    have defined(first->start + 0) by { close(); }
    have contains(memory(at(statement(12).entry, arena->data)[(w2_start as int32)..(w2_end as int32)]), memory(at(statement(12).entry, arena->data)[first->start + 0])) by {
        apply(separation::contains_element(at(statement(12).entry, arena->data), (w2_start as int32), (w2_end as int32), first->start + 0));
    }
    have contains(r2 * s0, r2 * s0) by { apply(separation::contains_refl(r2 * s0)); }
    have separate(r2 * s0, memory(at(statement(12).entry, arena->data)[first->start + 0])) by {
        apply(separation::separate_restrict(r2 * s0, memory(at(statement(12).entry, arena->data)[(w2_start as int32)..(w2_end as int32)]), r2 * s0, memory(at(statement(12).entry, arena->data)[first->start + 0])));
    }
    let r1 = fold(arena_region(first), { start: w2_start, end: w2_end });
    step(arena_write, { r: r2, st: s0 }) {
        requires 0 <= 0 by { close(); }
        requires r2.end <= s0.capacity by close();
        requires defined(r2.start + 0) and (to_integer(r2.start) + to_integer(0)) < to_integer(r2.end) by {
            all {
                defined(r2.start + 0) => {
                    close();
                }
                (to_integer(r2.start) + to_integer(0)) < to_integer(r2.end) => {
                    deduce(to_integer(r2.start) < to_integer(r2.end));
                }
            }
        }
    }
    have contains(at(statement(12).entry, r2) * at(statement(12).entry, s0), statement(12).footprint) by { close(); }
    have contains(memory(*first), memory(first->arena)) by { close(); }
    have separate(statement(12).footprint, memory(first->arena)) by {
        apply(separation::separate_restrict(at(statement(12).entry, r2) * at(statement(12).entry, s0), memory(*first), statement(12).footprint, memory(first->arena)));
    }
    have first->arena == at(statement(12).entry, first->arena) by {
        preserve(memory(first->arena), statement(12));
    }
    have contains(memory(*first), memory(first->start)) by { close(); }
    have separate(statement(12).footprint, memory(first->start)) by {
        apply(separation::separate_restrict(at(statement(12).entry, r2) * at(statement(12).entry, s0), memory(*first), statement(12).footprint, memory(first->start)));
    }
    have first->start == at(statement(12).entry, first->start) by {
        preserve(memory(first->start), statement(12));
    }
    have r1.start == at(statement(12).entry, r1.start) by {
        close();
    }
    have at(statement(12).entry, r1.start) == at(statement(9).entry, first->start) by {
        close();
    }
    have r1.start == at(statement(9).entry, first->start) by {
        deduce(
            r1.start == at(statement(12).entry, r1.start),
            at(statement(12).entry, r1.start) == at(statement(9).entry, first->start)
        );
    }
    have r1.end == at(statement(12).entry, r1.end) by {
        close();
    }
    have at(statement(12).entry, r1.end) == at(statement(9).entry, first->end) by {
        close();
    }
    have r1.end == at(statement(9).entry, first->end) by {
        deduce(
            r1.end == at(statement(12).entry, r1.end),
            at(statement(12).entry, r1.end) == at(statement(9).entry, first->end)
        );
    }
    have s0.live == at(statement(12).entry, s0.live) by {
        close();
    }
    have at(statement(12).entry, s0.live) == 2 by {
        close();
    }
    have s0.live == 2 by {
        close();
    }
    have r2.start == at(statement(12).entry, r2.start) by {
        close();
    }
    have at(statement(12).entry, r2.start) == at(statement(11).entry, second->start) by {
        close();
    }
    have r2.start == at(statement(11).entry, second->start) by {
        deduce(
            r2.start == at(statement(12).entry, r2.start),
            at(statement(12).entry, r2.start) == at(statement(11).entry, second->start)
        );
    }
    have r2.end == at(statement(12).entry, r2.end) by {
        close();
    }
    have at(statement(12).entry, r2.end) == at(statement(11).entry, second->end) by {
        close();
    }
    have r2.end == at(statement(11).entry, second->end) by {
        deduce(
            r2.end == at(statement(12).entry, r2.end),
            at(statement(12).entry, r2.end) == at(statement(11).entry, second->end)
        );
    }
    have second->arena == arena by {
        close();
    }
    have second->arena->capacity == at(statement(12).entry, second->arena->capacity) by {
        close();
    }
    have arena->capacity == second->arena->capacity by {
        close();
    }
    have at(statement(12).entry, second->arena->capacity) == at(statement(12).entry, arena->capacity) by {
        close();
    }
    have arena->capacity == at(statement(12).entry, arena->capacity) by {
        close();
    }
    have s0.capacity == at(statement(12).entry, s0.capacity) by {
        close();
    }
    have s0.capacity == arena->capacity by {
        rewrite(s0.capacity, at(statement(12).entry, s0.capacity));
        rewrite(at(statement(12).entry, s0.capacity), at(statement(12).entry, arena->capacity));
        rewrite(arena->capacity, at(statement(12).entry, arena->capacity));
        close();
    }
    have forall (k: int32) { 0 <= k and k < arena->capacity and (k < at(statement(9).entry, first->start) or at(statement(9).entry, first->end) <= k) and (k < at(statement(11).entry, second->start) or at(statement(11).entry, second->end) <= k) implies arena->occupied[k] == 0 } by {
        intro() {
            intro() {
                have 0 <= k;
                have k < arena->capacity;
                have k < at(statement(9).entry, first->start) or at(statement(9).entry, first->end) <= k;
                have k < at(statement(11).entry, second->start) or at(statement(11).entry, second->end) <= k;
                have k < second->arena->capacity by {
                    close();
                }
                have second->arena->occupied[k] == at(statement(12).entry, second->arena->occupied[k]) by {
                    instantiate(forall (j: int32) { 0 <= j and j < second->arena->capacity implies second->arena->occupied[j] == at(statement(12).entry, second->arena->occupied[j]) }, k);
                    close();
                }
                have at(statement(12).entry, second->arena->occupied[k]) == at(statement(12).entry, arena->occupied[k]) by {
                    close();
                }
                have k < at(statement(12).entry, arena->capacity) by {
                    rewrite(at(statement(12).entry, arena->capacity), arena->capacity);
                    close();
                }
                have at(statement(12).entry, arena->occupied[k]) == 0 by {
                    instantiate(forall (j: int32) { 0 <= j and j < at(statement(12).entry, arena->capacity) and (j < at(statement(9).entry, first->start) or at(statement(9).entry, first->end) <= j) and (j < at(statement(11).entry, second->start) or at(statement(11).entry, second->end) <= j) implies at(statement(12).entry, arena->occupied[j]) == 0 }, k);
                    close();
                }
                rewrite(arena, second->arena);
                rewrite(second->arena->occupied[k], at(statement(12).entry, second->arena->occupied[k]));
                rewrite(at(statement(12).entry, second->arena->occupied[k]), at(statement(12).entry, arena->occupied[k]));
                rewrite(at(statement(12).entry, arena->occupied[k]), 0);
                close();
            }
        }
    }
    have first->arena == arena by {
        close();
    }
    have s0.capacity == at(statement(12).entry, s0.capacity) by {
        close();
    }
    have r1.end <= s0.capacity by {
        close();
    }
    have first->arena->data == second->arena->data by {
        close();
    }
    have at(statement(12).entry, first->arena->data[(first->start + 0)]) == 11 by {
        close();
    }
    have first->start == at(statement(12).entry, first->start) by {
        close();
    }
    have second->arena->data == at(statement(12).entry, second->arena->data) by {
        close();
    }
    have at(statement(12).entry, second->arena->data) == at(statement(12).entry, first->arena->data) by {
        close();
    }
    have first->arena->data == at(statement(12).entry, first->arena->data) by {
        close();
    }
    have &first->arena->data[first->start + 0] == at(statement(12).entry, &first->arena->data[first->start + 0]) by {
        rewrite(first->arena->data, at(statement(12).entry, first->arena->data));
        rewrite(first->start, at(statement(12).entry, first->start));
        close();
    }
    let { live: framed_live, capacity: framed_capacity } = unfold(s0);
    have at(region(25).entry, separate(memory(arena->occupied[0..arena->capacity]), memory(arena->data[0..arena->capacity]))) by close();
    have separate(memory(arena->occupied[0..arena->capacity]), memory(arena->data[0..arena->capacity])) by {
        have arena->occupied == at(region(25).entry, arena->occupied) by close();
        have arena->data == at(region(25).entry, arena->data) by close();
        rewrite(arena->occupied, at(region(25).entry, arena->occupied));
        rewrite(arena->data, at(region(25).entry, arena->data));
        close();
    }
    have separate(memory(*arena), memory(arena->data[0..arena->capacity])) by {
        have arena->data == at(region(25).entry, arena->data) by close();
        rewrite(arena->data, at(region(25).entry, arena->data));
        close();
    }
    have separate(memory(*arena), memory(arena->occupied[0..arena->capacity])) by {
        have arena->occupied == at(region(25).entry, arena->occupied) by close();
        rewrite(arena->occupied, at(region(25).entry, arena->occupied));
        close();
    }
    let { start: framed_start, end: framed_end } = unfold(r1);
    let r1 = fold(arena_region(first), { start: framed_start, end: framed_end });
    let s0 = fold(arena_state(arena), { live: framed_live, capacity: framed_capacity });
    have r1.start == first->start by {
        close();
    }
    have first->start < r1.end by {
        rewrite(first->start, r1.start);
        close();
    }
    have (r1.start as int32) <= ((first->start + 0) as int32) by {
        rewrite(first->start, r1.start);
        close();
    }
    have ((first->start + 0) as int32) < (r1.end as int32) by {
        rewrite(first->start, r1.start);
        deduce(r1.start < r1.end);
    }
    have contains(memory(at(statement(12).entry, arena->data)[at(statement(12).entry, first->start) + 0]), memory(at(statement(12).entry, arena->data)[at(statement(12).entry, first->start) + 0])) by { apply(separation::contains_refl(memory(at(statement(12).entry, arena->data)[at(statement(12).entry, first->start) + 0]))); }
    have separate(statement(12).footprint, memory(at(statement(12).entry, arena->data)[at(statement(12).entry, first->start) + 0])) by {
        apply(separation::separate_restrict(at(statement(12).entry, r2) * at(statement(12).entry, s0), memory(at(statement(12).entry, arena->data)[at(statement(12).entry, first->start) + 0]), statement(12).footprint, memory(at(statement(12).entry, arena->data)[at(statement(12).entry, first->start) + 0])));
    }
    have at(statement(12).entry, arena->data)[at(statement(12).entry, first->start) + 0] == at(statement(12).entry, at(statement(12).entry, arena->data)[first->start + 0]) by { close(); }
    have at(statement(12).entry, first->arena->data) == at(statement(12).entry, arena->data) by { close(); }
    have first->arena->data == at(statement(12).entry, arena->data) by {
        rewrite(first->arena->data, at(statement(12).entry, first->arena->data));
        close();
    }
    have at(statement(12).exit, (let data: int32* = at(statement(12).entry, arena->data); data[at(statement(12).entry, first->start) + 0]))
        == at(statement(12).entry, (let data: int32* = at(statement(12).entry, arena->data); data[at(statement(12).entry, first->start) + 0])) by {
        preserve(memory(at(statement(12).entry, arena->data)[at(statement(12).entry, first->start) + 0]), statement(12));
    }
    have first->arena->data[(first->start + 0)] == at(statement(12).entry, first->arena->data[(first->start + 0)]) by {
        rewrite(first->arena->data, at(statement(12).entry, arena->data));
        rewrite(first->start, at(statement(12).entry, first->start));
        close();
    }
    have first->arena->data[(first->start + 0)] == 11 by {
        rewrite(first->arena->data[(first->start + 0)], at(statement(12).entry, first->arena->data[(first->start +
                0)])); close();
    }
    have second->arena->data[(second->start + 0)] == 22 by {
        close();
    }
    let { live: kept_live, capacity: kept_capacity } = unfold(s0);
    let { start: kept_start, end: kept_end } = unfold(r2);
    have ((second->start + 0) as int32) == (kept_start as int32) by {
        rewrite(second->start, kept_start);
        close();
    }
    have second->arena->data[kept_start] == 22 by {
        rewrite((kept_start as int32), ((second->start + 0) as int32));
        close();
    }
    let kept = fold(preserved_cell((second->arena->data + kept_start)), { value: 22 });
    let s0 = fold(arena_state(arena), { live: kept_live, capacity: kept_capacity });
    step(arena_read, { r: r1, st: s0 });
    step();
    let { live: returned_live, capacity: returned_capacity } = unfold(s0);
    have at(region(27).entry, separate(memory(arena->occupied[0..arena->capacity]), memory(arena->data[0..arena->capacity]))) by close();
    have separate(memory(arena->occupied[0..arena->capacity]), memory(arena->data[0..arena->capacity])) by {
        have arena->occupied == at(region(27).entry, arena->occupied) by close();
        have arena->data == at(region(27).entry, arena->data) by close();
        rewrite(arena->occupied, at(region(27).entry, arena->occupied));
        rewrite(arena->data, at(region(27).entry, arena->data));
        close();
    }
    have separate(memory(*arena), memory(arena->data[0..arena->capacity])) by {
        have arena->data == at(region(27).entry, arena->data) by close();
        rewrite(arena->data, at(region(27).entry, arena->data));
        close();
    }
    have separate(memory(*arena), memory(arena->occupied[0..arena->capacity])) by {
        have arena->occupied == at(region(27).entry, arena->occupied) by close();
        rewrite(arena->occupied, at(region(27).entry, arena->occupied));
        close();
    }
    let {  } = unfold(kept);
    let s0 = fold(arena_state(arena), { live: returned_live, capacity: returned_capacity });
    have r1.start == at(statement(13).entry, r1.start) by {
        close();
    }
    have at(statement(13).entry, r1.start) == at(statement(9).entry, first->start) by {
        close();
    }
    have r1.start == at(statement(9).entry, first->start) by {
        rewrite(r1.start, at(statement(13).entry, r1.start)); close();
    }
    have r1.end == at(statement(13).entry, r1.end) by {
        close();
    }
    have at(statement(13).entry, r1.end) == at(statement(9).entry, first->end) by {
        close();
    }
    have r1.end == at(statement(9).entry, first->end) by {
        rewrite(r1.end, at(statement(13).entry, r1.end)); close();
    }
    have s0.live == at(statement(13).entry, s0.live) by {
        close();
    }
    have at(statement(13).entry, s0.live) == 2 by {
        close();
    }
    have s0.live == 2 by {
        rewrite(s0.live, at(statement(13).entry, s0.live)); close();
    }
    have kept_start == at(statement(13).entry, kept_start) by {
        close();
    }
    have at(statement(13).entry, kept_start) == at(statement(11).entry, second->start) by {
        close();
    }
    have kept_start == at(statement(11).entry, second->start) by {
        rewrite(kept_start, at(statement(13).entry, kept_start)); close();
    }
    have kept_end == at(statement(13).entry, kept_end) by {
        close();
    }
    have at(statement(13).entry, kept_end) == at(statement(11).entry, second->end) by {
        close();
    }
    have kept_end == at(statement(11).entry, second->end) by {
        rewrite(kept_end, at(statement(13).entry, kept_end)); close();
    }
    have first_value == 11 by {
        close();
    }
    have first->arena == arena by {
        rewrite(first->arena, at(statement(13).entry, first->arena)); close();
    }
    have first->arena->capacity == at(statement(13).entry, first->arena->capacity) by {
        close();
    }
    have arena->capacity == first->arena->capacity by {
        close();
    }
    have at(statement(13).entry, first->arena->capacity) == at(statement(13).entry, arena->capacity) by {
        close();
    }
    have arena->capacity == at(statement(13).entry, arena->capacity) by {
        rewrite(arena->capacity, first->arena->capacity);
        rewrite(first->arena->capacity, at(statement(13).entry, first->arena->capacity));
        rewrite(at(statement(13).entry, first->arena->capacity), at(statement(13).entry, arena->capacity));
        close();
    }
    have s0.capacity == at(statement(13).entry, s0.capacity) by {
        close();
    }
    have s0.capacity == arena->capacity by {
        close();
    }
    have forall (k: int32) { 0 <= k and k < arena->capacity and (k < at(statement(9).entry, first->start) or at(statement(9).entry, first->end) <= k) and (k < at(statement(11).entry, second->start) or at(statement(11).entry, second->end) <= k) implies arena->occupied[k] == 0 } by {
        intro() {
            intro() {
                have 0 <= k;
                have k < arena->capacity;
                have k < at(statement(9).entry, first->start) or at(statement(9).entry, first->end) <= k;
                have k < at(statement(11).entry, second->start) or at(statement(11).entry, second->end) <= k;
                have k < first->arena->capacity by {
                    close();
                }
                have first->arena->occupied[k] == at(statement(13).entry, first->arena->occupied[k]) by {
                    instantiate(forall (j: int32) { 0 <= j and j < first->arena->capacity implies first->arena->occupied[j] == at(statement(13).entry, first->arena->occupied[j]) }, k);
                    close();
                }
                have at(statement(13).entry, first->arena->occupied[k]) == at(statement(13).entry, arena->occupied[k]) by {
                    rewrite(at(statement(13).entry, first->arena), arena);
                    close();
                }
                have k < at(statement(13).entry, arena->capacity) by {
                    rewrite(at(statement(13).entry, arena->capacity), arena->capacity);
                    close();
                }
                have at(statement(13).entry, arena->occupied[k]) == 0 by {
                    instantiate(forall (j: int32) { 0 <= j and j < at(statement(13).entry, arena->capacity) and (j < at(statement(9).entry, first->start) or at(statement(9).entry, first->end) <= j) and (j < at(statement(11).entry, second->start) or at(statement(11).entry, second->end) <= j) implies at(statement(13).entry, arena->occupied[j]) == 0 }, k);
                    close();
                }
                rewrite(arena, first->arena);
                rewrite(first->arena->occupied[k], at(statement(13).entry, first->arena->occupied[k]));
                rewrite(at(statement(13).entry, first->arena->occupied[k]), at(statement(13).entry, arena->occupied[k]));
                rewrite(at(statement(13).entry, arena->occupied[k]), 0);
                close();
            }
        }
    }
    have second->arena == arena by {
        close();
    }
    have second->start == at(statement(13).entry, second->start) by {
        close();
    }
    have first->arena->data == at(statement(13).entry, first->arena->data) by {
        close();
    }
    have second->arena->data == first->arena->data by {
        close();
    }
    have at(statement(13).entry, first->arena->data) == at(statement(13).entry, second->arena->data) by {
        close();
    }
    have second->arena->data == at(statement(13).entry, second->arena->data) by {
        close();
    }
    have &second->arena->data[second->start + 0] == (at(statement(13).entry, second->arena->data) + kept_start) by {
        rewrite(second->arena->data, at(statement(13).entry, second->arena->data));
        rewrite(second->start, at(statement(13).entry, second->start));
        rewrite(at(statement(13).entry, second->start), kept_start);
        close();
    }
    have second->arena->data[(second->start + 0)] == 22 by {
        rewrite(&second->arena->data[second->start + 0], (at(statement(13).entry, second->arena->data) + kept_start));
        close();
    }
    have (at(statement(13).entry, second->arena->data) + at(statement(13).entry, second->start)) == (second->arena->data + kept_start) by {
        rewrite(second->arena->data, at(statement(13).entry, second->arena->data));
        rewrite(at(statement(13).entry, second->start), kept_start);
        close();
    }
    have (at(statement(13).entry, second->arena->data) + (at(statement(13).entry, second->start) + 1)) == (second->arena->data + (kept_start + 1)) by {
        rewrite(second->arena->data, at(statement(13).entry, second->arena->data));
        rewrite(at(statement(13).entry, second->start), kept_start);
        close();
    }
    let r2 = fold(arena_region(second), { start: kept_start, end: kept_end });
    have r2.end <= s0.capacity by {
        close();
    }
    let { live: m4_live, capacity: m4_capacity } = unfold(s0);
    let { start: m4_start, end: m4_end } = unfold(r1);
    let s0 = fold(arena_state(arena), { live: m4_live, capacity: m4_capacity });
    have separate(r2, memory(*first)) by { close(); }
    have separate(s0, memory(*first)) by { close(); }
    have separate(r2 * s0, memory(*first)) by {
        apply(separation::separate_star(r2, s0, memory(*first)));
    }
    let r1 = fold(arena_region(first), { start: m4_start, end: m4_end });
    have second->arena == arena by close();
    have forall (k: int32) { 0 <= k and k < arena->capacity implies second->arena->occupied[k] == arena->occupied[k] } by {
        intro() {
            intro() {
                rewrite(second->arena, arena);
                close();
            }
        }
    }
    step(arena_read, { r: r2, st: s0 });
    have contains(at(statement(14).entry, r2) * at(statement(14).entry, s0), statement(14).call(0).footprint) by { close(); }
    have contains(memory(*first), memory(first->arena)) by { close(); }
    have separate(statement(14).call(0).footprint, memory(first->arena)) by {
        apply(separation::separate_restrict(at(statement(14).entry, r2) * at(statement(14).entry, s0), memory(*first), statement(14).call(0).footprint, memory(first->arena)));
    }
    have first->arena == at(statement(14).entry, first->arena) by {
        preserve(memory(first->arena), statement(14).call(0));
    }
    step();
    have r1.start == at(statement(14).entry, r1.start) by {
        close();
    }
    have at(statement(14).entry, r1.start) == at(statement(9).entry, first->start) by {
        close();
    }
    have r1.start == at(statement(9).entry, first->start) by {
        rewrite(r1.start, at(statement(14).entry, r1.start)); close();
    }
    have r1.end == at(statement(14).entry, r1.end) by {
        close();
    }
    have at(statement(14).entry, r1.end) == at(statement(9).entry, first->end) by {
        close();
    }
    have r1.end == at(statement(9).entry, first->end) by {
        rewrite(r1.end, at(statement(14).entry, r1.end)); close();
    }
    have s0.live == at(statement(14).entry, s0.live) by {
        close();
    }
    have at(statement(14).entry, s0.live) == 2 by {
        close();
    }
    have s0.live == 2 by {
        rewrite(s0.live, at(statement(14).entry, s0.live)); close();
    }
    have r2.start == at(statement(14).entry, r2.start) by {
        close();
    }
    have at(statement(14).entry, r2.start) == at(statement(11).entry, second->start) by {
        close();
    }
    have r2.start == at(statement(11).entry, second->start) by {
        rewrite(r2.start, at(statement(14).entry, r2.start)); close();
    }
    have r2.end == at(statement(14).entry, r2.end) by {
        close();
    }
    have at(statement(14).entry, r2.end) == at(statement(11).entry, second->end) by {
        close();
    }
    have r2.end == at(statement(11).entry, second->end) by {
        rewrite(r2.end, at(statement(14).entry, r2.end)); close();
    }
    have second_value == 22 by {
        close();
    }
    have first_value == 11 by {
        close();
    }
    step();
    have value == 33 by {
        close();
    }
    have second->arena == arena by {
        close();
    }
    have second->arena->capacity == at(statement(14).entry, second->arena->capacity) by {
        close();
    }
    have arena->capacity == second->arena->capacity by {
        close();
    }
    have at(statement(14).entry, second->arena->capacity) == at(statement(14).entry, arena->capacity) by {
        rewrite(at(statement(14).entry, second->arena), arena);
        close();
    }
    have arena->capacity == at(statement(14).entry, arena->capacity) by {
        rewrite(arena->capacity, second->arena->capacity);
        rewrite(second->arena->capacity, at(statement(14).entry, second->arena->capacity));
        rewrite(at(statement(14).entry, second->arena->capacity), at(statement(14).entry, arena->capacity));
        close();
    }
    have s0.capacity == at(statement(14).entry, s0.capacity) by {
        close();
    }
    have s0.capacity == arena->capacity by {
        close();
    }
    have forall (k: int32) { 0 <= k and k < arena->capacity and (k < at(statement(9).entry, first->start) or at(statement(9).entry, first->end) <= k) and (k < at(statement(11).entry, second->start) or at(statement(11).entry, second->end) <= k) implies arena->occupied[k] == 0 } by {
        intro() {
            intro() {
                have 0 <= k;
                have k < arena->capacity;
                have k < at(statement(9).entry, first->start) or at(statement(9).entry, first->end) <= k;
                have k < at(statement(11).entry, second->start) or at(statement(11).entry, second->end) <= k;
                have k < second->arena->capacity by {
                    rewrite(second->arena->capacity, arena->capacity);
                    close();
                }
                have second->arena->occupied[k] == at(statement(14).entry, second->arena->occupied[k]) by {
                    instantiate(forall (j: int32) { 0 <= j and j < second->arena->capacity implies second->arena->occupied[j] == at(statement(14).entry, second->arena->occupied[j]) }, k);
                    close();
                }
                have k < at(statement(14).entry, arena->capacity) by {
                    rewrite(at(statement(14).entry, arena->capacity), arena->capacity);
                    close();
                }
                have at(statement(14).entry, second->arena->occupied[k]) == at(statement(14).entry, arena->occupied[k]) by {
                    instantiate(at(statement(14).entry, forall (j: int32) { 0 <= j and j < arena->capacity implies second->arena->occupied[j] == arena->occupied[j] }), k);
                    close();
                }
                have at(statement(14).entry, arena->occupied[k]) == 0 by {
                    instantiate(forall (j: int32) { 0 <= j and j < at(statement(14).entry, arena->capacity) and (j < at(statement(9).entry, first->start) or at(statement(9).entry, first->end) <= j) and (j < at(statement(11).entry, second->start) or at(statement(11).entry, second->end) <= j) implies at(statement(14).entry, arena->occupied[j]) == 0 }, k);
                    close();
                }
                rewrite(arena, second->arena);
                rewrite(second->arena->occupied[k], at(statement(14).entry, second->arena->occupied[k]));
                rewrite(at(statement(14).entry, second->arena->occupied[k]), at(statement(14).entry, arena->occupied[k]));
                rewrite(at(statement(14).entry, arena->occupied[k]), 0);
                close();
            }
        }
    }
    have s0.live == 2 by {
        close();
    }
    have 1 <= s0.live by {
        deduce( (at(region(30).entry, s0.live) as int32) == (at(region(30).entry, 2) as
                int32) );
    }
    have r2.end <= s0.capacity by {
        close();
    }
    have s0.capacity == arena->capacity by {
        close();
    }
    have r1.end <= s0.capacity by {
        have r1.end == at(statement(14).entry, r1.end) by {
            close();
        }
        have s0.capacity == at(statement(14).entry, s0.capacity) by {
            close();
        }
        have at(statement(14).entry, r1.end) <= at(statement(14).entry, s0.capacity) by {
            close();
        }
        close();
    }
    have first->arena == arena by { close(); }
    let { live: f2_live, capacity: f2_capacity } = unfold(s0);
    let { start: f2_start, end: f2_end } = unfold(r1);
    unfold(arena_cells(arena->data, arena->occupied, arena->capacity));
    have viewable(arena->occupied[0..arena->capacity]) by {
        observe(arena->occupied[0..arena->capacity]);
    }
    fold(arena_cells(arena->data, arena->occupied, arena->capacity));
    let s0 = fold(arena_state(arena), { live: f2_live, capacity: f2_capacity });
    have separate(r2, memory(*first)) by { close(); }
    have separate(s0, memory(*first)) by { close(); }
    have separate(r2 * s0, memory(*first)) by {
        apply(separation::separate_star(r2, s0, memory(*first)));
    }
    let r1 = fold(arena_region(first), { start: f2_start, end: f2_end });
    have second->arena == arena by close();
    have second->arena->occupied == arena->occupied by {
        rewrite(second->arena, arena);
        close();
    }
    have forall (k: int32) { 0 <= k and k < arena->capacity implies second->arena->occupied[k] == arena->occupied[k] } by {
        intro() {
            intro() {
                apply(arena_read_from_equal_array_addresses(arena->occupied, second->arena->occupied, arena->capacity, k));
                close();
            }
        }
    }
    let { after: g2 } = step(arena_free, { r: r2, st: s0 });
    have contains(at(statement(16).entry, r2) * at(statement(16).entry, s0), statement(16).footprint) by { close(); }
    have contains(memory(*first), memory(first->arena)) by { close(); }
    have separate(statement(16).footprint, memory(first->arena)) by {
        apply(separation::separate_restrict(at(statement(16).entry, r2) * at(statement(16).entry, s0), memory(*first), statement(16).footprint, memory(first->arena)));
    }
    have first->arena == at(statement(16).entry, first->arena) by {
        preserve(memory(first->arena), statement(16));
    }
    have r1.start == at(statement(16).entry, r1.start) by {
        close();
    }
    have at(statement(16).entry, r1.start) == at(statement(9).entry, first->start) by {
        close();
    }
    have r1.start == at(statement(9).entry, first->start) by {
        rewrite(r1.start, at(statement(16).entry, r1.start)); close();
    }
    have r1.end == at(statement(16).entry, r1.end) by {
        close();
    }
    have at(statement(16).entry, r1.end) == at(statement(9).entry, first->end) by {
        close();
    }
    have r1.end == at(statement(9).entry, first->end) by {
        rewrite(r1.end, at(statement(16).entry, r1.end)); close();
    }
    have second->arena == arena by {
        close();
    }
    have second->arena->capacity == at(statement(16).entry, second->arena->capacity) by {
        close();
    }
    have arena->capacity == second->arena->capacity by {
        close();
    }
    have at(statement(16).entry, second->arena->capacity) == at(statement(16).entry, arena->capacity) by {
        rewrite(at(statement(16).entry, second->arena), arena);
        close();
    }
    have arena->capacity == at(statement(16).entry, arena->capacity) by {
        rewrite(arena->capacity, second->arena->capacity);
        rewrite(second->arena->capacity, at(statement(16).entry, second->arena->capacity));
        rewrite(at(statement(16).entry, second->arena->capacity), at(statement(16).entry, arena->capacity));
        close();
    }
    have second->start == at(statement(16).entry, r2.start) by {
        close();
    }
    have at(statement(16).entry, r2.start) == at(statement(11).entry, second->start) by {
        close();
    }
    have second->start == at(statement(11).entry, second->start) by {
        rewrite(second->start, at(statement(16).entry, r2.start)); close();
    }
    have second->end == at(statement(16).entry, r2.end) by {
        close();
    }
    have at(statement(16).entry, r2.end) == at(statement(11).entry, second->end) by {
        close();
    }
    have second->end == at(statement(11).entry, second->end) by {
        rewrite(second->end, at(statement(16).entry, r2.end)); close();
    }
    have forall (k: int32) { 0 <= k and k < arena->capacity and (k < at(statement(9).entry, first->start) or at(statement(9).entry, first->end) <= k) implies arena->occupied[k] == 0 } by {
        intro() {
            intro() {
                have 0 <= k;
                have k < arena->capacity;
                have k < at(statement(9).entry, first->start) or at(statement(9).entry, first->end) <= k;
                have k < second->start implies arena->occupied[k] == 0 by {
                    intro() {
                        have second->arena->occupied[k] == at(statement(16).entry, second->arena->occupied[k]) by {
                            instantiate(forall (j: int32) { 0 <= j and j < second->start implies second->arena->occupied[j] == at(statement(16).entry, second->arena->occupied[j]) }, k);
                            close();
                        }
                        have k < at(statement(16).entry, arena->capacity) by {
                            rewrite(at(statement(16).entry, arena->capacity), arena->capacity);
                            close();
                        }
                        have at(statement(16).entry, second->arena->occupied[k]) == at(statement(16).entry, arena->occupied[k]) by {
                            instantiate(at(statement(16).entry, forall (j: int32) { 0 <= j and j < arena->capacity implies second->arena->occupied[j] == arena->occupied[j] }), k);
                            close();
                        }
                        have k < at(statement(11).entry, second->start) by {
                            close();
                        }
                        have k < at(statement(11).entry, second->start) or at(statement(11).entry, second->end) <= k by {
                            close();
                        }
                        have at(statement(16).entry, arena->occupied[k]) == 0 by {
                            instantiate(forall (j: int32) { 0 <= j and j < at(statement(16).entry, arena->capacity) and (j < at(statement(9).entry, first->start) or at(statement(9).entry, first->end) <= j) and (j < at(statement(11).entry, second->start) or at(statement(11).entry, second->end) <= j) implies at(statement(16).entry, arena->occupied[j]) == 0 }, k);
                            close();
                        }
                        rewrite(arena, second->arena);
                        rewrite(second->arena->occupied[k], at(statement(16).entry, second->arena->occupied[k]));
                        rewrite(at(statement(16).entry, second->arena->occupied[k]), at(statement(16).entry, arena->occupied[k]));
                        rewrite(at(statement(16).entry, arena->occupied[k]), 0);
                        close();
                    }
                }
                have second->start <= k and k < second->end implies arena->occupied[k] == 0 by {
                    intro() {
                        have second->start <= k;
                        have k < second->end;
                        have arena->occupied[k] == 0 by {
                            instantiate(forall (j: int32) { second->start <= j and j < second->end implies second->arena->occupied[j] == 0 }, k);
                            rewrite(arena, second->arena);
                            close();
                        }
                        close();
                    }
                }
                have second->end <= k implies arena->occupied[k] == 0 by {
                    intro() {
                        have k < second->arena->capacity by {
                            rewrite(second->arena->capacity, arena->capacity);
                            close();
                        }
                        have second->arena->occupied[k] == at(statement(16).entry, second->arena->occupied[k]) by {
                            instantiate(forall (j: int32) { second->end <= j and j < second->arena->capacity implies second->arena->occupied[j] == at(statement(16).entry, second->arena->occupied[j]) }, k);
                            close();
                        }
                        have k < at(statement(16).entry, arena->capacity) by {
                            rewrite(at(statement(16).entry, arena->capacity), arena->capacity);
                            close();
                        }
                        have at(statement(16).entry, second->arena->occupied[k]) == at(statement(16).entry, arena->occupied[k]) by {
                            instantiate(at(statement(16).entry, forall (j: int32) { 0 <= j and j < arena->capacity implies second->arena->occupied[j] == arena->occupied[j] }), k);
                            close();
                        }
                        have at(statement(11).entry, second->end) <= k by {
                            rewrite(at(statement(11).entry, second->end), second->end);
                            close();
                        }
                        have k < at(statement(11).entry, second->start) or at(statement(11).entry, second->end) <= k by {
                            close();
                        }
                        have at(statement(16).entry, arena->occupied[k]) == 0 by {
                            instantiate(forall (j: int32) { 0 <= j and j < at(statement(16).entry, arena->capacity) and (j < at(statement(9).entry, first->start) or at(statement(9).entry, first->end) <= j) and (j < at(statement(11).entry, second->start) or at(statement(11).entry, second->end) <= j) implies at(statement(16).entry, arena->occupied[j]) == 0 }, k);
                            close();
                        }
                        rewrite(arena, second->arena);
                        rewrite(second->arena->occupied[k], at(statement(16).entry, second->arena->occupied[k]));
                        rewrite(at(statement(16).entry, second->arena->occupied[k]), at(statement(16).entry, arena->occupied[k]));
                        rewrite(at(statement(16).entry, arena->occupied[k]), 0);
                        close();
                    }
                }
                if k < second->start {
                    have k < second->start by {
                        close();
                    }
                    have arena->occupied[k] == 0; close();
                } else {
                    have second->start <= k by {
                        close();
                    }
                    if k < second->end {
                        have second->start <= k and k < second->end by {
                            close();
                        }
                        have arena->occupied[k] == 0; close();
                    } else {
                        have second->end <= k by {
                            close();
                        }
                        have arena->occupied[k] == 0; close();
                    }
                }
            }
        }
    }
    have g2.live == 1 by {
        close();
    }
    have 1 <= g2.live by {
        deduce( (at(region(31).entry, g2.live) as int32) == (at(region(31).entry, 1) as
                int32) );
    }
    have g2.capacity == at(statement(16).entry, s0.capacity) by {
        close();
    }
    have at(statement(16).entry, s0.capacity) == at(statement(16).entry, arena->capacity) by {
        close();
    }
    have g2.capacity == arena->capacity by {
        close();
    }
    have r1.end <= g2.capacity by {
        have r1.end == at(statement(16).entry, r1.end) by {
            close();
        }
        have at(statement(16).entry, r1.end) <= at(statement(16).entry, s0.capacity) by {
            close();
        }
        close();
    }
    have first->arena == arena by {
        close();
    }
    let { after: g3 } = step(arena_free, { r: r1, st: g2 });
    have first->arena == arena by {
        rewrite(first->arena, at(statement(17).entry, first->arena)); close();
    }
    have first->arena->capacity == at(statement(17).entry, first->arena->capacity) by {
        close();
    }
    have arena->capacity == first->arena->capacity by {
        close();
    }
    have at(statement(17).entry, first->arena->capacity) == at(statement(17).entry, arena->capacity) by {
        close();
    }
    have arena->capacity == at(statement(17).entry, arena->capacity) by {
        rewrite(arena->capacity, first->arena->capacity);
        rewrite(first->arena->capacity, at(statement(17).entry, first->arena->capacity));
        rewrite(at(statement(17).entry, first->arena->capacity), at(statement(17).entry, arena->capacity));
        close();
    }
    have first->start == at(statement(17).entry, r1.start) by {
        close();
    }
    have at(statement(17).entry, r1.start) == at(statement(9).entry, first->start) by {
        close();
    }
    have first->start == at(statement(9).entry, first->start) by {
        rewrite(first->start, at(statement(17).entry, r1.start)); close();
    }
    have first->end == at(statement(17).entry, r1.end) by {
        close();
    }
    have at(statement(17).entry, r1.end) == at(statement(9).entry, first->end) by {
        close();
    }
    have first->end == at(statement(9).entry, first->end) by {
        rewrite(first->end, at(statement(17).entry, r1.end)); close();
    }
    have forall (k: int32) { 0 <= k and k < arena->capacity implies arena->occupied[k] == 0 } by {
        intro() {
            intro() {
                have 0 <= k;
                have k < arena->capacity;
                have k < first->start implies arena->occupied[k] == 0 by {
                    intro() {
                        have first->arena->occupied[k] == at(statement(17).entry, first->arena->occupied[k]) by {
                            instantiate(forall (j: int32) { 0 <= j and j < first->start implies first->arena->occupied[j] == at(statement(17).entry, first->arena->occupied[j]) }, k);
                            close();
                        }
                        have at(statement(17).entry, first->arena->occupied[k]) == at(statement(17).entry, arena->occupied[k]) by {
                            rewrite(at(statement(17).entry, first->arena), arena);
                            close();
                        }
                        have k < at(statement(17).entry, arena->capacity) by {
                            close();
                        }
                        have k < at(statement(9).entry, first->start) by {
                            close();
                        }
                        have k < at(statement(9).entry, first->start) or at(statement(9).entry, first->end) <= k by {
                            close();
                        }
                        have at(statement(17).entry, arena->occupied[k]) == 0 by {
                            instantiate(forall (j: int32) { 0 <= j and j < at(statement(17).entry, arena->capacity) and (j < at(statement(9).entry, first->start) or at(statement(9).entry, first->end) <= j) implies at(statement(17).entry, arena->occupied[j]) == 0 }, k);
                            close();
                        }
                        rewrite(arena, first->arena);
                        rewrite(first->arena->occupied[k], at(statement(17).entry, first->arena->occupied[k]));
                        rewrite(at(statement(17).entry, first->arena->occupied[k]), at(statement(17).entry, arena->occupied[k]));
                        rewrite(at(statement(17).entry, arena->occupied[k]), 0);
                        close();
                    }
                }
                have first->start <= k and k < first->end implies arena->occupied[k] == 0 by {
                    intro() {
                        have first->start <= k;
                        have k < first->end;
                        have arena->occupied[k] == 0 by {
                            instantiate(forall (j: int32) { first->start <= j and j < first->end implies first->arena->occupied[j] == 0 }, k);
                            rewrite(arena, first->arena);
                            close();
                        }
                        close();
                    }
                }
                have first->end <= k implies arena->occupied[k] == 0 by {
                    intro() {
                        have k < first->arena->capacity by {
                            close();
                        }
                        have first->arena->occupied[k] == at(statement(17).entry, first->arena->occupied[k]) by {
                            instantiate(forall (j: int32) { first->end <= j and j < first->arena->capacity implies first->arena->occupied[j] == at(statement(17).entry, first->arena->occupied[j]) }, k);
                            close();
                        }
                        have at(statement(17).entry, first->arena->occupied[k]) == at(statement(17).entry, arena->occupied[k]) by {
                            rewrite(at(statement(17).entry, first->arena), arena);
                            close();
                        }
                        have k < at(statement(17).entry, arena->capacity) by {
                            close();
                        }
                        have at(statement(9).entry, first->end) <= k by {
                            close();
                        }
                        have k < at(statement(9).entry, first->start) or at(statement(9).entry, first->end) <= k by {
                            close();
                        }
                        have at(statement(17).entry, arena->occupied[k]) == 0 by {
                            instantiate(forall (j: int32) { 0 <= j and j < at(statement(17).entry, arena->capacity) and (j < at(statement(9).entry, first->start) or at(statement(9).entry, first->end) <= j) implies at(statement(17).entry, arena->occupied[j]) == 0 }, k);
                            close();
                        }
                        rewrite(arena, first->arena);
                        rewrite(first->arena->occupied[k], at(statement(17).entry, first->arena->occupied[k]));
                        rewrite(at(statement(17).entry, first->arena->occupied[k]), at(statement(17).entry, arena->occupied[k]));
                        rewrite(at(statement(17).entry, arena->occupied[k]), 0);
                        close();
                    }
                }
                if k < first->start {
                    have k < first->start by {
                        close();
                    }
                    have arena->occupied[k] == 0; close();
                } else {
                    have first->start <= k by {
                        close();
                    }
                    if k < first->end {
                        have first->start <= k and k < first->end by {
                            close();
                        }
                        have arena->occupied[k] == 0; close();
                    } else {
                        have first->end <= k by {
                            close();
                        }
                        have arena->occupied[k] == 0; close();
                    }
                }
            }
        }
    }
    have g3.live == 0 by {
        close();
    }
    have g3.live < 2147483647 by {
        rewrite(g3.live, 0);
        close();
    }
    let { outcome: o3 } = step(arena_alloc, { st: g3 });
    step();
    have separate(memory(allocated), memory(combined->arena)) by { close(); }
    have separate(statement(18).assignment(allocated, 0).footprint, memory(combined->arena)) by {
        deduce(separate(memory(allocated), memory(combined->arena)));
    }
    have combined->arena == at(statement(18).region(1).entry, combined->arena) by {
        preserve(memory(combined->arena), statement(18).assignment(allocated, 0));
    }
    have allocated == 1 implies combined->arena == arena by {
        intro() {
            have at(statement(18).region(1).entry, combined->arena) == arena;
            close();
        }
    }
    have arena->capacity == at(statement(18).entry, arena->capacity) by {
        close();
    }
    if at(region(34).entry, allocated) == at(region(34).entry, 0) {
        step();
        have o3.model == ArenaAllocOutcome::Failure() by close();
        have forall (k: int32) { 0 <= k and k < arena->capacity implies arena->occupied[k] == 0 } by {
            intro() {
                intro() {
                    have 0 <= k;
                    have k < arena->capacity;
                    have arena->occupied[k] == at(statement(18).entry, arena->occupied[k]) by {
                        instantiate(forall (j: int32) { allocated == 0 and 0 <= j and j < arena->capacity implies arena->occupied[j] == at(statement(18).entry, arena->occupied[j]) }, k);
                        close();
                    }
                    have k < at(statement(18).entry, arena->capacity) by {
                        close();
                    }
                    have at(statement(18).entry, arena->occupied[k]) == 0 by {
                        instantiate(forall (j: int32) { 0 <= j and j < at(statement(18).entry, arena->capacity) implies at(statement(18).entry, arena->occupied[j]) == 0 }, k);
                        close();
                    }
                    rewrite(arena->occupied[k], at(statement(18).entry, arena->occupied[k]));
                    rewrite(at(statement(18).entry, arena->occupied[k]), 0);
                    close();
                }
            }
        }
        step(arena_destroy, { st: g3 });
        unfold(o3);
        step();
        close();
        have result == 0 or result == 33 by {
            close();
        }
        close();
        close();
        close();
        close();
    } else {
        step();
        step();
        have allocated == 1 by {
            cases {
                allocated == 0 => {
                    close();
                }
                allocated == 1 => {
                    close();
                }
            }
        }
        have o3.model == ArenaAllocOutcome::Success(combined->start, combined->end) by close();
        have 0 <= combined->start by close();
        have combined->start < combined->end by close();
        have combined->end <= arena->capacity by close();
        have arena->capacity <= 536870911 by {
            close();
        }
        have combined->start < 536870911 by {
            deduce( at(region(38).entry, combined->end) <= at(region(38).entry,
                    arena->capacity), at(region(38).entry, arena->capacity) <= at(region(38).entry, 536870911), at(region(38).entry, combined->start) < at(region(38).entry,
                    combined->end) );
        }
        have g3.live == 1 by {
            close();
        }
        let { allocated: r3 } = unfold(o3);
        have r3.start == at(statement(20).entry, combined->start) by {
            close();
        }
        have r3.end == at(statement(20).entry, combined->end) by {
            close();
        }
        have forall (k: int32) { 0 <= k and k < arena->capacity and (k < at(statement(20).entry, combined->start) or at(statement(20).entry, combined->end) <= k) implies arena->occupied[k] == 0 } by {
            intro() {
                intro() {
                    have 0 <= k;
                    have k < arena->capacity;
                    have k < at(statement(20).entry, combined->start) or at(statement(20).entry, combined->end) <= k;
                    have k < at(statement(18).entry, arena->capacity) by {
                        close();
                    }
                    have at(statement(18).entry, arena->occupied[k]) == 0 by {
                        instantiate(forall (j: int32) { 0 <= j and j < at(statement(18).entry, arena->capacity) implies at(statement(18).entry, arena->occupied[j]) == 0 }, k);
                        close();
                    }
                    cases {
                        k < at(statement(20).entry, combined->start) => {
                            have k < combined->start by {
                                close();
                            }
                            have arena->occupied[k] == at(statement(18).entry, arena->occupied[k]) by {
                                instantiate(forall (j: int32) { allocated == 1 and 0 <= j and j < combined->start implies arena->occupied[j] == at(statement(18).entry, arena->occupied[j]) }, k);
                                close();
                            }
                            rewrite(arena->occupied[k], at(statement(18).entry, arena->occupied[k]));
                            rewrite(at(statement(18).entry, arena->occupied[k]), 0);
                            close();
                        }
                        at(statement(20).entry, combined->end) <= k => {
                            have combined->end <= k by {
                                close();
                            }
                            have arena->occupied[k] == at(statement(18).entry, arena->occupied[k]) by {
                                instantiate(forall (j: int32) { allocated == 1 and combined->end <= j and j < arena->capacity implies arena->occupied[j] == at(statement(18).entry, arena->occupied[j]) }, k);
                                close();
                            }
                            rewrite(arena->occupied[k], at(statement(18).entry, arena->occupied[k]));
                            rewrite(at(statement(18).entry, arena->occupied[k]), 0);
                            close();
                        }
                    }
                }
            }
        }
        have combined->arena == arena by close();
        have g3.capacity == arena->capacity by {
            close();
        }
        have 0 <= r3.start by {
            close();
        }
        have r3.start < 536870911 by {
            close();
        }
        have r3.start < 2147483643 by {
            deduce(at(region(38).entry, combined->start) < at(region(38).entry, 536870911));
        }
        have r3.start <= 2147483643 by {
            deduce( (at(region(38).entry, combined->start) as int32) < (at(region(38).entry,
                    536870911) as int32) );
        }
        have defined((r3.start + 4)) by {
            have (to_integer(r3.start) + to_integer(4)) >= -2147483648 by {
                deduce(0 <= to_integer(r3.start));
            }
            have (to_integer(r3.start) + to_integer(4)) <= 2147483647 by {
                deduce(to_integer(r3.start) < 536870911);
            }
            close();
        }
        have at(statement(20).entry, combined->start) == r3.start by {
            close();
        }
        have to_integer((at(statement(20).entry, combined->start) + 4)) == (to_integer(at(statement(20).entry, combined->start)) + 4) by {
            have -2147483648 <= (to_integer(at(statement(20).entry, combined->start)) + 4) by {
                close();
            }
            have (to_integer(at(statement(20).entry, combined->start)) + 4) <= 2147483647 by {
                close();
            }
            have to_integer((at(statement(20).entry, combined->start) + 4)) == (to_integer(at(statement(20).entry, combined->start)) + 4) by {
                deduce(-2147483648 <= (to_integer(at(statement(20).entry, combined->start)) + 4), (to_integer(at(statement(20).entry, combined->start)) + 4) <= 2147483647);
            }
            close();
        }
        have to_integer(at(statement(20).entry, combined->end)) == to_integer((at(statement(20).entry, combined->start) + 4)) by {
            rewrite(to_integer((at(statement(20).entry, combined->start) + 4)), (to_integer(at(statement(20).entry, combined->start)) + 4));
            have to_integer(at(statement(20).entry, combined->end)) == (to_integer(at(statement(20).entry, combined->start)) + 4); close();
        }
        have to_integer(at(statement(20).entry, combined->end)) == (to_integer(at(statement(20).entry, combined->start)) + 4) by {
            rewrite(to_integer(at(statement(20).entry, combined->end)), to_integer((at(statement(20).entry, combined->start) + 4))); close();
        }
        have to_integer(r3.end) == (to_integer(r3.start) + 4) by {
            rewrite(r3.start, at(statement(20).entry, combined->start));
            rewrite(r3.end, at(statement(20).entry, combined->end));
            close();
        }
        have r3.end <= g3.capacity by {
            close();
        }
        have r3.start <= 2147483644 by {
            deduce( (at(region(38).entry, combined->start) as int32) < (at(region(38).entry,
                    536870911) as int32) );
        }
        have defined((r3.start + 3)) by {
            have (to_integer(r3.start) + to_integer(3)) >= -2147483648 by {
                deduce(0 <= to_integer(r3.start));
            }
            have (to_integer(r3.start) + to_integer(3)) <= 2147483647 by {
                deduce( (let integer_value: Integer = to_integer((combined->start as int32))
                        + 4; integer_value) <= 2147483647 );
            }
            close();
        }
        have (to_integer(r3.start) + 3) < to_integer(r3.end) by {
            rewrite(to_integer(at(statement(20).entry, combined->end)), (to_integer(at(statement(20).entry, combined->start)) + 4));
            close();
        }
        have value == 33 by {
            close();
        }
        step(arena_write, { r: r3, st: g3 });
        have r3.start == at(statement(20).entry, r3.start) by {
            close();
        }
        have defined((r3.start + 3)) by {
            close();
        }
        have combined->arena->data[(r3.start + 3)] == value by {
            close();
        }
        have combined->arena == arena by {
            close();
        }
        have combined->arena->capacity == at(statement(20).entry, combined->arena->capacity) by {
            close();
        }
        have arena->capacity == combined->arena->capacity by {
            close();
        }
        have at(statement(20).entry, combined->arena->capacity) == at(statement(20).entry, arena->capacity) by {
            close();
        }
        have arena->capacity == at(statement(20).entry, arena->capacity) by {
            close();
        }
        have g3.capacity == at(statement(20).entry, g3.capacity) by {
            close();
        }
        have g3.capacity == arena->capacity by {
            close();
        }
        have forall (k: int32) { 0 <= k and k < arena->capacity and (k < at(statement(20).entry, combined->start) or at(statement(20).entry, combined->end) <= k) implies arena->occupied[k] == 0 } by {
            intro() {
                intro() {
                    have 0 <= k;
                    have k < arena->capacity;
                    have k < at(statement(20).entry, combined->start) or at(statement(20).entry, combined->end) <= k;
                    have k < combined->arena->capacity by {
                        close();
                    }
                    have combined->arena->occupied[k] == at(statement(20).entry, combined->arena->occupied[k]) by {
                        instantiate(forall (j: int32) { 0 <= j and j < combined->arena->capacity implies combined->arena->occupied[j] == at(statement(20).entry, combined->arena->occupied[j]) }, k);
                        close();
                    }
                    have at(statement(20).entry, combined->arena->occupied[k]) == at(statement(20).entry, arena->occupied[k]) by {
                        close();
                    }
                    have k < at(statement(20).entry, arena->capacity) by {
                        close();
                    }
                    have at(statement(20).entry, arena->occupied[k]) == 0 by {
                        instantiate(forall (j: int32) { 0 <= j and j < at(statement(20).entry, arena->capacity) and (j < at(statement(20).entry, combined->start) or at(statement(20).entry, combined->end) <= j) implies at(statement(20).entry, arena->occupied[j]) == 0 }, k);
                        close();
                    }
                    rewrite(arena, combined->arena);
                    rewrite(combined->arena->occupied[k], at(statement(20).entry, combined->arena->occupied[k]));
                    rewrite(at(statement(20).entry, combined->arena->occupied[k]), at(statement(20).entry, arena->occupied[k]));
                    rewrite(at(statement(20).entry, arena->occupied[k]), 0);
                    close();
                }
            }
        }
        have g3.live == at(statement(20).entry, g3.live) by {
            close();
        }
        have g3.live == 1 by {
            close();
        }
        have r3.start == at(statement(20).entry, r3.start) by {
            close();
        }
        have r3.end == at(statement(20).entry, r3.end) by {
            close();
        }
        have r3.start == at(statement(20).entry, combined->start) by {
            close();
        }
        have r3.end == at(statement(20).entry, combined->end) by {
            close();
        }
        have r3.end <= g3.capacity by {
            have r3.end <= at(statement(20).entry, g3.capacity) by {
                close();
            }
            rewrite(g3.capacity, at(statement(20).entry, g3.capacity));
            close();
        }
        have defined((r3.start + 3)) by {
            close();
        }
        have (to_integer(r3.start) + 3) < to_integer(r3.end) by {
            close();
        }
        have combined->arena->data[(r3.start + 3)] == 33 by {
            close();
        }
        step(arena_read, { r: r3, st: g3 });
        step();
        have value == at(statement(21).entry, combined->arena->data[(r3.start + 3)]) by {
            close();
        }
        have value == 33 by {
            close();
        }
        have combined->arena == arena by {
            close();
        }
        have combined->arena->capacity == at(statement(21).entry, combined->arena->capacity) by {
            close();
        }
        have arena->capacity == combined->arena->capacity by {
            close();
        }
        have at(statement(21).entry, combined->arena->capacity) == at(statement(21).entry, arena->capacity) by {
            close();
        }
        have arena->capacity == at(statement(21).entry, arena->capacity) by {
            close();
        }
        have g3.capacity == at(statement(21).entry, g3.capacity) by {
            close();
        }
        have g3.capacity == arena->capacity by {
            close();
        }
        have forall (k: int32) { 0 <= k and k < arena->capacity and (k < at(statement(20).entry, combined->start) or at(statement(20).entry, combined->end) <= k) implies combined->arena->occupied[k] == 0 } by {
            intro() {
                intro() {
                    have 0 <= k;
                    have k < arena->capacity;
                    have k < at(statement(20).entry, combined->start) or at(statement(20).entry, combined->end) <= k;
                    have k < combined->arena->capacity by {
                        close();
                    }
                    have combined->arena->occupied[k] == at(statement(21).entry, combined->arena->occupied[k]) by {
                        instantiate(forall (j: int32) { 0 <= j and j < combined->arena->capacity implies combined->arena->occupied[j] == at(statement(21).entry, combined->arena->occupied[j]) }, k);
                        close();
                    }
                    have at(statement(21).entry, combined->arena->occupied[k]) == at(statement(21).entry, arena->occupied[k]) by {
                        close();
                    }
                    have k < at(statement(21).entry, arena->capacity) by {
                        close();
                    }
                    have at(statement(21).entry, arena->occupied[k]) == 0 by {
                        instantiate(forall (j: int32) { 0 <= j and j < at(statement(21).entry, arena->capacity) and (j < at(statement(20).entry, combined->start) or at(statement(20).entry, combined->end) <= j) implies at(statement(21).entry, arena->occupied[j]) == 0 }, k);
                        close();
                    }
                    rewrite(combined->arena->occupied[k], at(statement(21).entry, combined->arena->occupied[k]));
                    rewrite(at(statement(21).entry, combined->arena->occupied[k]), at(statement(21).entry, arena->occupied[k]));
                    rewrite(at(statement(21).entry, arena->occupied[k]), 0);
                    close();
                }
            }
        }
        have g3.live == 1 by {
            close();
        }
        have 1 <= g3.live by {
            close();
        }
        have r3.start == at(statement(20).entry, combined->start) by {
            close();
        }
        have r3.end == at(statement(20).entry, combined->end) by {
            close();
        }
        have r3.end <= g3.capacity by {
            have r3.end == at(statement(21).entry, r3.end) by {
                close();
            }
            have r3.end <= at(statement(21).entry, g3.capacity) by {
                close();
            }
            rewrite(g3.capacity, at(statement(21).entry, g3.capacity));
            close();
        }
        let { after: g4 } = step(arena_free, { r: r3, st: g3 });
        have combined->arena == arena by {
            close();
        }
        have combined->arena->capacity == at(statement(22).entry, combined->arena->capacity) by {
            close();
        }
        have arena->capacity == combined->arena->capacity by {
            close();
        }
        have at(statement(22).entry, combined->arena->capacity) == at(statement(22).entry, arena->capacity) by {
            close();
        }
        have arena->capacity == at(statement(22).entry, arena->capacity) by {
            close();
        }
        have combined->start == at(statement(20).entry, combined->start) by {
            close();
        }
        have combined->end == at(statement(20).entry, combined->end) by {
            close();
        }
        have forall (k: int32) { 0 <= k and k < arena->capacity implies arena->occupied[k] == 0 } by {
            intro() {
                intro() {
                    have 0 <= k;
                    have k < arena->capacity;
                    have k < combined->start implies arena->occupied[k] == 0 by {
                        intro() {
                            have combined->arena->occupied[k] == at(statement(22).entry, combined->arena->occupied[k]) by {
                                instantiate(forall (j: int32) { 0 <= j and j < combined->start implies combined->arena->occupied[j] == at(statement(22).entry, combined->arena->occupied[j]) }, k);
                                close();
                            }
                            have k < at(statement(22).entry, arena->capacity) by {
                                rewrite(at(statement(22).entry, arena->capacity), arena->capacity);
                                close();
                            }
                            have k < at(statement(20).entry, combined->start) by {
                                rewrite(at(statement(20).entry, combined->start), combined->start);
                                close();
                            }
                            have k < at(statement(20).entry, combined->start) or at(statement(20).entry, combined->end) <= k by {
                                close();
                            }
                            have at(statement(22).entry, combined->arena->occupied[k]) == 0 by {
                                instantiate(at(statement(22).entry, forall (j: int32) { 0 <= j and j < arena->capacity and (j < at(statement(20).entry, combined->start) or at(statement(20).entry, combined->end) <= j) implies combined->arena->occupied[j] == 0 }), k);
                                close();
                            }
                            rewrite(arena, combined->arena);
                            rewrite(combined->arena->occupied[k], at(statement(22).entry, combined->arena->occupied[k]));
                            rewrite(at(statement(22).entry, combined->arena->occupied[k]), 0);
                            close();
                        }
                    }
                    have combined->start <= k and k < combined->end implies arena->occupied[k] == 0 by {
                        intro() {
                            have combined->start <= k;
                            have k < combined->end;
                            have arena->occupied[k] == 0 by {
                                instantiate(forall (j: int32) { combined->start <= j and j < combined->end implies combined->arena->occupied[j] == 0 }, k);
                                rewrite(arena, combined->arena);
                                close();
                            }
                            close();
                        }
                    }
                    have combined->end <= k implies arena->occupied[k] == 0 by {
                        intro() {
                            have k < combined->arena->capacity by {
                                rewrite(combined->arena->capacity, arena->capacity);
                                close();
                            }
                            have combined->arena->occupied[k] == at(statement(22).entry, combined->arena->occupied[k]) by {
                                instantiate(forall (j: int32) { combined->end <= j and j < combined->arena->capacity implies combined->arena->occupied[j] == at(statement(22).entry, combined->arena->occupied[j]) }, k);
                                close();
                            }
                            have k < at(statement(22).entry, arena->capacity) by {
                                rewrite(at(statement(22).entry, arena->capacity), arena->capacity);
                                close();
                            }
                            have at(statement(20).entry, combined->end) <= k by {
                                rewrite(at(statement(20).entry, combined->end), combined->end);
                                close();
                            }
                            have k < at(statement(20).entry, combined->start) or at(statement(20).entry, combined->end) <= k by {
                                close();
                            }
                            have at(statement(22).entry, combined->arena->occupied[k]) == 0 by {
                                instantiate(at(statement(22).entry, forall (j: int32) { 0 <= j and j < arena->capacity and (j < at(statement(20).entry, combined->start) or at(statement(20).entry, combined->end) <= j) implies combined->arena->occupied[j] == 0 }), k);
                                close();
                            }
                            rewrite(arena, combined->arena);
                            rewrite(combined->arena->occupied[k], at(statement(22).entry, combined->arena->occupied[k]));
                            rewrite(at(statement(22).entry, combined->arena->occupied[k]), 0);
                            close();
                        }
                    }
                    if k < combined->start {
                        have k < combined->start by {
                            close();
                        }
                        have arena->occupied[k] == 0; close();
                    } else {
                        have combined->start <= k by {
                            close();
                        }
                        if k < combined->end {
                            have combined->start <= k and k < combined->end by {
                                close();
                            }
                            have arena->occupied[k] == 0; close();
                        } else {
                            have combined->end <= k by {
                                close();
                            }
                            have arena->occupied[k] == 0; close();
                        }
                    }
                }
            }
        }
        step(arena_destroy, { st: g4 });
        step();
        close();
        have result == 0 or result == 33 by {
            close();
        }
        close();
        close();
        close();
        close();
    }
}

verifying "arena_reuse.c";

int32 arena_reuse(struct region* middle, struct region* reused) {
    consumes r: arena_region(middle);
    consumes st: arena_state(middle->arena);
    consumes *reused;
    requires r.start == 2;
    requires r.end == 4;
    requires st.capacity == 6;
    requires 1 <= st.live;
    requires forall (k: int32) {
        0 <= k and k < middle->arena->capacity implies middle->arena->occupied[k] == 1
    };
    produces *middle;
    produces after: arena_state(middle->arena);
    produces outcome: arena_alloc_result(reused);

    ensures result == 1 implies 2 <= reused->start and reused->end <= 4;
} by {
    step();
    let { after: after } = step(arena_free, { r: r, st: st });
    have middle->start == 2;
    have middle->end == 4;
    have after.live == old(st.live) - 1;
    have 0 < old(st.live);
    have old(st.live) - 1 < old(st.live);
    have forall (k: int32) {
        0 <= k and k < middle->arena->capacity implies
            (middle->arena->occupied[k] == 0 implies 2 <= k and k < 4)
    } by {
        intro() {
            intro() {
                have 0 <= k;
                have k < middle->arena->capacity;
                intro() {
                    if k < 2 {
                        have k < middle->start;
                        instantiate(forall (j: int32) {
                            0 <= j and j < middle->start implies
                                middle->arena->occupied[j] == old(middle->arena->occupied[j])
                        }, k);
                        have k < old(middle->arena->capacity);
                        instantiate(forall (j: int32) {
                            0 <= j and j < old(middle->arena->capacity) implies
                                old(middle->arena->occupied[j]) == 1
                        }, k);
                        have middle->arena->occupied[k] == 1;
                        have not (middle->arena->occupied[k] == 0);
                        close();
                    } else {
                        if k < 4 {
                            have 2 <= k and k < 4;
                            close();
                        } else {
                            have middle->end <= k;
                            instantiate(forall (j: int32) {
                                middle->end <= j and j < middle->arena->capacity implies
                                    middle->arena->occupied[j] == old(middle->arena->occupied[j])
                            }, k);
                            have k < old(middle->arena->capacity);
                            instantiate(forall (j: int32) {
                                0 <= j and j < old(middle->arena->capacity) implies
                                    old(middle->arena->occupied[j]) == 1
                            }, k);
                            have middle->arena->occupied[k] == 1;
                            have not (middle->arena->occupied[k] == 0);
                        close();
                        }
                    }
                }
            }
        }
    }
    have separate(after, memory(*middle)) by close();
    have separate(memory(*reused), memory(*middle)) by close();
    have separate(after * memory(*reused), memory(*middle)) by {
        apply(separation::separate_star(after, memory(*reused), memory(*middle)));
    }
    let { outcome: outcome } = step(arena_alloc, { st: after });
    step();
    have contains(at(statement(2).entry, after) * memory(*reused), statement(2).call(arena_alloc, 0).footprint) by close();
    have contains(memory(*middle), memory(middle->arena)) by close();
    apply(separation::separate_restrict(at(statement(2).entry, after) * memory(*reused), memory(*middle),
        statement(2).call(arena_alloc, 0).footprint, memory(middle->arena)));
    have at(statement(2).call(arena_alloc, 0).exit, middle->arena) == at(statement(2).call(arena_alloc, 0).entry, middle->arena) by {
        preserve(memory(middle->arena), statement(2).call(arena_alloc, 0));
    }
    have middle->arena->capacity == at(statement(2).entry, middle->arena->capacity);
    have forall (k: int32) {
        allocated == 1 and reused->start <= k and k < reused->end implies 2 <= k and k < 4
    } by {
        intro() {
            intro() {
                have allocated == 1;
                have reused->start <= k;
                have k < reused->end;
                instantiate(forall (j: int32) {
                    allocated == 1 and reused->start <= j and j < reused->end implies
                        at(statement(2).entry, middle->arena->occupied[j]) == 0
                }, k);
                have 0 <= reused->start;
                have 0 <= k;
                have reused->end <= middle->arena->capacity;
                have k < at(statement(2).entry, middle->arena->capacity) by {
                    deduce(
                        k < reused->end,
                        reused->end <= middle->arena->capacity,
                        middle->arena->capacity == at(statement(2).entry, middle->arena->capacity)
                    );
                }
                instantiate(forall (j: int32) {
                    0 <= j and j < at(statement(2).entry, middle->arena->capacity) implies
                        (at(statement(2).entry, middle->arena->occupied[j]) == 0 implies 2 <= j and j < 4)
                }, k);
                close();
            }
        }
    }
    have allocated == 1 implies 2 <= reused->start and reused->end <= 4 by {
        intro() {
            have reused->start < reused->end;
            instantiate(forall (k: int32) {
                allocated == 1 and reused->start <= k and k < reused->end implies 2 <= k and k < 4
            }, reused->start);
            have reused->start <= 4;
            have reused->end <= 4 by {
                if 4 < reused->end {
                    instantiate(forall (k: int32) {
                        allocated == 1 and reused->start <= k and k < reused->end implies
                            2 <= k and k < 4
                    }, 4);
                    have not (4 < 4) by {
                        deduce();
                    }
                    close();
                } else {
                    deduce(
                        not (4 < reused->end)
                    );
                }
            }
            close();
        }
    }
    step();
    close();
}
