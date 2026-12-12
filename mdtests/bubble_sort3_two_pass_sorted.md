# bubble_sort3_two_pass proves sortedness with loop invariants

This checks that a fixed-size two-pass bubble sort over three cells can prove
sortedness from loop VCs and quantified invariants, without bounded execution.

The proof below is a saved expansion of explicit branch arguments and invariant
closure bodies. Each swap preserves untouched cells with explicit separation
and one-store `preserve` steps. The two stored-value equalities name the
respective store exits, and ordinary arithmetic combines the resulting facts.
No written or expanded `transport` is needed; the C and invariants are unchanged.

```c filename=bubble_sort3_two_pass.c
int32 bubble_sort3_two_pass(int32 p[3]) {
    int32 j;
    int32 tmp;
    j = 0;
    while (j < 2) {
        if (p[j + 1] < p[j]) {
            tmp = p[j];
            p[j] = p[j + 1];
            p[j + 1] = tmp;
        }
        j = j + 1;
    }
    j = 0;
    while (j < 1) {
        if (p[j + 1] < p[j]) {
            tmp = p[j];
            p[j] = p[j + 1];
            p[j + 1] = tmp;
        }
        j = j + 1;
    }
    return 0;
}
```

```click
verifying "bubble_sort3_two_pass.c";

theorem read_same_int32_cell(base: int32*, alias: int32*) {
    requires base == alias;
    requires viewable(memory(*base));
    ensures *alias == *base by {
        rewrite(alias, base);
        close();
    }
}

predicate sorted(p: int32[], n: int32) {
    sorted_range(p, 0, n)
}

predicate sorted_range(p: int32[], lo: int32, hi: int32) {
    forall (i: int32) {
        forall (j: int32) {
            0 <= i and 0 <= j and lo <= i and i < j and j < hi implies p[i] <= p[j]
        }
    }
}

predicate all_le_range(p: int32[], lo: int32, hi: int32, x: int32) {
    forall (k: int32) {
        0 <= k and lo <= k and k < hi implies p[k] <= x
    }
}

int32 bubble_sort3_two_pass(int32 p[3]) {
    requires viewable(p[0..3]);
    consumes p[0..3];
    ensures sorted: sorted(p, 3);
} by {
    step();
    step();
    step();
    loop {
        decreases (2 - j);
        invariant j >= 0 and j <= 2;
        invariant forall (k: int32) { 0 <= k and 0 <= k and k < j implies p[k] <= p[j] };
        initialize by {
            have j >= 0 and j <= 2 by {
                all {
                    j >= 0 => {
                        close();
                    }
                    j <= 2 => {
                        close();
                    }
                }
            }
            have forall (k: int32) { 0 <= k and 0 <= k and k < j implies p[k] <= p[j] } by {
                enumerate();
            }
        }
        maintain by {
            if p[(j + 1)] < p[j] {
                step();
                step();
                step();
                step();
                step();
                have forall (k: int32) { 0 <= k and 0 <= k and k < j implies p[k] <= p[j] } by {
                    intro() {
                        intro() {
                            if k < (j - 1) {
                                have k < at(region(4).entry, j);
                                instantiate(forall (prefix_index: int32) { at(region(6).entry, 0) <= at(region(6).entry, prefix_index) and at(region(6).entry, 0) <= at(region(6).entry, prefix_index) and at(region(6).entry, prefix_index) < at(region(6).entry, j) implies at(region(6).entry, p[prefix_index]) <= at(region(6).entry, tmp) }, k);
                                have at(region(4).entry, j) != k by { close(); }
                                have at(region(4).entry, separate(memory(p[j]), memory(p[k]))) by {
                                    apply(click::separation::separate_elements(p, at(region(4).entry, j), k));
                                }
                                have separate(statement(3).statement(0).statement(1).footprint, memory(p[k])) by {
                                    deduce(at(region(4).entry, separate(memory(p[j]), memory(p[k]))));
                                }
                                have at(statement(3).statement(0).statement(1).exit, p[k]) == at(statement(3).statement(0).statement(1).entry, p[k]) by {
                                    preserve(memory(p[k]), statement(3).statement(0).statement(1));
                                }
                                have j != k by { close(); }
                                have separate(memory(p[j]), memory(p[k])) by {
                                    apply(click::separation::separate_elements(p, j, k));
                                }
                                have separate(statement(3).statement(0).statement(2).footprint, memory(p[k])) by {
                                    deduce(separate(memory(p[j]), memory(p[k])));
                                }
                                have at(statement(3).statement(0).statement(2).exit, p[k]) == at(statement(3).statement(0).statement(2).entry, p[k]) by {
                                    preserve(memory(p[k]), statement(3).statement(0).statement(2));
                                }
                                close();
                            } else {
                                have k == (j - 1);
                                have to_integer(k) == to_integer(at(region(4).entry, j));
                                have j != k by { close(); }
                                have separate(memory(p[j]), memory(p[k])) by {
                                    apply(click::separation::separate_elements(p, j, k));
                                }
                                have separate(statement(3).statement(0).statement(2).footprint, memory(p[k])) by {
                                    deduce(separate(memory(p[j]), memory(p[k])));
                                }
                                have at(statement(3).statement(0).statement(2).exit, p[k]) == at(statement(3).statement(0).statement(2).entry, p[k]) by {
                                    preserve(memory(p[k]), statement(3).statement(0).statement(2));
                                }

                                have at(statement(3).statement(0).statement(1).exit, p[k])
                                    == at(statement(3).statement(0).statement(1).entry, p[j + 1]) by {
                                    rewrite(k, at(region(4).entry, j));
                                    close();
                                }
                                have p[k] == at(statement(3).statement(0).statement(1).entry, p[j + 1]) by {
                                    deduce(
                                        at(statement(3).statement(0).statement(1).exit, p[k]) == at(statement(3).statement(0).statement(1).entry, p[j + 1]),
                                        at(statement(3).statement(0).statement(2).exit, p[k]) == at(statement(3).statement(0).statement(2).entry, p[k])
                                    );
                                }
                                have p[j] == at(region(7).entry, tmp) by { close(); }
                                deduce(
                                    k == at(region(4).entry, j),
                                    p[k] == at(statement(3).statement(0).statement(1).entry, p[j + 1]),
                                    p[j] == at(region(7).entry, tmp),
                                    at(statement(3).statement(0).entry, p[j + 1]) < at(statement(3).statement(0).entry, p[j])
                                );
                            }
                        }
                    }
                }
            } else {
                step();
                step();
                step();
                have forall (k: int32) { 0 <= k and 0 <= k and k < j implies p[k] <= p[j] } by {
                    intro() {
                        intro() {
                            if k < (j - 1) {
                                have k < at(region(4).entry, j);
                                instantiate(forall (prefix_index: int32) { at(region(9).entry, 0) <= at(region(9).entry, prefix_index) and at(region(9).entry, 0) <= at(region(9).entry, prefix_index) and at(region(9).entry, prefix_index) < at(region(9).entry, j) implies at(region(9).entry, p[prefix_index]) <= at(region(9).entry, p[j]) }, k);
                                have p[k] <= p[j] by {
                                    have j == at(region(9).entry, j + 1);
                                    rewrite(j, at(region(9).entry, j + 1));
                                    have at(region(9).entry, p[j]) <= at(region(9).entry, p[j + 1]);
                                    close();
                                }
                                close();
                            } else {
                                have k == (j - 1);
                                have to_integer(k) == to_integer(at(region(4).entry, j));
                                rewrite(k, at(region(4).entry, j));
                                have at(region(9).entry, p[(j + 1)]) >= at(region(9).entry, p[j]);
                                deduce(
                                    at(region(9).entry, p[(j + 1)]) >= at(region(9).entry, p[j])
                                );
                            }
                        }
                    }
                }
            }
        }
    }
    have j == 2 by close();
    have p[j] == p[2] by { rewrite(j, 2); close(); }
    step();
    loop {
        decreases (1 - j);
        invariant j >= 0 and j <= 1;
        invariant forall (k: int32) { 0 <= k and 0 <= k and k < 2 implies p[k] <= p[2] };
        invariant forall (k: int32) { 0 <= k and 0 <= k and k < j implies p[k] <= p[j] };
        initialize by {
            have j >= 0 and j <= 1 by {
                all {
                    j >= 0 => {
                        close();
                    }
                    j <= 1 => {
                        close();
                    }
                }
            }
            have forall (k: int32) { 0 <= k and 0 <= k and k < 2 implies p[k] <= p[2] } by {
                intro() {
                    intro() {
                        have at(statement(4).entry, k < j) by close();
                        instantiate(at(statement(4).entry, forall (m: int32) {
                            0 <= m and 0 <= m and m < j implies p[m] <= p[j]
                        }), k);
                        have separate(memory(j), memory(p[k])) by close();
                        have separate(statement(4).footprint, memory(p[k])) by {
                            deduce(separate(memory(j), memory(p[k])));
                        }
                        have p[k] == at(statement(4).entry, p[k]) by {
                            preserve(memory(p[k]), statement(4));
                        }
                        have separate(memory(j), memory(p[2])) by close();
                        have separate(statement(4).footprint, memory(p[2])) by {
                            deduce(separate(memory(j), memory(p[2])));
                        }
                        have p[2] == at(statement(4).entry, p[2]) by {
                            preserve(memory(p[2]), statement(4));
                        }
                        rewrite(p[k], at(statement(4).entry, p[k]));
                        rewrite(p[2], at(statement(4).entry, p[2]));
                        rewrite(at(statement(4).entry, p[2]), at(statement(4).entry, p[j]));
                        close();
                    }
                }
            }
            have forall (k: int32) { 0 <= k and 0 <= k and k < j implies p[k] <= p[j] } by {
                enumerate();
            }
        }
        maintain by {
            if p[(j + 1)] < p[j] {
                have j == 0 by {
                    have j <= 0;
                    deduce(
                        j <= 0,
                        j >= 0
                    );
                }
                have p[0] <= p[2] by {
                    instantiate(forall (k: int32) { 0 <= k and 0 <= k and k < 2 implies p[k] <= p[2] }, 0);
                    close();
                }
                have p[1] <= p[2] by {
                    instantiate(forall (k: int32) { 0 <= k and 0 <= k and k < 2 implies p[k] <= p[2] }, 1);
                    close();
                }
                let before_swap = statement(5).statement(0).entry;
                step();
                step();
                have j == 0;
                have p + j == p by { rewrite(j, 0); close(); }
                have viewable(p[0..3]) by { observe(p[0..3]); }
                apply(click::separation::contains_element(p, 0, 3, 0));
                apply(click::separation::viewable_restrict(memory(p[0..3]), memory(p[0])));
                have p[j] == p[0] by {
                    apply(read_same_int32_cell(p, p + j));
                    close();
                }
                step();
                step();
                step();
                have at(before_swap, j) != 2 by { close(); }
                have at(before_swap, separate(memory(p[j]), memory(p[2]))) by {
                    apply(click::separation::separate_elements(p, at(before_swap, j), 2));
                }
                have separate(statement(5).statement(0).statement(1).footprint, memory(p[2])) by {
                    deduce(at(before_swap, separate(memory(p[j]), memory(p[2]))));
                }
                have at(statement(5).statement(0).statement(1).exit, p[2]) == at(statement(5).statement(0).statement(1).entry, p[2]) by {
                    preserve(memory(p[2]), statement(5).statement(0).statement(1));
                }
                have j != 2 by { close(); }
                have separate(memory(p[j]), memory(p[2])) by {
                    apply(click::separation::separate_elements(p, j, 2));
                }
                have separate(statement(5).statement(0).statement(2).footprint, memory(p[2])) by {
                    deduce(separate(memory(p[j]), memory(p[2])));
                }
                have at(statement(5).statement(0).statement(2).exit, p[2]) == at(statement(5).statement(0).statement(2).entry, p[2]) by {
                    preserve(memory(p[2]), statement(5).statement(0).statement(2));
                }
                have j != 0 by { close(); }
                have separate(memory(p[j]), memory(p[0])) by {
                    apply(click::separation::separate_elements(p, j, 0));
                }
                have separate(statement(5).statement(0).statement(2).footprint, memory(p[0])) by {
                    deduce(separate(memory(p[j]), memory(p[0])));
                }
                have at(statement(5).statement(0).statement(2).exit, p[0]) == at(statement(5).statement(0).statement(2).entry, p[0]) by {
                    preserve(memory(p[0]), statement(5).statement(0).statement(2));
                }
                have at(statement(5).statement(0).statement(1).exit, p[j]) == at(before_swap, p[j + 1]);
                have at(statement(5).statement(0).statement(1).exit, p[j]) == at(statement(5).statement(0).statement(1).exit, p[0]);
                have at(before_swap, j + 1) == 1;
                have at(before_swap, p[j + 1]) == at(before_swap, p[1]) by {
                    rewrite(at(before_swap, j + 1), 1);
                    close();
                }
                have p[0] == at(before_swap, p[1]);
                have at(statement(5).statement(0).statement(2).exit, p[j + 1]) == at(before_swap, p[j]);
                have at(statement(5).statement(0).statement(2).exit, j + 1) == 1;
                have at(statement(5).statement(0).statement(2).exit, p[j + 1]) == at(statement(5).statement(0).statement(2).exit, p[1]) by {
                    rewrite(at(statement(5).statement(0).statement(2).exit, j + 1), 1);
                    close();
                }
                have at(before_swap, p[j]) == at(before_swap, p[0]) by {
                    rewrite(at(before_swap, j), 0);
                    close();
                }
                have p[1] == at(before_swap, p[0]);
                have p[2] == at(before_swap, p[2]) by { close(); }
                have p[0] <= p[2] by {
                    rewrite(p[0], at(before_swap, p[1]));
                    rewrite(p[2], at(before_swap, p[2]));
                    close();
                }
                have p[1] <= p[2] by {
                    rewrite(p[1], at(before_swap, p[0]));
                    rewrite(p[2], at(before_swap, p[2]));
                    close();
                }
                have forall (k: int32) { 0 <= k and 0 <= k and k < 2 implies p[k] <= p[2] } by {
                    enumerate();
                }
                have j == 1 by {
                    rewrite(at(region(17).entry, j), at(region(17).entry, 0));
                    close();
                }
                have p[0] < p[1] by { close(); }
                have p[0] <= p[1] by {
                    apply(click::integer::int32_le_of_lt(p[0], p[1]));
                }
                have forall (k: int32) { 0 <= k and 0 <= k and k < j implies p[k] <= p[j] } by {
                    intro() {
                        intro() {
                            have k == 0 by close();
                            have p[j] == p[1] by { rewrite(j, 1); close(); }
                            rewrite(k, 0);
                            rewrite(p[j], p[1]);
                            close();
                        }
                    }
                }
            } else {
                have j == 0 by {
                    have j <= 0;
                    deduce(
                        j <= 0,
                        j >= 0
                    );
                }
                have p[0] <= p[2] by {
                    instantiate(forall (k: int32) { 0 <= k and 0 <= k and k < 2 implies p[k] <= p[2] }, 0);
                    close();
                }
                have p[1] <= p[2] by {
                    instantiate(forall (k: int32) { 0 <= k and 0 <= k and k < 2 implies p[k] <= p[2] }, 1);
                    close();
                }
                step();
                step();
                step();
                have j == 1 by {
                    rewrite(at(region(17).entry, j), at(region(17).entry, 0));
                    close();
                }
                have not p[1] < p[0] by { close(); }
                have p[0] <= p[1] by {
                    have p[0] <= p[1] by {
                        deduce(
                            not p[1] < p[0]
                        );
                    }
                    have p[0] <= p[1] by {
                        deduce(
                            not at(region(18).entry, p[1]) < at(region(18).entry, p[0])
                        );
                    }
                    deduce(
                        at(region(18).entry, p[1]) >= at(region(18).entry, p[0])
                    );
                }
                have forall (k: int32) { 0 <= k and 0 <= k and k < j implies p[k] <= p[j] } by {
                    intro() {
                        intro() {
                            have k == 0 by close();
                            have p[j] == p[1] by { rewrite(j, 1); close(); }
                            rewrite(k, 0);
                            rewrite(p[j], p[1]);
                            close();
                        }
                    }
                }
            }
        }
    }
    have j == 1 by close();
    have p[j] == p[1] by { rewrite(j, 1); close(); }
    have p[0] <= p[1] by {
        have 0 < j by close();
        instantiate(forall (k: int32) { 0 <= k and 0 <= k and k < j implies p[k] <= p[j] }, 0);
        rewrite(p[1], p[j]);
        close();
    }
    have p[1] <= p[2] by {
        instantiate(forall (k: int32) { 0 <= k and 0 <= k and k < 2 implies p[k] <= p[2] }, 1);
        close();
    }
    have p[0] <= p[2] by {
        instantiate(forall (k: int32) { 0 <= k and 0 <= k and k < 2 implies p[k] <= p[2] }, 0);
        close();
    }
    step_until(function.exit);
    have sorted(p, 3) by {
        reveal(sorted(p, 3));
        reveal(sorted_range(p, 0, 3));
        have forall (i: int32) {
            forall (j: int32) {
                0 <= i and 0 <= j and 0 <= i and i < j and j < 3 implies p[i] <= p[j]
            }
        } by {
            enumerate();
        }
        close();
    }
    close();
}
```

```expect
pass
```
