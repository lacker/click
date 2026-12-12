import click::integer;

function unmarked(v: int32[], lo: int32, hi: int32) -> Integer {
    (lo..hi).fold(0, |acc, k| { acc + to_integer(if v[k] == 0 { 1 } else { 0 }) })
}

theorem unmarked_nonnegative(v: int32[], lo: int32, n: int32, hi: int32) {
    requires 0 <= lo;
    requires 0 <= hi;
    requires hi <= n;
    requires n <= 1073741823;
    views v[lo..n];
    ensures 0 <= unmarked(v, lo, hi) by {
        let ih = induct(hi);
        if hi <= lo {
            apply(integer_range_fold_empty(unmarked(v, lo, hi)));
            close();
        } else {
            have 0 <= to_integer(hi - 1) by { deduce(0 <= lo, lo < hi); }
            have to_integer(hi - 1) < to_integer(hi) by { deduce(0 <= lo, lo < hi); }
            have to_integer(hi - 1) <= to_integer(n) by { deduce(0 <= lo, lo < hi, hi <= n); }
            apply(ih(hi - 1));
            have to_integer(lo) <= to_integer(hi - 1) by { deduce(0 <= lo, lo < hi); }
            have to_integer(hi - 1) < 2147483647 by { deduce(0 <= lo, lo < hi); }
            apply(integer_range_fold_append(unmarked(v, lo, hi - 1)));
            rewrite(unmarked(v, lo, hi), unmarked(v, lo, hi - 1) + to_integer(if v[(hi - 1)] == 0 { 1 } else { 0 }));
            have 0 <= (if v[hi - 1] == 0 { 1 } else { 0 });
            have to_integer(0) <= to_integer((if v[hi - 1] == 0 { 1 } else { 0 }));
            have 0 <= unmarked(v, lo, hi - 1)
                + to_integer(if v[hi - 1] == 0 { 1 } else { 0 }) by {
                deduce(
                    0 <= unmarked(v, lo, hi - 1),
                    to_integer(0) <= to_integer(if v[hi - 1] == 0 { 1 } else { 0 })
                );
            }
            close();
        }
    }
}

theorem unmarked_frame(
    a: int32[],
    b: int32[],
    lo: int32,
    n: int32,
    m: int32,
    hi: int32
) {
    requires 0 <= lo;
    requires 0 <= hi;
    requires hi <= m;
    requires m <= n;
    requires n <= 1073741823;
    views a[lo..n];
    views b[lo..n];
    requires forall (k: int32) {
        lo <= k and k < m implies a[k] == b[k]
    };
    ensures unmarked(a, lo, hi) == unmarked(b, lo, hi) by {
        let ih = induct(hi);
        if hi <= lo {
            apply(integer_range_fold_empty(unmarked(a, lo, hi)));
            apply(integer_range_fold_empty(unmarked(b, lo, hi)));
            close();
        } else {
            have 0 <= to_integer(hi - 1) by { deduce(0 <= lo, lo < hi); }
            have to_integer(hi - 1) < to_integer(hi) by { deduce(0 <= lo, lo < hi); }
            have to_integer(lo) <= to_integer(hi - 1) by { deduce(0 <= lo, lo < hi); }
            have to_integer(hi - 1) <= to_integer(m) by { deduce(0 <= lo, lo < hi, hi <= m); }
            have to_integer(hi - 1) < to_integer(m) by { deduce(0 <= lo, lo < hi, hi <= m); }
            have to_integer(hi - 1) < 2147483647 by { deduce(0 <= lo, lo < hi); }
            apply(ih(hi - 1));
            have a[hi - 1] == b[hi - 1] by {
                have lo <= (hi - 1) and (hi - 1) < m;
                instantiate(forall (k: int32) {
                    lo <= k and k < m implies a[k] == b[k]
                }, hi - 1);
                close();
            }
            apply(integer_range_fold_append(unmarked(a, lo, hi - 1)));
            rewrite(unmarked(a, lo, hi), unmarked(a, lo, hi - 1) + to_integer(if a[(hi - 1)] == 0 { 1 } else { 0 }));
            apply(integer_range_fold_append(unmarked(b, lo, hi - 1)));
            rewrite(unmarked(b, lo, hi), unmarked(b, lo, hi - 1) + to_integer(if b[(hi - 1)] == 0 { 1 } else { 0 }));
            have to_integer(if a[hi - 1] == 0 { 1 } else { 0 })
                == to_integer(if b[hi - 1] == 0 { 1 } else { 0 }) by {
                deduce(a[hi - 1] == b[hi - 1]);
            }
            have unmarked(a, lo, hi - 1)
                + to_integer(if a[hi - 1] == 0 { 1 } else { 0 })
                == unmarked(b, lo, hi - 1)
                    + to_integer(if b[hi - 1] == 0 { 1 } else { 0 }) by {
                deduce(
                    unmarked(a, lo, hi - 1) == unmarked(b, lo, hi - 1),
                    to_integer(if a[hi - 1] == 0 { 1 } else { 0 })
                        == to_integer(if b[hi - 1] == 0 { 1 } else { 0 })
                );
            }
            close();
        }
    }
}

theorem unmarked_point_update(
    a: int32[],
    b: int32[],
    lo: int32,
    n: int32,
    hi: int32,
    j: int32
) {
    requires 0 <= lo;
    requires 0 <= hi;
    requires hi <= n;
    requires n <= 1073741823;
    views a[lo..n];
    views b[lo..n];
    requires lo <= j;
    requires j < hi;
    requires a[j] == 0;
    requires b[j] != 0;
    requires forall (k: int32) {
        lo <= k and k < j implies a[k] == b[k]
    };
    requires forall (k: int32) {
        j < k and k < n implies a[k] == b[k]
    };
    ensures unmarked(b, lo, hi) == unmarked(a, lo, hi) - 1 by {
        let ih = induct(hi);
        if hi <= lo {
            have j < lo by { deduce(j < hi, hi <= lo); }
            close();
        } else {
            have 0 <= to_integer(hi - 1) by { deduce(0 <= lo, lo < hi); }
            have to_integer(hi - 1) < to_integer(hi) by { deduce(0 <= lo, lo < hi); }
            have to_integer(lo) <= to_integer(hi - 1) by { deduce(0 <= lo, lo < hi); }
            have to_integer(hi - 1) <= to_integer(n) by { deduce(0 <= lo, lo < hi, hi <= n); }
            have to_integer(hi - 1) < to_integer(n) by { deduce(0 <= lo, lo < hi, hi <= n); }
            have to_integer(hi - 1) < 2147483647 by { deduce(0 <= lo, lo < hi); }
            have to_integer(j) <= to_integer(hi - 1) by { deduce(0 <= lo, lo < hi, j < hi); }
            if to_integer(j) == to_integer(hi - 1) {
                have j <= n by { deduce(j < hi, hi <= n); }
                have to_integer(hi - 1) <= to_integer(j) by {
                    deduce(0 <= lo, lo < hi, to_integer(j) == to_integer(hi - 1));
                }
                apply(unmarked_frame(a, b, lo, n, j, hi - 1));
                have a[hi - 1] == 0 by { deduce(a[j] == 0, to_integer(j) == to_integer(hi - 1)); }
                have b[hi - 1] != 0 by { deduce(b[j] != 0, to_integer(j) == to_integer(hi - 1)); }
                apply(integer_range_fold_append(unmarked(a, lo, hi - 1)));
                rewrite(unmarked(a, lo, hi), unmarked(a, lo, hi - 1) + to_integer(if a[(hi - 1)] == 0 { 1 } else { 0 }));
                apply(integer_range_fold_append(unmarked(b, lo, hi - 1)));
                rewrite(unmarked(b, lo, hi), unmarked(b, lo, hi - 1) + to_integer(if b[(hi - 1)] == 0 { 1 } else { 0 }));
                have (if a[hi - 1] == 0 { 1 } else { 0 }) == 1 by {
                    close();
                }
                have (if b[hi - 1] == 0 { 1 } else { 0 }) == 0 by {
                    close();
                }
                have to_integer(if a[hi - 1] == 0 { 1 } else { 0 }) == 1 by {
                    deduce((if a[hi - 1] == 0 { 1 } else { 0 }) == 1);
                }
                have to_integer(if b[hi - 1] == 0 { 1 } else { 0 }) == 0 by {
                    deduce((if b[hi - 1] == 0 { 1 } else { 0 }) == 0);
                }
                have unmarked(b, lo, hi - 1)
                    + to_integer(if b[hi - 1] == 0 { 1 } else { 0 })
                    == unmarked(a, lo, hi - 1)
                        + to_integer(if a[hi - 1] == 0 { 1 } else { 0 }) - 1 by {
                    deduce(
                        unmarked(a, lo, hi - 1) == unmarked(b, lo, hi - 1),
                        to_integer(if a[hi - 1] == 0 { 1 } else { 0 }) == 1,
                        to_integer(if b[hi - 1] == 0 { 1 } else { 0 }) == 0
                    );
                }
                close();
            } else {
                have to_integer(j) < to_integer(hi - 1) by {
                    apply(integer::int32_lt_of_le_of_ne(j, hi - 1));
                    close();
                }
                apply(ih(hi - 1));
                have a[hi - 1] == b[hi - 1] by {
                    have j < (hi - 1) and (hi - 1) < n;
                    instantiate(forall (k: int32) {
                        j < k and k < n implies a[k] == b[k]
                    }, hi - 1);
                    close();
                }
                apply(integer_range_fold_append(unmarked(a, lo, hi - 1)));
                rewrite(unmarked(a, lo, hi), unmarked(a, lo, hi - 1) + to_integer(if a[(hi - 1)] == 0 { 1 } else { 0 }));
                apply(integer_range_fold_append(unmarked(b, lo, hi - 1)));
                rewrite(unmarked(b, lo, hi), unmarked(b, lo, hi - 1) + to_integer(if b[(hi - 1)] == 0 { 1 } else { 0 }));
                have to_integer(if a[hi - 1] == 0 { 1 } else { 0 })
                    == to_integer(if b[hi - 1] == 0 { 1 } else { 0 }) by {
                    deduce(a[hi - 1] == b[hi - 1]);
                }
                have unmarked(b, lo, hi - 1)
                    + to_integer(if b[hi - 1] == 0 { 1 } else { 0 })
                    == unmarked(a, lo, hi - 1)
                        + to_integer(if a[hi - 1] == 0 { 1 } else { 0 }) - 1 by {
                    deduce(
                        unmarked(b, lo, hi - 1) == unmarked(a, lo, hi - 1) - 1,
                        to_integer(if a[hi - 1] == 0 { 1 } else { 0 })
                            == to_integer(if b[hi - 1] == 0 { 1 } else { 0 })
                    );
                }
                close();
            }
        }
    }
}
