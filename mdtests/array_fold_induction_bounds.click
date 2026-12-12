import click::integer;

// Scalar bounds for a nonempty int32 array fold and its induction prefix.
theorem array_fold_induction_bounds(lo: int32, hi: int32) {
    requires 0 <= lo;
    requires lo < hi;
    requires hi <= 1073741823;
    ensures 0 <= to_integer(hi - 1) and
            to_integer(hi - 1) < to_integer(hi) and
            to_integer(lo) <= to_integer(hi - 1) and
            0 <= to_integer(hi - lo) and
            to_integer(hi - 1) <= 1073741823 and
            to_integer(hi - lo) <= 1073741823 and
            0 <= to_integer(hi - 1 - lo) and
            to_integer(hi - 1 - lo) <= 1073741823 and
            to_integer(hi - 1) < 2147483647 by {
        have 1 <= hi by { deduce(0 <= lo, lo < hi); }
        have lo <= hi by { deduce(lo < hi); }
        have defined(hi - 1) by {
            apply(integer::int32_sub_defined_of_nonneg_of_le(hi, 1));
        }
        have defined(hi - lo) by {
            apply(integer::int32_sub_defined_of_nonneg_of_le(hi, lo));
        }
        have to_integer(hi - 1) == to_integer(hi) - 1 by {
            apply(integer::int32_subtract_to_integer(hi, 1));
        }
        have to_integer(hi - lo) == to_integer(hi) - to_integer(lo) by {
            apply(integer::int32_subtract_to_integer(hi, lo));
        }
        have to_integer(lo) <= to_integer(hi - 1) by {
            rewrite(to_integer(hi - 1), to_integer(hi) - 1);
            deduce(lo < hi);
        }
        have -2147483648 <= to_integer(hi - 1) - to_integer(lo) by {
            deduce(defined(hi - 1), to_integer(lo) <= to_integer(hi - 1));
        }
        have to_integer(hi - 1) - to_integer(lo) <= 2147483647 by {
            rewrite(to_integer(hi - 1), to_integer(hi) - 1);
            deduce(0 <= lo, hi <= 1073741823);
        }
        have defined(hi - 1 - lo) by { close(); }
        have to_integer(hi - 1 - lo) == to_integer(hi - 1) - to_integer(lo) by {
            apply(integer::int32_subtract_to_integer(hi - 1, lo));
        }
        have 0 <= to_integer(hi - 1) by {
            rewrite(to_integer(hi - 1), to_integer(hi) - 1);
            deduce(1 <= hi);
        }
        have to_integer(hi - 1) < to_integer(hi) by {
            rewrite(to_integer(hi - 1), to_integer(hi) - 1);
            close();
        }
        have 0 <= to_integer(hi - lo) by {
            rewrite(to_integer(hi - lo), to_integer(hi) - to_integer(lo));
            deduce(lo <= hi);
        }
        have to_integer(hi - 1) <= 1073741823 by {
            rewrite(to_integer(hi - 1), to_integer(hi) - 1);
            deduce(hi <= 1073741823);
        }
        have to_integer(hi - lo) <= 1073741823 by {
            rewrite(to_integer(hi - lo), to_integer(hi) - to_integer(lo));
            deduce(0 <= lo, hi <= 1073741823);
        }
        have 0 <= to_integer(hi - 1 - lo) by {
            rewrite(to_integer(hi - 1 - lo), to_integer(hi - 1) - to_integer(lo));
            deduce(defined(hi - 1), to_integer(lo) <= to_integer(hi - 1));
        }
        have to_integer(hi - 1 - lo) <= 1073741823 by {
            rewrite(to_integer(hi - 1 - lo), to_integer(hi - 1) - to_integer(lo));
            deduce(0 <= lo, to_integer(hi - 1) <= 1073741823);
        }
        have to_integer(hi - 1) < 2147483647 by {
            deduce(to_integer(hi - 1) <= 1073741823);
        }
        close();
    }
}
