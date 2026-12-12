import click::integer;
import click::c::stdarg;

spec enum WriteAttempt {
    Attempt(List<uint8>, int32),
}

abstract resource stream(file: void*) {
    field write_history: List<WriteAttempt>;
}

function write_requests(history: List<WriteAttempt>) -> List<List<uint8>>
    decreases history
{
    match history {
        List::Nil => List<List<uint8>>::Nil,
        List::Cons(attempt, tail) => match attempt {
            WriteAttempt::Attempt(bytes, _) =>
                List<List<uint8>>::Cons(bytes, stdio::write_requests(tail)),
        },
    }
}

// Decimal rendering as C's `printf` family writes an integer: the fewest
// digits that write it, most significant first, so zero is "0". A digit is
// its ASCII character, `'0'` through `'9'`. The `snprintf` Click interface
// states each call's output with these functions
// (docs/reference/language/c.md#formatted-output).

// 10 to the power `e`, for the exponents of a 64-bit value's digits.
function pow10(e: uint64) -> uint64 {
    (if e == 0u64 { 1u64 } else { 0u64 }) + (if e == 1u64 { 10u64 } else { 0u64 }) + (if e == 2u64 { 100u64 } else { 0u64 }) + (if e == 3u64 { 1000u64 } else { 0u64 }) + (if e == 4u64 { 10000u64 } else { 0u64 }) + (if e == 5u64 { 100000u64 } else { 0u64 }) + (if e == 6u64 { 1000000u64 } else { 0u64 }) + (if e == 7u64 { 10000000u64 } else { 0u64 }) + (if e == 8u64 { 100000000u64 } else { 0u64 }) + (if e == 9u64 { 1000000000u64 } else { 0u64 }) + (if e == 10u64 { 10000000000u64 } else { 0u64 }) + (if e == 11u64 { 100000000000u64 } else { 0u64 }) + (if e == 12u64 { 1000000000000u64 } else { 0u64 }) + (if e == 13u64 { 10000000000000u64 } else { 0u64 }) + (if e == 14u64 { 100000000000000u64 } else { 0u64 }) + (if e == 15u64 { 1000000000000000u64 } else { 0u64 }) + (if e == 16u64 { 10000000000000000u64 } else { 0u64 }) + (if e == 17u64 { 100000000000000000u64 } else { 0u64 }) + (if e == 18u64 { 1000000000000000000u64 } else { 0u64 }) + (if e == 19u64 { 10000000000000000000u64 } else { 0u64 })
}

// The number of decimal digits of `v`.
function decimal_length(v: uint64) -> uint64 {
    1u64 + (if v < 10u64 { 0u64 } else { 1u64 }) + (if v < 100u64 { 0u64 } else { 1u64 }) + (if v < 1000u64 { 0u64 } else { 1u64 }) + (if v < 10000u64 { 0u64 } else { 1u64 }) + (if v < 100000u64 { 0u64 } else { 1u64 }) + (if v < 1000000u64 { 0u64 } else { 1u64 }) + (if v < 10000000u64 { 0u64 } else { 1u64 }) + (if v < 100000000u64 { 0u64 } else { 1u64 }) + (if v < 1000000000u64 { 0u64 } else { 1u64 }) + (if v < 10000000000u64 { 0u64 } else { 1u64 }) + (if v < 100000000000u64 { 0u64 } else { 1u64 }) + (if v < 1000000000000u64 { 0u64 } else { 1u64 }) + (if v < 10000000000000u64 { 0u64 } else { 1u64 }) + (if v < 100000000000000u64 { 0u64 } else { 1u64 }) + (if v < 1000000000000000u64 { 0u64 } else { 1u64 }) + (if v < 10000000000000000u64 { 0u64 } else { 1u64 }) + (if v < 100000000000000000u64 { 0u64 } else { 1u64 }) + (if v < 1000000000000000000u64 { 0u64 } else { 1u64 }) + (if v < 10000000000000000000u64 { 0u64 } else { 1u64 })
}

// The character of `v`'s `k`th decimal digit, counting from the most
// significant. Past the last digit, at `k >= decimal_length(v)`, it is `'0'`.
function decimal_digit(v: uint64, k: uint64) -> uint8 {
    if k < stdio::decimal_length(v) {
        (48u64 + v / stdio::pow10(stdio::decimal_length(v) - 1u64 - k) % 10u64) as uint8
    } else {
        48u8
    }
}

// The characters `%*u` writes for `v` in a field of `width`: `v`'s digits,
// preceded by enough `pad` characters (`'0'` for a `0` flag, else `' '`)
// to fill the field.
function padded_length(v: uint64, width: uint64) -> uint64 {
    if stdio::decimal_length(v) < width { width } else { stdio::decimal_length(v) }
}

function padded_digit(v: uint64, width: uint64, pad: uint8, k: uint64) -> uint8 {
    if to_integer(k) < to_integer(stdio::padded_length(v, width) - stdio::decimal_length(v)) {
        pad
    } else {
        stdio::decimal_digit(v, k - (stdio::padded_length(v, width) - stdio::decimal_length(v)))
    }
}

// The magnitude of a signed `int`, exact even for `INT_MIN`.
function magnitude(v: int32) -> uint64 {
    if v < 0 { (0i64 - v as int64) as uint64 } else { v as uint64 }
}

// The characters `%d` writes for `v`: a `'-'` before a negative value's
// digits.
function signed_length(v: int32) -> uint64 {
    if v < 0 { 1u64 + stdio::decimal_length(stdio::magnitude(v)) } else { stdio::decimal_length(stdio::magnitude(v)) }
}

function signed_digit(v: int32, k: uint64) -> uint8 {
    if v < 0 {
        if k == 0u64 { 45u8 } else { stdio::decimal_digit(stdio::magnitude(v), k - 1u64) }
    } else {
        stdio::decimal_digit(stdio::magnitude(v), k)
    }
}

theorem pow10_0() {
    ensures stdio::pow10(0u64) == 1u64 by {
        reveal(stdio::pow10(0u64));
        close();
    }
}

theorem pow10_1() {
    ensures stdio::pow10(1u64) == 10u64 by {
        reveal(stdio::pow10(1u64));
        close();
    }
}

theorem pow10_2() {
    ensures stdio::pow10(2u64) == 100u64 by {
        reveal(stdio::pow10(2u64));
        close();
    }
}

theorem pow10_3() {
    ensures stdio::pow10(3u64) == 1000u64 by {
        reveal(stdio::pow10(3u64));
        close();
    }
}

theorem pow10_4() {
    ensures stdio::pow10(4u64) == 10000u64 by {
        reveal(stdio::pow10(4u64));
        close();
    }
}

theorem pow10_5() {
    ensures stdio::pow10(5u64) == 100000u64 by {
        reveal(stdio::pow10(5u64));
        close();
    }
}

theorem pow10_6() {
    ensures stdio::pow10(6u64) == 1000000u64 by {
        reveal(stdio::pow10(6u64));
        close();
    }
}

theorem pow10_7() {
    ensures stdio::pow10(7u64) == 10000000u64 by {
        reveal(stdio::pow10(7u64));
        close();
    }
}

theorem pow10_8() {
    ensures stdio::pow10(8u64) == 100000000u64 by {
        reveal(stdio::pow10(8u64));
        close();
    }
}

theorem pow10_9() {
    ensures stdio::pow10(9u64) == 1000000000u64 by {
        reveal(stdio::pow10(9u64));
        close();
    }
}

// Every exponent `pow10` names has a power that is not zero. The cases are
// decided one at a time, from the largest down.
theorem pow10_nonzero(e: uint64) {
    requires e < 20u64;
    ensures stdio::pow10(e) != 0u64 by {
        if e == 19u64 {
            rewrite(e, 19u64);
            reveal(stdio::pow10(19u64));
            close();
        } else {
            have to_integer(e) <= 20 - 1 by { apply(integer::le_sub_one_of_lt(to_integer(e), 20)); }
            have e < 19u64 by { apply(integer::lt_of_le_of_ne(to_integer(e), 19)); }
            if e == 18u64 {
                rewrite(e, 18u64);
                reveal(stdio::pow10(18u64));
                close();
            } else {
                have to_integer(e) <= 19 - 1 by { apply(integer::le_sub_one_of_lt(to_integer(e), 19)); }
                have e < 18u64 by { apply(integer::lt_of_le_of_ne(to_integer(e), 18)); }
                if e == 17u64 {
                    rewrite(e, 17u64);
                    reveal(stdio::pow10(17u64));
                    close();
                } else {
                    have to_integer(e) <= 18 - 1 by { apply(integer::le_sub_one_of_lt(to_integer(e), 18)); }
                    have e < 17u64 by { apply(integer::lt_of_le_of_ne(to_integer(e), 17)); }
                    if e == 16u64 {
                        rewrite(e, 16u64);
                        reveal(stdio::pow10(16u64));
                        close();
                    } else {
                        have to_integer(e) <= 17 - 1 by { apply(integer::le_sub_one_of_lt(to_integer(e), 17)); }
                        have e < 16u64 by { apply(integer::lt_of_le_of_ne(to_integer(e), 16)); }
                        if e == 15u64 {
                            rewrite(e, 15u64);
                            reveal(stdio::pow10(15u64));
                            close();
                        } else {
                            have to_integer(e) <= 16 - 1 by { apply(integer::le_sub_one_of_lt(to_integer(e), 16)); }
                            have e < 15u64 by { apply(integer::lt_of_le_of_ne(to_integer(e), 15)); }
                            if e == 14u64 {
                                rewrite(e, 14u64);
                                reveal(stdio::pow10(14u64));
                                close();
                            } else {
                                have to_integer(e) <= 15 - 1 by { apply(integer::le_sub_one_of_lt(to_integer(e), 15)); }
                                have e < 14u64 by { apply(integer::lt_of_le_of_ne(to_integer(e), 14)); }
                                if e == 13u64 {
                                    rewrite(e, 13u64);
                                    reveal(stdio::pow10(13u64));
                                    close();
                                } else {
                                    have to_integer(e) <= 14 - 1 by { apply(integer::le_sub_one_of_lt(to_integer(e), 14)); }
                                    have e < 13u64 by { apply(integer::lt_of_le_of_ne(to_integer(e), 13)); }
                                    if e == 12u64 {
                                        rewrite(e, 12u64);
                                        reveal(stdio::pow10(12u64));
                                        close();
                                    } else {
                                        have to_integer(e) <= 13 - 1 by { apply(integer::le_sub_one_of_lt(to_integer(e), 13)); }
                                        have e < 12u64 by { apply(integer::lt_of_le_of_ne(to_integer(e), 12)); }
                                        if e == 11u64 {
                                            rewrite(e, 11u64);
                                            reveal(stdio::pow10(11u64));
                                            close();
                                        } else {
                                            have to_integer(e) <= 12 - 1 by { apply(integer::le_sub_one_of_lt(to_integer(e), 12)); }
                                            have e < 11u64 by { apply(integer::lt_of_le_of_ne(to_integer(e), 11)); }
                                            if e == 10u64 {
                                                rewrite(e, 10u64);
                                                reveal(stdio::pow10(10u64));
                                                close();
                                            } else {
                                                have to_integer(e) <= 11 - 1 by { apply(integer::le_sub_one_of_lt(to_integer(e), 11)); }
                                                have e < 10u64 by { apply(integer::lt_of_le_of_ne(to_integer(e), 10)); }
                                                if e == 9u64 {
                                                    rewrite(e, 9u64);
                                                    apply(stdio::pow10_9());
                                                    rewrite(stdio::pow10(9u64), 1000000000u64);
                                                    close();
                                                } else {
                                                    have to_integer(e) <= 10 - 1 by { apply(integer::le_sub_one_of_lt(to_integer(e), 10)); }
                                                    have e < 9u64 by { apply(integer::lt_of_le_of_ne(to_integer(e), 9)); }
                                                    if e == 8u64 {
                                                        rewrite(e, 8u64);
                                                        apply(stdio::pow10_8());
                                                        rewrite(stdio::pow10(8u64), 100000000u64);
                                                        close();
                                                    } else {
                                                        have to_integer(e) <= 9 - 1 by { apply(integer::le_sub_one_of_lt(to_integer(e), 9)); }
                                                        have e < 8u64 by { apply(integer::lt_of_le_of_ne(to_integer(e), 8)); }
                                                        if e == 7u64 {
                                                            rewrite(e, 7u64);
                                                            apply(stdio::pow10_7());
                                                            rewrite(stdio::pow10(7u64), 10000000u64);
                                                            close();
                                                        } else {
                                                            have to_integer(e) <= 8 - 1 by { apply(integer::le_sub_one_of_lt(to_integer(e), 8)); }
                                                            have e < 7u64 by { apply(integer::lt_of_le_of_ne(to_integer(e), 7)); }
                                                            if e == 6u64 {
                                                                rewrite(e, 6u64);
                                                                apply(stdio::pow10_6());
                                                                rewrite(stdio::pow10(6u64), 1000000u64);
                                                                close();
                                                            } else {
                                                                have to_integer(e) <= 7 - 1 by { apply(integer::le_sub_one_of_lt(to_integer(e), 7)); }
                                                                have e < 6u64 by { apply(integer::lt_of_le_of_ne(to_integer(e), 6)); }
                                                                if e == 5u64 {
                                                                    rewrite(e, 5u64);
                                                                    apply(stdio::pow10_5());
                                                                    rewrite(stdio::pow10(5u64), 100000u64);
                                                                    close();
                                                                } else {
                                                                    have to_integer(e) <= 6 - 1 by { apply(integer::le_sub_one_of_lt(to_integer(e), 6)); }
                                                                    have e < 5u64 by { apply(integer::lt_of_le_of_ne(to_integer(e), 5)); }
                                                                    if e == 4u64 {
                                                                        rewrite(e, 4u64);
                                                                        apply(stdio::pow10_4());
                                                                        rewrite(stdio::pow10(4u64), 10000u64);
                                                                        close();
                                                                    } else {
                                                                        have to_integer(e) <= 5 - 1 by { apply(integer::le_sub_one_of_lt(to_integer(e), 5)); }
                                                                        have e < 4u64 by { apply(integer::lt_of_le_of_ne(to_integer(e), 4)); }
                                                                        if e == 3u64 {
                                                                            rewrite(e, 3u64);
                                                                            apply(stdio::pow10_3());
                                                                            rewrite(stdio::pow10(3u64), 1000u64);
                                                                            close();
                                                                        } else {
                                                                            have to_integer(e) <= 4 - 1 by { apply(integer::le_sub_one_of_lt(to_integer(e), 4)); }
                                                                            have e < 3u64 by { apply(integer::lt_of_le_of_ne(to_integer(e), 3)); }
                                                                            if e == 2u64 {
                                                                                rewrite(e, 2u64);
                                                                                apply(stdio::pow10_2());
                                                                                rewrite(stdio::pow10(2u64), 100u64);
                                                                                close();
                                                                            } else {
                                                                                have to_integer(e) <= 3 - 1 by { apply(integer::le_sub_one_of_lt(to_integer(e), 3)); }
                                                                                have e < 2u64 by { apply(integer::lt_of_le_of_ne(to_integer(e), 2)); }
                                                                                if e == 1u64 {
                                                                                    rewrite(e, 1u64);
                                                                                    apply(stdio::pow10_1());
                                                                                    rewrite(stdio::pow10(1u64), 10u64);
                                                                                    close();
                                                                                } else {
                                                                                    have to_integer(e) <= 2 - 1 by { apply(integer::le_sub_one_of_lt(to_integer(e), 2)); }
                                                                                    have e < 1u64 by { apply(integer::lt_of_le_of_ne(to_integer(e), 1)); }
                                                                                    have e <= 0u64 by { deduce(e < 1u64); }
                                                                                    have 0u64 <= e by { close(); }
                                                                                    have e == 0u64 by { deduce(0u64 <= e, e <= 0u64); }
                                                                                    rewrite(e, 0u64);
                                                                                    apply(stdio::pow10_0());
                                                                                    rewrite(stdio::pow10(0u64), 1u64);
                                                                                    close();
                                                                                }
                                                                            }
                                                                        }
                                                                    }
                                                                }
                                                            }
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

theorem decimal_length_eq_1(v: uint64) {
    requires v < 10u64;
    ensures stdio::decimal_length(v) == 1u64 by {
        have v < 10u64 by { close(); }
        have v < 100u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 10u64, 100u64)); }
        have v < 1000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 10u64, 1000u64)); }
        have v < 10000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 10u64, 10000u64)); }
        have v < 100000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 10u64, 100000u64)); }
        have v < 1000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 10u64, 1000000u64)); }
        have v < 10000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 10u64, 10000000u64)); }
        have v < 100000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 10u64, 100000000u64)); }
        have v < 1000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 10u64, 1000000000u64)); }
        have v < 10000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 10u64, 10000000000u64)); }
        have v < 100000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 10u64, 100000000000u64)); }
        have v < 1000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 10u64, 1000000000000u64)); }
        have v < 10000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 10u64, 10000000000000u64)); }
        have v < 100000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 10u64, 100000000000000u64)); }
        have v < 1000000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 10u64, 1000000000000000u64)); }
        have v < 10000000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 10u64, 10000000000000000u64)); }
        have v < 100000000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 10u64, 100000000000000000u64)); }
        have v < 1000000000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 10u64, 1000000000000000000u64)); }
        have v < 10000000000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 10u64, 10000000000000000000u64)); }
        reveal(stdio::decimal_length(v));
        rewrite(stdio::decimal_length(v), (
            1u64
             + (if v < 10u64 { 0u64 } else { 1u64 })
             + (if v < 100u64 { 0u64 } else { 1u64 })
             + (if v < 1000u64 { 0u64 } else { 1u64 })
             + (if v < 10000u64 { 0u64 } else { 1u64 })
             + (if v < 100000u64 { 0u64 } else { 1u64 })
             + (if v < 1000000u64 { 0u64 } else { 1u64 })
             + (if v < 10000000u64 { 0u64 } else { 1u64 })
             + (if v < 100000000u64 { 0u64 } else { 1u64 })
             + (if v < 1000000000u64 { 0u64 } else { 1u64 })
             + (if v < 10000000000u64 { 0u64 } else { 1u64 })
             + (if v < 100000000000u64 { 0u64 } else { 1u64 })
             + (if v < 1000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 10000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 100000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 1000000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 10000000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 100000000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 1000000000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 10000000000000000000u64 { 0u64 } else { 1u64 })
        ) as uint64);
        have (if v < 10u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 10u64); }
        rewrite((if v < 10u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 100u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 100u64); }
        rewrite((if v < 100u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 1000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 1000u64); }
        rewrite((if v < 1000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 10000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 10000u64); }
        rewrite((if v < 10000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 100000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 100000u64); }
        rewrite((if v < 100000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 1000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 1000000u64); }
        rewrite((if v < 1000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 10000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 10000000u64); }
        rewrite((if v < 10000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 100000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 100000000u64); }
        rewrite((if v < 100000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 1000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 1000000000u64); }
        rewrite((if v < 1000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 10000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 10000000000u64); }
        rewrite((if v < 10000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 100000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 100000000000u64); }
        rewrite((if v < 100000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 1000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 1000000000000u64); }
        rewrite((if v < 1000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 10000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 10000000000000u64); }
        rewrite((if v < 10000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 100000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 100000000000000u64); }
        rewrite((if v < 100000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 1000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 1000000000000000u64); }
        rewrite((if v < 1000000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 10000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 10000000000000000u64); }
        rewrite((if v < 10000000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 100000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 100000000000000000u64); }
        rewrite((if v < 100000000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 1000000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 1000000000000000000u64); }
        rewrite((if v < 1000000000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 10000000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 10000000000000000000u64); }
        rewrite((if v < 10000000000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        close();
    }
}

theorem decimal_length_eq_2(v: uint64) {
    requires 10u64 <= v;
    requires v < 100u64;
    ensures stdio::decimal_length(v) == 2u64 by {
        have not (v < 10u64) by { close(); }
        have v < 100u64 by { close(); }
        have v < 1000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 100u64, 1000u64)); }
        have v < 10000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 100u64, 10000u64)); }
        have v < 100000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 100u64, 100000u64)); }
        have v < 1000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 100u64, 1000000u64)); }
        have v < 10000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 100u64, 10000000u64)); }
        have v < 100000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 100u64, 100000000u64)); }
        have v < 1000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 100u64, 1000000000u64)); }
        have v < 10000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 100u64, 10000000000u64)); }
        have v < 100000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 100u64, 100000000000u64)); }
        have v < 1000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 100u64, 1000000000000u64)); }
        have v < 10000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 100u64, 10000000000000u64)); }
        have v < 100000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 100u64, 100000000000000u64)); }
        have v < 1000000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 100u64, 1000000000000000u64)); }
        have v < 10000000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 100u64, 10000000000000000u64)); }
        have v < 100000000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 100u64, 100000000000000000u64)); }
        have v < 1000000000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 100u64, 1000000000000000000u64)); }
        have v < 10000000000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 100u64, 10000000000000000000u64)); }
        reveal(stdio::decimal_length(v));
        rewrite(stdio::decimal_length(v), (
            1u64
             + (if v < 10u64 { 0u64 } else { 1u64 })
             + (if v < 100u64 { 0u64 } else { 1u64 })
             + (if v < 1000u64 { 0u64 } else { 1u64 })
             + (if v < 10000u64 { 0u64 } else { 1u64 })
             + (if v < 100000u64 { 0u64 } else { 1u64 })
             + (if v < 1000000u64 { 0u64 } else { 1u64 })
             + (if v < 10000000u64 { 0u64 } else { 1u64 })
             + (if v < 100000000u64 { 0u64 } else { 1u64 })
             + (if v < 1000000000u64 { 0u64 } else { 1u64 })
             + (if v < 10000000000u64 { 0u64 } else { 1u64 })
             + (if v < 100000000000u64 { 0u64 } else { 1u64 })
             + (if v < 1000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 10000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 100000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 1000000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 10000000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 100000000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 1000000000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 10000000000000000000u64 { 0u64 } else { 1u64 })
        ) as uint64);
        have (if v < 10u64 { 0u64 } else { 1u64 }) == 1u64 by { deduce(not (v < 10u64)); }
        rewrite((if v < 10u64 { 0u64 } else { 1u64 }), 1u64);
        have (if v < 100u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 100u64); }
        rewrite((if v < 100u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 1000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 1000u64); }
        rewrite((if v < 1000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 10000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 10000u64); }
        rewrite((if v < 10000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 100000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 100000u64); }
        rewrite((if v < 100000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 1000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 1000000u64); }
        rewrite((if v < 1000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 10000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 10000000u64); }
        rewrite((if v < 10000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 100000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 100000000u64); }
        rewrite((if v < 100000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 1000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 1000000000u64); }
        rewrite((if v < 1000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 10000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 10000000000u64); }
        rewrite((if v < 10000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 100000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 100000000000u64); }
        rewrite((if v < 100000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 1000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 1000000000000u64); }
        rewrite((if v < 1000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 10000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 10000000000000u64); }
        rewrite((if v < 10000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 100000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 100000000000000u64); }
        rewrite((if v < 100000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 1000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 1000000000000000u64); }
        rewrite((if v < 1000000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 10000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 10000000000000000u64); }
        rewrite((if v < 10000000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 100000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 100000000000000000u64); }
        rewrite((if v < 100000000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 1000000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 1000000000000000000u64); }
        rewrite((if v < 1000000000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 10000000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 10000000000000000000u64); }
        rewrite((if v < 10000000000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        close();
    }
}

theorem decimal_length_eq_3(v: uint64) {
    requires 100u64 <= v;
    requires v < 1000u64;
    ensures stdio::decimal_length(v) == 3u64 by {
        have not (v < 10u64) by { apply(integer::uint64_le_trans(10u64, 100u64, v)); }
        have not (v < 100u64) by { close(); }
        have v < 1000u64 by { close(); }
        have v < 10000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 1000u64, 10000u64)); }
        have v < 100000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 1000u64, 100000u64)); }
        have v < 1000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 1000u64, 1000000u64)); }
        have v < 10000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 1000u64, 10000000u64)); }
        have v < 100000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 1000u64, 100000000u64)); }
        have v < 1000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 1000u64, 1000000000u64)); }
        have v < 10000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 1000u64, 10000000000u64)); }
        have v < 100000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 1000u64, 100000000000u64)); }
        have v < 1000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 1000u64, 1000000000000u64)); }
        have v < 10000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 1000u64, 10000000000000u64)); }
        have v < 100000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 1000u64, 100000000000000u64)); }
        have v < 1000000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 1000u64, 1000000000000000u64)); }
        have v < 10000000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 1000u64, 10000000000000000u64)); }
        have v < 100000000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 1000u64, 100000000000000000u64)); }
        have v < 1000000000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 1000u64, 1000000000000000000u64)); }
        have v < 10000000000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 1000u64, 10000000000000000000u64)); }
        reveal(stdio::decimal_length(v));
        rewrite(stdio::decimal_length(v), (
            1u64
             + (if v < 10u64 { 0u64 } else { 1u64 })
             + (if v < 100u64 { 0u64 } else { 1u64 })
             + (if v < 1000u64 { 0u64 } else { 1u64 })
             + (if v < 10000u64 { 0u64 } else { 1u64 })
             + (if v < 100000u64 { 0u64 } else { 1u64 })
             + (if v < 1000000u64 { 0u64 } else { 1u64 })
             + (if v < 10000000u64 { 0u64 } else { 1u64 })
             + (if v < 100000000u64 { 0u64 } else { 1u64 })
             + (if v < 1000000000u64 { 0u64 } else { 1u64 })
             + (if v < 10000000000u64 { 0u64 } else { 1u64 })
             + (if v < 100000000000u64 { 0u64 } else { 1u64 })
             + (if v < 1000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 10000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 100000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 1000000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 10000000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 100000000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 1000000000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 10000000000000000000u64 { 0u64 } else { 1u64 })
        ) as uint64);
        have (if v < 10u64 { 0u64 } else { 1u64 }) == 1u64 by { deduce(not (v < 10u64)); }
        rewrite((if v < 10u64 { 0u64 } else { 1u64 }), 1u64);
        have (if v < 100u64 { 0u64 } else { 1u64 }) == 1u64 by { deduce(not (v < 100u64)); }
        rewrite((if v < 100u64 { 0u64 } else { 1u64 }), 1u64);
        have (if v < 1000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 1000u64); }
        rewrite((if v < 1000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 10000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 10000u64); }
        rewrite((if v < 10000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 100000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 100000u64); }
        rewrite((if v < 100000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 1000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 1000000u64); }
        rewrite((if v < 1000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 10000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 10000000u64); }
        rewrite((if v < 10000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 100000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 100000000u64); }
        rewrite((if v < 100000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 1000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 1000000000u64); }
        rewrite((if v < 1000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 10000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 10000000000u64); }
        rewrite((if v < 10000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 100000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 100000000000u64); }
        rewrite((if v < 100000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 1000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 1000000000000u64); }
        rewrite((if v < 1000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 10000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 10000000000000u64); }
        rewrite((if v < 10000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 100000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 100000000000000u64); }
        rewrite((if v < 100000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 1000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 1000000000000000u64); }
        rewrite((if v < 1000000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 10000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 10000000000000000u64); }
        rewrite((if v < 10000000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 100000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 100000000000000000u64); }
        rewrite((if v < 100000000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 1000000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 1000000000000000000u64); }
        rewrite((if v < 1000000000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 10000000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 10000000000000000000u64); }
        rewrite((if v < 10000000000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        close();
    }
}

theorem decimal_length_eq_4(v: uint64) {
    requires 1000u64 <= v;
    requires v < 10000u64;
    ensures stdio::decimal_length(v) == 4u64 by {
        have not (v < 10u64) by { apply(integer::uint64_le_trans(10u64, 1000u64, v)); }
        have not (v < 100u64) by { apply(integer::uint64_le_trans(100u64, 1000u64, v)); }
        have not (v < 1000u64) by { close(); }
        have v < 10000u64 by { close(); }
        have v < 100000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 10000u64, 100000u64)); }
        have v < 1000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 10000u64, 1000000u64)); }
        have v < 10000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 10000u64, 10000000u64)); }
        have v < 100000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 10000u64, 100000000u64)); }
        have v < 1000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 10000u64, 1000000000u64)); }
        have v < 10000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 10000u64, 10000000000u64)); }
        have v < 100000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 10000u64, 100000000000u64)); }
        have v < 1000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 10000u64, 1000000000000u64)); }
        have v < 10000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 10000u64, 10000000000000u64)); }
        have v < 100000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 10000u64, 100000000000000u64)); }
        have v < 1000000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 10000u64, 1000000000000000u64)); }
        have v < 10000000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 10000u64, 10000000000000000u64)); }
        have v < 100000000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 10000u64, 100000000000000000u64)); }
        have v < 1000000000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 10000u64, 1000000000000000000u64)); }
        have v < 10000000000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 10000u64, 10000000000000000000u64)); }
        reveal(stdio::decimal_length(v));
        rewrite(stdio::decimal_length(v), (
            1u64
             + (if v < 10u64 { 0u64 } else { 1u64 })
             + (if v < 100u64 { 0u64 } else { 1u64 })
             + (if v < 1000u64 { 0u64 } else { 1u64 })
             + (if v < 10000u64 { 0u64 } else { 1u64 })
             + (if v < 100000u64 { 0u64 } else { 1u64 })
             + (if v < 1000000u64 { 0u64 } else { 1u64 })
             + (if v < 10000000u64 { 0u64 } else { 1u64 })
             + (if v < 100000000u64 { 0u64 } else { 1u64 })
             + (if v < 1000000000u64 { 0u64 } else { 1u64 })
             + (if v < 10000000000u64 { 0u64 } else { 1u64 })
             + (if v < 100000000000u64 { 0u64 } else { 1u64 })
             + (if v < 1000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 10000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 100000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 1000000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 10000000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 100000000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 1000000000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 10000000000000000000u64 { 0u64 } else { 1u64 })
        ) as uint64);
        have (if v < 10u64 { 0u64 } else { 1u64 }) == 1u64 by { deduce(not (v < 10u64)); }
        rewrite((if v < 10u64 { 0u64 } else { 1u64 }), 1u64);
        have (if v < 100u64 { 0u64 } else { 1u64 }) == 1u64 by { deduce(not (v < 100u64)); }
        rewrite((if v < 100u64 { 0u64 } else { 1u64 }), 1u64);
        have (if v < 1000u64 { 0u64 } else { 1u64 }) == 1u64 by { deduce(not (v < 1000u64)); }
        rewrite((if v < 1000u64 { 0u64 } else { 1u64 }), 1u64);
        have (if v < 10000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 10000u64); }
        rewrite((if v < 10000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 100000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 100000u64); }
        rewrite((if v < 100000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 1000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 1000000u64); }
        rewrite((if v < 1000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 10000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 10000000u64); }
        rewrite((if v < 10000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 100000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 100000000u64); }
        rewrite((if v < 100000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 1000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 1000000000u64); }
        rewrite((if v < 1000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 10000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 10000000000u64); }
        rewrite((if v < 10000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 100000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 100000000000u64); }
        rewrite((if v < 100000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 1000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 1000000000000u64); }
        rewrite((if v < 1000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 10000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 10000000000000u64); }
        rewrite((if v < 10000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 100000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 100000000000000u64); }
        rewrite((if v < 100000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 1000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 1000000000000000u64); }
        rewrite((if v < 1000000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 10000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 10000000000000000u64); }
        rewrite((if v < 10000000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 100000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 100000000000000000u64); }
        rewrite((if v < 100000000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 1000000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 1000000000000000000u64); }
        rewrite((if v < 1000000000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 10000000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 10000000000000000000u64); }
        rewrite((if v < 10000000000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        close();
    }
}

theorem decimal_length_eq_5(v: uint64) {
    requires 10000u64 <= v;
    requires v < 100000u64;
    ensures stdio::decimal_length(v) == 5u64 by {
        have not (v < 10u64) by { apply(integer::uint64_le_trans(10u64, 10000u64, v)); }
        have not (v < 100u64) by { apply(integer::uint64_le_trans(100u64, 10000u64, v)); }
        have not (v < 1000u64) by { apply(integer::uint64_le_trans(1000u64, 10000u64, v)); }
        have not (v < 10000u64) by { close(); }
        have v < 100000u64 by { close(); }
        have v < 1000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 100000u64, 1000000u64)); }
        have v < 10000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 100000u64, 10000000u64)); }
        have v < 100000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 100000u64, 100000000u64)); }
        have v < 1000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 100000u64, 1000000000u64)); }
        have v < 10000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 100000u64, 10000000000u64)); }
        have v < 100000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 100000u64, 100000000000u64)); }
        have v < 1000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 100000u64, 1000000000000u64)); }
        have v < 10000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 100000u64, 10000000000000u64)); }
        have v < 100000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 100000u64, 100000000000000u64)); }
        have v < 1000000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 100000u64, 1000000000000000u64)); }
        have v < 10000000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 100000u64, 10000000000000000u64)); }
        have v < 100000000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 100000u64, 100000000000000000u64)); }
        have v < 1000000000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 100000u64, 1000000000000000000u64)); }
        have v < 10000000000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 100000u64, 10000000000000000000u64)); }
        reveal(stdio::decimal_length(v));
        rewrite(stdio::decimal_length(v), (
            1u64
             + (if v < 10u64 { 0u64 } else { 1u64 })
             + (if v < 100u64 { 0u64 } else { 1u64 })
             + (if v < 1000u64 { 0u64 } else { 1u64 })
             + (if v < 10000u64 { 0u64 } else { 1u64 })
             + (if v < 100000u64 { 0u64 } else { 1u64 })
             + (if v < 1000000u64 { 0u64 } else { 1u64 })
             + (if v < 10000000u64 { 0u64 } else { 1u64 })
             + (if v < 100000000u64 { 0u64 } else { 1u64 })
             + (if v < 1000000000u64 { 0u64 } else { 1u64 })
             + (if v < 10000000000u64 { 0u64 } else { 1u64 })
             + (if v < 100000000000u64 { 0u64 } else { 1u64 })
             + (if v < 1000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 10000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 100000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 1000000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 10000000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 100000000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 1000000000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 10000000000000000000u64 { 0u64 } else { 1u64 })
        ) as uint64);
        have (if v < 10u64 { 0u64 } else { 1u64 }) == 1u64 by { deduce(not (v < 10u64)); }
        rewrite((if v < 10u64 { 0u64 } else { 1u64 }), 1u64);
        have (if v < 100u64 { 0u64 } else { 1u64 }) == 1u64 by { deduce(not (v < 100u64)); }
        rewrite((if v < 100u64 { 0u64 } else { 1u64 }), 1u64);
        have (if v < 1000u64 { 0u64 } else { 1u64 }) == 1u64 by { deduce(not (v < 1000u64)); }
        rewrite((if v < 1000u64 { 0u64 } else { 1u64 }), 1u64);
        have (if v < 10000u64 { 0u64 } else { 1u64 }) == 1u64 by { deduce(not (v < 10000u64)); }
        rewrite((if v < 10000u64 { 0u64 } else { 1u64 }), 1u64);
        have (if v < 100000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 100000u64); }
        rewrite((if v < 100000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 1000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 1000000u64); }
        rewrite((if v < 1000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 10000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 10000000u64); }
        rewrite((if v < 10000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 100000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 100000000u64); }
        rewrite((if v < 100000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 1000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 1000000000u64); }
        rewrite((if v < 1000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 10000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 10000000000u64); }
        rewrite((if v < 10000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 100000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 100000000000u64); }
        rewrite((if v < 100000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 1000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 1000000000000u64); }
        rewrite((if v < 1000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 10000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 10000000000000u64); }
        rewrite((if v < 10000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 100000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 100000000000000u64); }
        rewrite((if v < 100000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 1000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 1000000000000000u64); }
        rewrite((if v < 1000000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 10000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 10000000000000000u64); }
        rewrite((if v < 10000000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 100000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 100000000000000000u64); }
        rewrite((if v < 100000000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 1000000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 1000000000000000000u64); }
        rewrite((if v < 1000000000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 10000000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 10000000000000000000u64); }
        rewrite((if v < 10000000000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        close();
    }
}

theorem decimal_length_eq_6(v: uint64) {
    requires 100000u64 <= v;
    requires v < 1000000u64;
    ensures stdio::decimal_length(v) == 6u64 by {
        have not (v < 10u64) by { apply(integer::uint64_le_trans(10u64, 100000u64, v)); }
        have not (v < 100u64) by { apply(integer::uint64_le_trans(100u64, 100000u64, v)); }
        have not (v < 1000u64) by { apply(integer::uint64_le_trans(1000u64, 100000u64, v)); }
        have not (v < 10000u64) by { apply(integer::uint64_le_trans(10000u64, 100000u64, v)); }
        have not (v < 100000u64) by { close(); }
        have v < 1000000u64 by { close(); }
        have v < 10000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 1000000u64, 10000000u64)); }
        have v < 100000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 1000000u64, 100000000u64)); }
        have v < 1000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 1000000u64, 1000000000u64)); }
        have v < 10000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 1000000u64, 10000000000u64)); }
        have v < 100000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 1000000u64, 100000000000u64)); }
        have v < 1000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 1000000u64, 1000000000000u64)); }
        have v < 10000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 1000000u64, 10000000000000u64)); }
        have v < 100000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 1000000u64, 100000000000000u64)); }
        have v < 1000000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 1000000u64, 1000000000000000u64)); }
        have v < 10000000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 1000000u64, 10000000000000000u64)); }
        have v < 100000000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 1000000u64, 100000000000000000u64)); }
        have v < 1000000000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 1000000u64, 1000000000000000000u64)); }
        have v < 10000000000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 1000000u64, 10000000000000000000u64)); }
        reveal(stdio::decimal_length(v));
        rewrite(stdio::decimal_length(v), (
            1u64
             + (if v < 10u64 { 0u64 } else { 1u64 })
             + (if v < 100u64 { 0u64 } else { 1u64 })
             + (if v < 1000u64 { 0u64 } else { 1u64 })
             + (if v < 10000u64 { 0u64 } else { 1u64 })
             + (if v < 100000u64 { 0u64 } else { 1u64 })
             + (if v < 1000000u64 { 0u64 } else { 1u64 })
             + (if v < 10000000u64 { 0u64 } else { 1u64 })
             + (if v < 100000000u64 { 0u64 } else { 1u64 })
             + (if v < 1000000000u64 { 0u64 } else { 1u64 })
             + (if v < 10000000000u64 { 0u64 } else { 1u64 })
             + (if v < 100000000000u64 { 0u64 } else { 1u64 })
             + (if v < 1000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 10000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 100000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 1000000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 10000000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 100000000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 1000000000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 10000000000000000000u64 { 0u64 } else { 1u64 })
        ) as uint64);
        have (if v < 10u64 { 0u64 } else { 1u64 }) == 1u64 by { deduce(not (v < 10u64)); }
        rewrite((if v < 10u64 { 0u64 } else { 1u64 }), 1u64);
        have (if v < 100u64 { 0u64 } else { 1u64 }) == 1u64 by { deduce(not (v < 100u64)); }
        rewrite((if v < 100u64 { 0u64 } else { 1u64 }), 1u64);
        have (if v < 1000u64 { 0u64 } else { 1u64 }) == 1u64 by { deduce(not (v < 1000u64)); }
        rewrite((if v < 1000u64 { 0u64 } else { 1u64 }), 1u64);
        have (if v < 10000u64 { 0u64 } else { 1u64 }) == 1u64 by { deduce(not (v < 10000u64)); }
        rewrite((if v < 10000u64 { 0u64 } else { 1u64 }), 1u64);
        have (if v < 100000u64 { 0u64 } else { 1u64 }) == 1u64 by { deduce(not (v < 100000u64)); }
        rewrite((if v < 100000u64 { 0u64 } else { 1u64 }), 1u64);
        have (if v < 1000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 1000000u64); }
        rewrite((if v < 1000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 10000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 10000000u64); }
        rewrite((if v < 10000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 100000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 100000000u64); }
        rewrite((if v < 100000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 1000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 1000000000u64); }
        rewrite((if v < 1000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 10000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 10000000000u64); }
        rewrite((if v < 10000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 100000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 100000000000u64); }
        rewrite((if v < 100000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 1000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 1000000000000u64); }
        rewrite((if v < 1000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 10000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 10000000000000u64); }
        rewrite((if v < 10000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 100000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 100000000000000u64); }
        rewrite((if v < 100000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 1000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 1000000000000000u64); }
        rewrite((if v < 1000000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 10000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 10000000000000000u64); }
        rewrite((if v < 10000000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 100000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 100000000000000000u64); }
        rewrite((if v < 100000000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 1000000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 1000000000000000000u64); }
        rewrite((if v < 1000000000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 10000000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 10000000000000000000u64); }
        rewrite((if v < 10000000000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        close();
    }
}

theorem decimal_length_eq_7(v: uint64) {
    requires 1000000u64 <= v;
    requires v < 10000000u64;
    ensures stdio::decimal_length(v) == 7u64 by {
        have not (v < 10u64) by { apply(integer::uint64_le_trans(10u64, 1000000u64, v)); }
        have not (v < 100u64) by { apply(integer::uint64_le_trans(100u64, 1000000u64, v)); }
        have not (v < 1000u64) by { apply(integer::uint64_le_trans(1000u64, 1000000u64, v)); }
        have not (v < 10000u64) by { apply(integer::uint64_le_trans(10000u64, 1000000u64, v)); }
        have not (v < 100000u64) by { apply(integer::uint64_le_trans(100000u64, 1000000u64, v)); }
        have not (v < 1000000u64) by { close(); }
        have v < 10000000u64 by { close(); }
        have v < 100000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 10000000u64, 100000000u64)); }
        have v < 1000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 10000000u64, 1000000000u64)); }
        have v < 10000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 10000000u64, 10000000000u64)); }
        have v < 100000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 10000000u64, 100000000000u64)); }
        have v < 1000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 10000000u64, 1000000000000u64)); }
        have v < 10000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 10000000u64, 10000000000000u64)); }
        have v < 100000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 10000000u64, 100000000000000u64)); }
        have v < 1000000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 10000000u64, 1000000000000000u64)); }
        have v < 10000000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 10000000u64, 10000000000000000u64)); }
        have v < 100000000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 10000000u64, 100000000000000000u64)); }
        have v < 1000000000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 10000000u64, 1000000000000000000u64)); }
        have v < 10000000000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 10000000u64, 10000000000000000000u64)); }
        reveal(stdio::decimal_length(v));
        rewrite(stdio::decimal_length(v), (
            1u64
             + (if v < 10u64 { 0u64 } else { 1u64 })
             + (if v < 100u64 { 0u64 } else { 1u64 })
             + (if v < 1000u64 { 0u64 } else { 1u64 })
             + (if v < 10000u64 { 0u64 } else { 1u64 })
             + (if v < 100000u64 { 0u64 } else { 1u64 })
             + (if v < 1000000u64 { 0u64 } else { 1u64 })
             + (if v < 10000000u64 { 0u64 } else { 1u64 })
             + (if v < 100000000u64 { 0u64 } else { 1u64 })
             + (if v < 1000000000u64 { 0u64 } else { 1u64 })
             + (if v < 10000000000u64 { 0u64 } else { 1u64 })
             + (if v < 100000000000u64 { 0u64 } else { 1u64 })
             + (if v < 1000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 10000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 100000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 1000000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 10000000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 100000000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 1000000000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 10000000000000000000u64 { 0u64 } else { 1u64 })
        ) as uint64);
        have (if v < 10u64 { 0u64 } else { 1u64 }) == 1u64 by { deduce(not (v < 10u64)); }
        rewrite((if v < 10u64 { 0u64 } else { 1u64 }), 1u64);
        have (if v < 100u64 { 0u64 } else { 1u64 }) == 1u64 by { deduce(not (v < 100u64)); }
        rewrite((if v < 100u64 { 0u64 } else { 1u64 }), 1u64);
        have (if v < 1000u64 { 0u64 } else { 1u64 }) == 1u64 by { deduce(not (v < 1000u64)); }
        rewrite((if v < 1000u64 { 0u64 } else { 1u64 }), 1u64);
        have (if v < 10000u64 { 0u64 } else { 1u64 }) == 1u64 by { deduce(not (v < 10000u64)); }
        rewrite((if v < 10000u64 { 0u64 } else { 1u64 }), 1u64);
        have (if v < 100000u64 { 0u64 } else { 1u64 }) == 1u64 by { deduce(not (v < 100000u64)); }
        rewrite((if v < 100000u64 { 0u64 } else { 1u64 }), 1u64);
        have (if v < 1000000u64 { 0u64 } else { 1u64 }) == 1u64 by { deduce(not (v < 1000000u64)); }
        rewrite((if v < 1000000u64 { 0u64 } else { 1u64 }), 1u64);
        have (if v < 10000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 10000000u64); }
        rewrite((if v < 10000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 100000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 100000000u64); }
        rewrite((if v < 100000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 1000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 1000000000u64); }
        rewrite((if v < 1000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 10000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 10000000000u64); }
        rewrite((if v < 10000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 100000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 100000000000u64); }
        rewrite((if v < 100000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 1000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 1000000000000u64); }
        rewrite((if v < 1000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 10000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 10000000000000u64); }
        rewrite((if v < 10000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 100000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 100000000000000u64); }
        rewrite((if v < 100000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 1000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 1000000000000000u64); }
        rewrite((if v < 1000000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 10000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 10000000000000000u64); }
        rewrite((if v < 10000000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 100000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 100000000000000000u64); }
        rewrite((if v < 100000000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 1000000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 1000000000000000000u64); }
        rewrite((if v < 1000000000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 10000000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 10000000000000000000u64); }
        rewrite((if v < 10000000000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        close();
    }
}

theorem decimal_length_eq_8(v: uint64) {
    requires 10000000u64 <= v;
    requires v < 100000000u64;
    ensures stdio::decimal_length(v) == 8u64 by {
        have not (v < 10u64) by { apply(integer::uint64_le_trans(10u64, 10000000u64, v)); }
        have not (v < 100u64) by { apply(integer::uint64_le_trans(100u64, 10000000u64, v)); }
        have not (v < 1000u64) by { apply(integer::uint64_le_trans(1000u64, 10000000u64, v)); }
        have not (v < 10000u64) by { apply(integer::uint64_le_trans(10000u64, 10000000u64, v)); }
        have not (v < 100000u64) by { apply(integer::uint64_le_trans(100000u64, 10000000u64, v)); }
        have not (v < 1000000u64) by { apply(integer::uint64_le_trans(1000000u64, 10000000u64, v)); }
        have not (v < 10000000u64) by { close(); }
        have v < 100000000u64 by { close(); }
        have v < 1000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 100000000u64, 1000000000u64)); }
        have v < 10000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 100000000u64, 10000000000u64)); }
        have v < 100000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 100000000u64, 100000000000u64)); }
        have v < 1000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 100000000u64, 1000000000000u64)); }
        have v < 10000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 100000000u64, 10000000000000u64)); }
        have v < 100000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 100000000u64, 100000000000000u64)); }
        have v < 1000000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 100000000u64, 1000000000000000u64)); }
        have v < 10000000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 100000000u64, 10000000000000000u64)); }
        have v < 100000000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 100000000u64, 100000000000000000u64)); }
        have v < 1000000000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 100000000u64, 1000000000000000000u64)); }
        have v < 10000000000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 100000000u64, 10000000000000000000u64)); }
        reveal(stdio::decimal_length(v));
        rewrite(stdio::decimal_length(v), (
            1u64
             + (if v < 10u64 { 0u64 } else { 1u64 })
             + (if v < 100u64 { 0u64 } else { 1u64 })
             + (if v < 1000u64 { 0u64 } else { 1u64 })
             + (if v < 10000u64 { 0u64 } else { 1u64 })
             + (if v < 100000u64 { 0u64 } else { 1u64 })
             + (if v < 1000000u64 { 0u64 } else { 1u64 })
             + (if v < 10000000u64 { 0u64 } else { 1u64 })
             + (if v < 100000000u64 { 0u64 } else { 1u64 })
             + (if v < 1000000000u64 { 0u64 } else { 1u64 })
             + (if v < 10000000000u64 { 0u64 } else { 1u64 })
             + (if v < 100000000000u64 { 0u64 } else { 1u64 })
             + (if v < 1000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 10000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 100000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 1000000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 10000000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 100000000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 1000000000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 10000000000000000000u64 { 0u64 } else { 1u64 })
        ) as uint64);
        have (if v < 10u64 { 0u64 } else { 1u64 }) == 1u64 by { deduce(not (v < 10u64)); }
        rewrite((if v < 10u64 { 0u64 } else { 1u64 }), 1u64);
        have (if v < 100u64 { 0u64 } else { 1u64 }) == 1u64 by { deduce(not (v < 100u64)); }
        rewrite((if v < 100u64 { 0u64 } else { 1u64 }), 1u64);
        have (if v < 1000u64 { 0u64 } else { 1u64 }) == 1u64 by { deduce(not (v < 1000u64)); }
        rewrite((if v < 1000u64 { 0u64 } else { 1u64 }), 1u64);
        have (if v < 10000u64 { 0u64 } else { 1u64 }) == 1u64 by { deduce(not (v < 10000u64)); }
        rewrite((if v < 10000u64 { 0u64 } else { 1u64 }), 1u64);
        have (if v < 100000u64 { 0u64 } else { 1u64 }) == 1u64 by { deduce(not (v < 100000u64)); }
        rewrite((if v < 100000u64 { 0u64 } else { 1u64 }), 1u64);
        have (if v < 1000000u64 { 0u64 } else { 1u64 }) == 1u64 by { deduce(not (v < 1000000u64)); }
        rewrite((if v < 1000000u64 { 0u64 } else { 1u64 }), 1u64);
        have (if v < 10000000u64 { 0u64 } else { 1u64 }) == 1u64 by { deduce(not (v < 10000000u64)); }
        rewrite((if v < 10000000u64 { 0u64 } else { 1u64 }), 1u64);
        have (if v < 100000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 100000000u64); }
        rewrite((if v < 100000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 1000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 1000000000u64); }
        rewrite((if v < 1000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 10000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 10000000000u64); }
        rewrite((if v < 10000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 100000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 100000000000u64); }
        rewrite((if v < 100000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 1000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 1000000000000u64); }
        rewrite((if v < 1000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 10000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 10000000000000u64); }
        rewrite((if v < 10000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 100000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 100000000000000u64); }
        rewrite((if v < 100000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 1000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 1000000000000000u64); }
        rewrite((if v < 1000000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 10000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 10000000000000000u64); }
        rewrite((if v < 10000000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 100000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 100000000000000000u64); }
        rewrite((if v < 100000000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 1000000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 1000000000000000000u64); }
        rewrite((if v < 1000000000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 10000000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 10000000000000000000u64); }
        rewrite((if v < 10000000000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        close();
    }
}

theorem decimal_length_eq_9(v: uint64) {
    requires 100000000u64 <= v;
    requires v < 1000000000u64;
    ensures stdio::decimal_length(v) == 9u64 by {
        have not (v < 10u64) by { apply(integer::uint64_le_trans(10u64, 100000000u64, v)); }
        have not (v < 100u64) by { apply(integer::uint64_le_trans(100u64, 100000000u64, v)); }
        have not (v < 1000u64) by { apply(integer::uint64_le_trans(1000u64, 100000000u64, v)); }
        have not (v < 10000u64) by { apply(integer::uint64_le_trans(10000u64, 100000000u64, v)); }
        have not (v < 100000u64) by { apply(integer::uint64_le_trans(100000u64, 100000000u64, v)); }
        have not (v < 1000000u64) by { apply(integer::uint64_le_trans(1000000u64, 100000000u64, v)); }
        have not (v < 10000000u64) by { apply(integer::uint64_le_trans(10000000u64, 100000000u64, v)); }
        have not (v < 100000000u64) by { close(); }
        have v < 1000000000u64 by { close(); }
        have v < 10000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 1000000000u64, 10000000000u64)); }
        have v < 100000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 1000000000u64, 100000000000u64)); }
        have v < 1000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 1000000000u64, 1000000000000u64)); }
        have v < 10000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 1000000000u64, 10000000000000u64)); }
        have v < 100000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 1000000000u64, 100000000000000u64)); }
        have v < 1000000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 1000000000u64, 1000000000000000u64)); }
        have v < 10000000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 1000000000u64, 10000000000000000u64)); }
        have v < 100000000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 1000000000u64, 100000000000000000u64)); }
        have v < 1000000000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 1000000000u64, 1000000000000000000u64)); }
        have v < 10000000000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 1000000000u64, 10000000000000000000u64)); }
        reveal(stdio::decimal_length(v));
        rewrite(stdio::decimal_length(v), (
            1u64
             + (if v < 10u64 { 0u64 } else { 1u64 })
             + (if v < 100u64 { 0u64 } else { 1u64 })
             + (if v < 1000u64 { 0u64 } else { 1u64 })
             + (if v < 10000u64 { 0u64 } else { 1u64 })
             + (if v < 100000u64 { 0u64 } else { 1u64 })
             + (if v < 1000000u64 { 0u64 } else { 1u64 })
             + (if v < 10000000u64 { 0u64 } else { 1u64 })
             + (if v < 100000000u64 { 0u64 } else { 1u64 })
             + (if v < 1000000000u64 { 0u64 } else { 1u64 })
             + (if v < 10000000000u64 { 0u64 } else { 1u64 })
             + (if v < 100000000000u64 { 0u64 } else { 1u64 })
             + (if v < 1000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 10000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 100000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 1000000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 10000000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 100000000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 1000000000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 10000000000000000000u64 { 0u64 } else { 1u64 })
        ) as uint64);
        have (if v < 10u64 { 0u64 } else { 1u64 }) == 1u64 by { deduce(not (v < 10u64)); }
        rewrite((if v < 10u64 { 0u64 } else { 1u64 }), 1u64);
        have (if v < 100u64 { 0u64 } else { 1u64 }) == 1u64 by { deduce(not (v < 100u64)); }
        rewrite((if v < 100u64 { 0u64 } else { 1u64 }), 1u64);
        have (if v < 1000u64 { 0u64 } else { 1u64 }) == 1u64 by { deduce(not (v < 1000u64)); }
        rewrite((if v < 1000u64 { 0u64 } else { 1u64 }), 1u64);
        have (if v < 10000u64 { 0u64 } else { 1u64 }) == 1u64 by { deduce(not (v < 10000u64)); }
        rewrite((if v < 10000u64 { 0u64 } else { 1u64 }), 1u64);
        have (if v < 100000u64 { 0u64 } else { 1u64 }) == 1u64 by { deduce(not (v < 100000u64)); }
        rewrite((if v < 100000u64 { 0u64 } else { 1u64 }), 1u64);
        have (if v < 1000000u64 { 0u64 } else { 1u64 }) == 1u64 by { deduce(not (v < 1000000u64)); }
        rewrite((if v < 1000000u64 { 0u64 } else { 1u64 }), 1u64);
        have (if v < 10000000u64 { 0u64 } else { 1u64 }) == 1u64 by { deduce(not (v < 10000000u64)); }
        rewrite((if v < 10000000u64 { 0u64 } else { 1u64 }), 1u64);
        have (if v < 100000000u64 { 0u64 } else { 1u64 }) == 1u64 by { deduce(not (v < 100000000u64)); }
        rewrite((if v < 100000000u64 { 0u64 } else { 1u64 }), 1u64);
        have (if v < 1000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 1000000000u64); }
        rewrite((if v < 1000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 10000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 10000000000u64); }
        rewrite((if v < 10000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 100000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 100000000000u64); }
        rewrite((if v < 100000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 1000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 1000000000000u64); }
        rewrite((if v < 1000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 10000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 10000000000000u64); }
        rewrite((if v < 10000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 100000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 100000000000000u64); }
        rewrite((if v < 100000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 1000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 1000000000000000u64); }
        rewrite((if v < 1000000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 10000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 10000000000000000u64); }
        rewrite((if v < 10000000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 100000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 100000000000000000u64); }
        rewrite((if v < 100000000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 1000000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 1000000000000000000u64); }
        rewrite((if v < 1000000000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 10000000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 10000000000000000000u64); }
        rewrite((if v < 10000000000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        close();
    }
}

theorem decimal_length_eq_10(v: uint64) {
    requires 1000000000u64 <= v;
    requires v < 10000000000u64;
    ensures stdio::decimal_length(v) == 10u64 by {
        have not (v < 10u64) by { apply(integer::uint64_le_trans(10u64, 1000000000u64, v)); }
        have not (v < 100u64) by { apply(integer::uint64_le_trans(100u64, 1000000000u64, v)); }
        have not (v < 1000u64) by { apply(integer::uint64_le_trans(1000u64, 1000000000u64, v)); }
        have not (v < 10000u64) by { apply(integer::uint64_le_trans(10000u64, 1000000000u64, v)); }
        have not (v < 100000u64) by { apply(integer::uint64_le_trans(100000u64, 1000000000u64, v)); }
        have not (v < 1000000u64) by { apply(integer::uint64_le_trans(1000000u64, 1000000000u64, v)); }
        have not (v < 10000000u64) by { apply(integer::uint64_le_trans(10000000u64, 1000000000u64, v)); }
        have not (v < 100000000u64) by { apply(integer::uint64_le_trans(100000000u64, 1000000000u64, v)); }
        have not (v < 1000000000u64) by { close(); }
        have v < 10000000000u64 by { close(); }
        have v < 100000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 10000000000u64, 100000000000u64)); }
        have v < 1000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 10000000000u64, 1000000000000u64)); }
        have v < 10000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 10000000000u64, 10000000000000u64)); }
        have v < 100000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 10000000000u64, 100000000000000u64)); }
        have v < 1000000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 10000000000u64, 1000000000000000u64)); }
        have v < 10000000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 10000000000u64, 10000000000000000u64)); }
        have v < 100000000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 10000000000u64, 100000000000000000u64)); }
        have v < 1000000000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 10000000000u64, 1000000000000000000u64)); }
        have v < 10000000000000000000u64 by { apply(integer::uint64_lt_of_lt_of_le(v, 10000000000u64, 10000000000000000000u64)); }
        reveal(stdio::decimal_length(v));
        rewrite(stdio::decimal_length(v), (
            1u64
             + (if v < 10u64 { 0u64 } else { 1u64 })
             + (if v < 100u64 { 0u64 } else { 1u64 })
             + (if v < 1000u64 { 0u64 } else { 1u64 })
             + (if v < 10000u64 { 0u64 } else { 1u64 })
             + (if v < 100000u64 { 0u64 } else { 1u64 })
             + (if v < 1000000u64 { 0u64 } else { 1u64 })
             + (if v < 10000000u64 { 0u64 } else { 1u64 })
             + (if v < 100000000u64 { 0u64 } else { 1u64 })
             + (if v < 1000000000u64 { 0u64 } else { 1u64 })
             + (if v < 10000000000u64 { 0u64 } else { 1u64 })
             + (if v < 100000000000u64 { 0u64 } else { 1u64 })
             + (if v < 1000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 10000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 100000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 1000000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 10000000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 100000000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 1000000000000000000u64 { 0u64 } else { 1u64 })
             + (if v < 10000000000000000000u64 { 0u64 } else { 1u64 })
        ) as uint64);
        have (if v < 10u64 { 0u64 } else { 1u64 }) == 1u64 by { deduce(not (v < 10u64)); }
        rewrite((if v < 10u64 { 0u64 } else { 1u64 }), 1u64);
        have (if v < 100u64 { 0u64 } else { 1u64 }) == 1u64 by { deduce(not (v < 100u64)); }
        rewrite((if v < 100u64 { 0u64 } else { 1u64 }), 1u64);
        have (if v < 1000u64 { 0u64 } else { 1u64 }) == 1u64 by { deduce(not (v < 1000u64)); }
        rewrite((if v < 1000u64 { 0u64 } else { 1u64 }), 1u64);
        have (if v < 10000u64 { 0u64 } else { 1u64 }) == 1u64 by { deduce(not (v < 10000u64)); }
        rewrite((if v < 10000u64 { 0u64 } else { 1u64 }), 1u64);
        have (if v < 100000u64 { 0u64 } else { 1u64 }) == 1u64 by { deduce(not (v < 100000u64)); }
        rewrite((if v < 100000u64 { 0u64 } else { 1u64 }), 1u64);
        have (if v < 1000000u64 { 0u64 } else { 1u64 }) == 1u64 by { deduce(not (v < 1000000u64)); }
        rewrite((if v < 1000000u64 { 0u64 } else { 1u64 }), 1u64);
        have (if v < 10000000u64 { 0u64 } else { 1u64 }) == 1u64 by { deduce(not (v < 10000000u64)); }
        rewrite((if v < 10000000u64 { 0u64 } else { 1u64 }), 1u64);
        have (if v < 100000000u64 { 0u64 } else { 1u64 }) == 1u64 by { deduce(not (v < 100000000u64)); }
        rewrite((if v < 100000000u64 { 0u64 } else { 1u64 }), 1u64);
        have (if v < 1000000000u64 { 0u64 } else { 1u64 }) == 1u64 by { deduce(not (v < 1000000000u64)); }
        rewrite((if v < 1000000000u64 { 0u64 } else { 1u64 }), 1u64);
        have (if v < 10000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 10000000000u64); }
        rewrite((if v < 10000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 100000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 100000000000u64); }
        rewrite((if v < 100000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 1000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 1000000000000u64); }
        rewrite((if v < 1000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 10000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 10000000000000u64); }
        rewrite((if v < 10000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 100000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 100000000000000u64); }
        rewrite((if v < 100000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 1000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 1000000000000000u64); }
        rewrite((if v < 1000000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 10000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 10000000000000000u64); }
        rewrite((if v < 10000000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 100000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 100000000000000000u64); }
        rewrite((if v < 100000000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 1000000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 1000000000000000000u64); }
        rewrite((if v < 1000000000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        have (if v < 10000000000000000000u64 { 0u64 } else { 1u64 }) == 0u64 by { deduce(v < 10000000000000000000u64); }
        rewrite((if v < 10000000000000000000u64 { 0u64 } else { 1u64 }), 0u64);
        close();
    }
}

// Where `k` names one of `v`'s digits, the power of ten that selects it is
// not zero, so the digit's division by it has a value.
theorem decimal_digit_power_nonzero(v: uint64, k: uint64) {
    requires k < stdio::decimal_length(v);
    ensures stdio::pow10(stdio::decimal_length(v) - 1u64 - k) != 0u64 by {
        have stdio::decimal_length(v) <= 20u64 by {
            reveal(stdio::decimal_length(v));
            close();
        }
        have (stdio::decimal_length(v) - 1u64 - k) as uint64 < 20u64 by { close(); }
        apply(stdio::pow10_nonzero(stdio::decimal_length(v) - 1u64 - k));
    }
}

// The `k`th digit of an `n`-digit value; for a known `n` and `k`, `pow10_e`
// gives the power of ten it divides by.
theorem decimal_digit_of_length(v: uint64, n: uint64, k: uint64) {
    requires stdio::decimal_length(v) == n;
    requires k < n;
    ensures stdio::decimal_digit(v, k) == (48u64 + v / stdio::pow10(n - 1u64 - k) % 10u64) as uint8 by {
        reveal(stdio::decimal_digit(v, k));
        rewrite(stdio::decimal_digit(v, k),
            if k < stdio::decimal_length(v) {
                (48u64 + v / stdio::pow10(stdio::decimal_length(v) - 1u64 - k) % 10u64) as uint8
            } else { 48u8 }
        );
        rewrite(stdio::decimal_length(v), n);
        deduce(k < n);
    }
}

// The ASCII base plus a decimal remainder stays in the byte range.
theorem decimal_remainder_byte_lower_bound(q: uint64) {
    ensures 48u8 <= ((48u64 + q % 10u64) as uint8) by {
        apply(integer::uint64_remainder_to_integer(q, 10u64));
        apply(integer::positive_divisor_remainder_upper(to_integer(q), 10));
        have to_integer(q % 10u64) <= 9 by {
            rewrite(to_integer(q % 10u64), truncating_remainder(to_integer(q), 10));
            close();
        }
        have 0 <= to_integer(q % 10u64) by { close(); }
        have to_integer(48u64) + to_integer(q % 10u64) <= 57 by {
            deduce(to_integer(q % 10u64) <= 9);
        }
        apply(integer::uint64_add_to_integer(48u64, q % 10u64));
        have 48 <= to_integer(48u64 + q % 10u64) by {
            rewrite(to_integer(48u64 + q % 10u64), to_integer(48u64) + to_integer(q % 10u64));
            deduce(0 <= to_integer(q % 10u64));
        }
        have to_integer(48u64 + q % 10u64) <= 57 by {
            rewrite(to_integer(48u64 + q % 10u64), to_integer(48u64) + to_integer(q % 10u64));
            close();
        }
        have to_integer((48u64 + q % 10u64) as uint8) == to_integer(48u64 + q % 10u64) by {
            deduce(48 <= to_integer(48u64 + q % 10u64), to_integer(48u64 + q % 10u64) <= 57);
        }
        have 48 <= to_integer((48u64 + q % 10u64) as uint8) by {
            rewrite(to_integer((48u64 + q % 10u64) as uint8), to_integer(48u64 + q % 10u64));
            close();
        }
        deduce(48 <= to_integer((48u64 + q % 10u64) as uint8));
    }
}

// Every digit is a character from '0' up, so none is the terminator.
theorem decimal_digit_lower_bound(v: uint64, k: uint64) {
    ensures 48u8 <= stdio::decimal_digit(v, k) by {
        if k < stdio::decimal_length(v) {
            apply(stdio::decimal_digit_power_nonzero(v, k));
            apply(stdio::decimal_digit_of_length(v, stdio::decimal_length(v), k));
            rewrite(stdio::decimal_digit(v, k), (48u64 + v / stdio::pow10(stdio::decimal_length(v) - 1u64 - k) % 10u64) as uint8);
            apply(stdio::decimal_remainder_byte_lower_bound(v / stdio::pow10(stdio::decimal_length(v) - 1u64 - k)));
        } else {
            reveal(stdio::decimal_digit(v, k));
            rewrite(stdio::decimal_digit(v, k),
                if k < stdio::decimal_length(v) {
                    (48u64 + v / stdio::pow10(stdio::decimal_length(v) - 1u64 - k) % 10u64) as uint8
                } else { 48u8 }
            );
            deduce(not (k < stdio::decimal_length(v)));
        }
    }
}

theorem padded_digit_lower_bound(v: uint64, width: uint64, k: uint64) {
    ensures 48u8 <= stdio::padded_digit(v, width, 48u8, k) by {
        reveal(stdio::padded_digit(v, width, 48u8, k));
        rewrite(stdio::padded_digit(v, width, 48u8, k),
            if to_integer(k) < to_integer(stdio::padded_length(v, width) - stdio::decimal_length(v)) {
                48u8
            } else {
                stdio::decimal_digit(v, k - (stdio::padded_length(v, width) - stdio::decimal_length(v)))
            }
        );
        if to_integer(k) < to_integer(stdio::padded_length(v, width) - stdio::decimal_length(v)) {
            have (if to_integer(k) < to_integer(stdio::padded_length(v, width) - stdio::decimal_length(v)) { 48u8 } else { stdio::decimal_digit(v, k - (stdio::padded_length(v, width) - stdio::decimal_length(v))) }) == 48u8 by {
                deduce(to_integer(k) < to_integer(stdio::padded_length(v, width) - stdio::decimal_length(v)));
            }
            rewrite((if to_integer(k) < to_integer(stdio::padded_length(v, width) - stdio::decimal_length(v)) { 48u8 } else { stdio::decimal_digit(v, k - (stdio::padded_length(v, width) - stdio::decimal_length(v))) }), 48u8);
            close();
        } else {
            apply(stdio::decimal_digit_lower_bound(v, k - (stdio::padded_length(v, width) - stdio::decimal_length(v))));
            deduce(not (to_integer(k) < to_integer(stdio::padded_length(v, width) - stdio::decimal_length(v))), 48u8 <= stdio::decimal_digit(v, k - (stdio::padded_length(v, width) - stdio::decimal_length(v))));
        }
    }
}

// Formatted output, as `printf` and `fprintf` write it (C11 7.21.6.1), from
// a format of ordinary characters, `%%`, and the integer conversions `%d`,
// `%i` and `%u`, each with an optional `0` flag, a field width of at most
// four digits, and an `l` or `ll` length modifier. Each function reads `remaining`
// bytes of the format `s` at `k`, the variable arguments `args` not yet
// converted, first one first, and the state of the format at `k`: in
// ordinary text, or inside a conversion specification after its `%`.
spec enum FormatState {
    Text,
    // The `0` flag (`1u64` when present), the number of field-width digits
    // read, and the number of `l` length modifiers. The width is read from
    // its digits at the conversion, `field_width`, so a step of the format
    // does no arithmetic on its bytes.
    Directive(uint64, uint64, uint64),
}

// The field width written by the `digits` decimal digits of `s` at `j`.
function field_width(s: uint8[], j: uint64, digits: int32) -> uint64
    decreases digits
{
    if digits <= 0 {
        0u64
    } else {
        stdio::field_width(s, j, digits - 1) * 10u64 + (s[j + digits as uint64 - 1u64] - 48u8) as uint64
    }
}

// Whether an argument is negative, and the magnitude of its value, exact
// even for the least value of its type.
function argument_negative(arg: VarArg) -> Bool {
    match arg {
        VarArg::Int(value) => value < 0,
        VarArg::UInt(value) => false,
        VarArg::Long(value) => value < 0i64,
        VarArg::CharPtr(p) => false,
        VarArg::ULong(value) => false,
    }
}

function argument_magnitude(arg: VarArg) -> uint64 {
    match arg {
        VarArg::Int(value) => stdio::magnitude(value),
        VarArg::UInt(value) => value as uint64,
        VarArg::Long(value) =>
            if value < 0i64 { 18446744073709551615u64 - value as uint64 + 1u64 } else { value as uint64 },
        VarArg::CharPtr(p) => 0u64,
        VarArg::ULong(value) => value,
    }
}

// The characters an integer conversion writes for a value with sign
// `negative` and magnitude `v`, in a field of `width`: a `'-'` for a
// negative value, then the digits. A field wider than that is filled on
// the left with spaces, or, with the `0` flag (`zero == 1u64`), with `'0'`s
// after the sign.
function number_length(negative: Bool, v: uint64) -> uint64 {
    if negative { 1u64 + stdio::decimal_length(v) } else { stdio::decimal_length(v) }
}

function field_length(negative: Bool, v: uint64, width: uint64) -> uint64 {
    if stdio::number_length(negative, v) < width { width } else { stdio::number_length(negative, v) }
}

function field_char(negative: Bool, v: uint64, width: uint64, zero: uint64, k: uint64) -> uint8 {
    if zero == 1u64 {
        if negative {
            if k == 0u64 {
                45u8
            } else {
                if k < 1u64 + (stdio::field_length(negative, v, width) - stdio::number_length(negative, v)) {
                    48u8
                } else {
                    stdio::decimal_digit(v, k - (stdio::field_length(negative, v, width) - stdio::decimal_length(v)))
                }
            }
        } else {
            stdio::padded_digit(v, width, 48u8, k)
        }
    } else {
        if k < stdio::field_length(negative, v, width) - stdio::number_length(negative, v) {
            32u8
        } else {
            if negative {
                if k == stdio::field_length(negative, v, width) - stdio::number_length(negative, v) {
                    45u8
                } else {
                    stdio::decimal_digit(v, k - (stdio::field_length(negative, v, width) - stdio::decimal_length(v)))
                }
            } else {
                stdio::padded_digit(v, width, 32u8, k)
            }
        }
    }
}

// The characters of a field from its `k`th, `remaining` of them.
function field_output(negative: Bool, v: uint64, width: uint64, zero: uint64, k: uint64, remaining: int32) -> List<uint8>
    decreases remaining
{
    if remaining <= 0 {
        List<uint8>::Nil
    } else {
        List<uint8>::Cons(stdio::field_char(negative, v, width, zero, k),
            stdio::field_output(negative, v, width, zero, k + 1u64, remaining - 1))
    }
}

// The characters a conversion writes for `arg`, and how many.
function argument_output(arg: VarArg, width: uint64, zero: uint64) -> List<uint8> {
    stdio::field_output(stdio::argument_negative(arg), stdio::argument_magnitude(arg), width, zero, 0u64,
        stdio::field_length(stdio::argument_negative(arg), stdio::argument_magnitude(arg), width) as int32)
}

function argument_length(arg: VarArg, width: uint64) -> int32 {
    stdio::field_length(stdio::argument_negative(arg), stdio::argument_magnitude(arg), width) as int32
}

// Whether the format is one Click models and the arguments match its
// conversions: `%d` and `%i` read an `int`, or with `l` or `ll` a `long`
// or `long long`; `%u` reads the unsigned type of the same rank. Both
// `long` types are 64 bits wide. Arguments after those the format
// converts are evaluated and ignored (C11 7.21.6.1p2).
function format_accepts(s: uint8[], k: uint64, remaining: int32, args: List<VarArg>, state: FormatState) -> Bool
    decreases remaining
{
    if remaining <= 0 {
        match state {
            FormatState::Text => true,
            FormatState::Directive(zero, digits, longs) => false,
        }
    } else {
        match state {
            FormatState::Text =>
                if s[k] == 37u8 {
                    stdio::format_accepts(s, k + 1u64, remaining - 1, args, FormatState::Directive(0u64, 0u64, 0u64))
                } else {
                    stdio::format_accepts(s, k + 1u64, remaining - 1, args, FormatState::Text)
                },
            FormatState::Directive(zero, digits, longs) =>
                if s[k] == 37u8 {
                    if zero == 0u64 and digits == 0u64 and longs == 0u64 {
                        stdio::format_accepts(s, k + 1u64, remaining - 1, args, FormatState::Text)
                    } else {
                        false
                    }
                } else {
                    if s[k] == 48u8 and digits == 0u64 {
                        if longs == 0u64 {
                            stdio::format_accepts(s, k + 1u64, remaining - 1, args, FormatState::Directive(1u64, digits, longs))
                        } else {
                            false
                        }
                    } else {
                        if s[k] >= 48u8 and s[k] <= 57u8 {
                            if longs == 0u64 and digits < 4u64 {
                                stdio::format_accepts(s, k + 1u64, remaining - 1, args, FormatState::Directive(zero, digits + 1u64, longs))
                            } else {
                                false
                            }
                        } else {
                            if s[k] == 108u8 {
                                if longs < 2u64 {
                                    stdio::format_accepts(s, k + 1u64, remaining - 1, args, FormatState::Directive(zero, digits, longs + 1u64))
                                } else {
                                    false
                                }
                            } else {
                                match args {
                                    List::Nil => false,
                                    List::Cons(arg, rest) => match arg {
                                        VarArg::Int(value) =>
                                            if s[k] == 100u8 or s[k] == 105u8 {
                                                if longs == 0u64 {
                                                    stdio::format_accepts(s, k + 1u64, remaining - 1, rest, FormatState::Text)
                                                } else {
                                                    false
                                                }
                                            } else {
                                                false
                                            },
                                        VarArg::UInt(value) =>
                                            if s[k] == 117u8 and longs == 0u64 {
                                                stdio::format_accepts(s, k + 1u64, remaining - 1, rest, FormatState::Text)
                                            } else {
                                                false
                                            },
                                        VarArg::Long(value) =>
                                            if s[k] == 100u8 or s[k] == 105u8 {
                                                if longs > 0u64 {
                                                    stdio::format_accepts(s, k + 1u64, remaining - 1, rest, FormatState::Text)
                                                } else {
                                                    false
                                                }
                                            } else {
                                                false
                                            },
                                        VarArg::CharPtr(p) => false,
                                        VarArg::ULong(value) =>
                                            if s[k] == 117u8 and longs > 0u64 {
                                                stdio::format_accepts(s, k + 1u64, remaining - 1, rest, FormatState::Text)
                                            } else {
                                                false
                                            },
                                    },
                                }
                            }
                        }
                    }
                },
        }
    }
}

// The characters written, for a format `format_accepts` accepts.
function format_output(s: uint8[], k: uint64, remaining: int32, args: List<VarArg>, state: FormatState) -> List<uint8>
    decreases remaining
{
    if remaining <= 0 {
        List<uint8>::Nil
    } else {
        match state {
            FormatState::Text =>
                if s[k] == 37u8 {
                    stdio::format_output(s, k + 1u64, remaining - 1, args, FormatState::Directive(0u64, 0u64, 0u64))
                } else {
                    List<uint8>::Cons(s[k], stdio::format_output(s, k + 1u64, remaining - 1, args, FormatState::Text))
                },
            FormatState::Directive(zero, digits, longs) =>
                if s[k] == 37u8 {
                    List<uint8>::Cons(37u8, stdio::format_output(s, k + 1u64, remaining - 1, args, FormatState::Text))
                } else {
                    if s[k] == 48u8 and digits == 0u64 {
                        stdio::format_output(s, k + 1u64, remaining - 1, args, FormatState::Directive(1u64, digits, longs))
                    } else {
                        if s[k] >= 48u8 and s[k] <= 57u8 {
                            stdio::format_output(s, k + 1u64, remaining - 1, args, FormatState::Directive(zero, digits + 1u64, longs))
                        } else {
                            if s[k] == 108u8 {
                                stdio::format_output(s, k + 1u64, remaining - 1, args, FormatState::Directive(zero, digits, longs + 1u64))
                            } else {
                                match args {
                                    List::Nil => List<uint8>::Nil,
                                    List::Cons(arg, rest) => list::append(
                                        stdio::argument_output(arg, stdio::field_width(s, k - longs - digits, digits as int32), zero),
                                        stdio::format_output(s, k + 1u64, remaining - 1, rest, FormatState::Text)),
                                }
                            }
                        }
                    }
                },
        }
    }
}

// `count` plus the number of characters written, for a format
// `format_accepts` accepts. The count is carried along, so each step adds
// to a known value.
function format_length(s: uint8[], k: uint64, remaining: int32, args: List<VarArg>, state: FormatState, count: int32) -> int32
    decreases remaining
{
    if remaining <= 0 {
        count
    } else {
        match state {
            FormatState::Text =>
                if s[k] == 37u8 {
                    stdio::format_length(s, k + 1u64, remaining - 1, args, FormatState::Directive(0u64, 0u64, 0u64), count)
                } else {
                    stdio::format_length(s, k + 1u64, remaining - 1, args, FormatState::Text, count + 1)
                },
            FormatState::Directive(zero, digits, longs) =>
                if s[k] == 37u8 {
                    stdio::format_length(s, k + 1u64, remaining - 1, args, FormatState::Text, count + 1)
                } else {
                    if s[k] == 48u8 and digits == 0u64 {
                        stdio::format_length(s, k + 1u64, remaining - 1, args, FormatState::Directive(1u64, digits, longs), count)
                    } else {
                        if s[k] >= 48u8 and s[k] <= 57u8 {
                            stdio::format_length(s, k + 1u64, remaining - 1, args, FormatState::Directive(zero, digits + 1u64, longs), count)
                        } else {
                            if s[k] == 108u8 {
                                stdio::format_length(s, k + 1u64, remaining - 1, args, FormatState::Directive(zero, digits, longs + 1u64), count)
                            } else {
                                match args {
                                    List::Nil => count,
                                    List::Cons(arg, rest) => stdio::format_length(s, k + 1u64, remaining - 1, rest,
                                        FormatState::Text,
                                        count + stdio::argument_length(arg, stdio::field_width(s, k - longs - digits, digits as int32))),
                                }
                            }
                        }
                    }
                },
        }
    }
}
// Buffer formatting. Keep string addresses in the plan and read their
// bytes only in the postcondition, where the memory state is explicit.
spec enum PrintField {
    Invalid,
    Byte(uint8),
    Unsigned(uint32, uint64, uint64),
    Number(VarArg, uint64, uint64),
    String(uint8*, uint64),
}

function string_arg(args: List<VarArg>, i: int32) -> uint8* decreases args {
    match args {
        List::Nil => 0,
        List::Cons(arg, rest) => match arg {
            VarArg::CharPtr(p) => if i == 0 { p } else { stdio::string_arg(rest, i - 1) },
            VarArg::Int(_) => stdio::string_arg(rest, i),
            VarArg::UInt(_) => stdio::string_arg(rest, i),
            VarArg::Long(_) => stdio::string_arg(rest, i),
            VarArg::ULong(_) => stdio::string_arg(rest, i),
        },
    }
}

function string_size(lengths: List<uint64>, i: int32) -> uint64 decreases i {
    match lengths {
        List::Nil => 0u64,
        List::Cons(n, rest) => if i > 0 { stdio::string_size(rest, i - 1) } else { n },
    }
}

function invalid_format() -> List<PrintField> {
    List::Cons(PrintField::Invalid, List<PrintField>::Nil)
}

function conversion(c: uint8, arg: VarArg, width: uint64, zero: uint64) -> PrintField {
    match arg {
        VarArg::Int(v) =>
            if c == 99u8 and width == 0u64 and zero == 0u64 {
                PrintField::Byte(v as uint8)
            } else {
                if c == 100u8 or c == 105u8 { PrintField::Number(arg, width, zero) }
                else { PrintField::Invalid }
            },
        VarArg::UInt(v) => if c == 117u8 { PrintField::Unsigned(v, width, zero) } else { PrintField::Invalid },
        VarArg::Long(_) => PrintField::Invalid,
        VarArg::ULong(_) => PrintField::Invalid,
        VarArg::CharPtr(_) => PrintField::Invalid,
    }
}

function buffer_fields(s: uint8[], k: uint64, remaining: int32, args: List<VarArg>,
        lengths: List<uint64>, count: int32, directive: Bool, width: uint64, zero: uint64)
    -> List<PrintField> decreases remaining
{
    if remaining <= 0 {
        if directive or count != 0 { stdio::invalid_format() } else {
            match args {
                List::Nil => match lengths {
                    List::Nil => List<PrintField>::Nil,
                    List::Cons(_, unused) => stdio::invalid_format(),
                },
                List::Cons(_, unused) => stdio::invalid_format(),
            }
        }
    } else {
        if not directive {
            if s[k] == 37u8 {
                stdio::buffer_fields(s, k + 1u64, remaining - 1, args, lengths, count, true, 0u64, 0u64)
            } else {
                List::Cons(PrintField::Byte(s[k]),
                    stdio::buffer_fields(s, k + 1u64, remaining - 1, args, lengths, count, false, 0u64, 0u64))
            }
        } else {
            if s[k] >= 48u8 and s[k] <= 57u8 {
                if width > 4096u64 { stdio::invalid_format() } else {
                    stdio::buffer_fields(s, k + 1u64, remaining - 1, args, lengths, count, true,
                        width * 10u64 + (s[k] - 48u8) as uint64,
                        if width == 0u64 and s[k] == 48u8 { 1u64 } else { zero })
                }
            } else {
                if width > 4096u64 { stdio::invalid_format() } else {
                    if s[k] == 37u8 and width == 0u64 and zero == 0u64 {
                        List::Cons(PrintField::Byte(37u8),
                            stdio::buffer_fields(s, k + 1u64, remaining - 1, args, lengths, count, false, 0u64, 0u64))
                    } else {
                        match args {
                            List::Nil => stdio::invalid_format(),
                            List::Cons(arg, rest) =>
                                if s[k] == 115u8 and width == 0u64 and zero == 0u64 and count > 0 {
                                    match lengths {
                                        List::Nil => stdio::invalid_format(),
                                        List::Cons(n, tail) => List::Cons(
                                            match arg {
                                                VarArg::CharPtr(p) => if n <= 2147483647u64 { PrintField::String(p, n) } else { PrintField::Invalid },
                                                VarArg::Int(_) => PrintField::Invalid,
                                                VarArg::UInt(_) => PrintField::Invalid,
                                                VarArg::Long(_) => PrintField::Invalid,
                                                VarArg::ULong(_) => PrintField::Invalid,
                                            },
                                            stdio::buffer_fields(s, k + 1u64, remaining - 1, rest, tail, count - 1, false, 0u64, 0u64)),
                                    }
                                } else {
                                    List::Cons(stdio::conversion(s[k], arg, width, zero),
                                        stdio::buffer_fields(s, k + 1u64, remaining - 1, rest, lengths, count, false, 0u64, 0u64))
                                },
                        }
                    }
                }
            }
        }
    }
}

function print_length(f: PrintField) -> uint64 {
    match f {
        PrintField::Invalid => 2147483648u64,
        PrintField::Byte(_) => 1u64,
        PrintField::Unsigned(v, width, _) => if width == 0u64 { stdio::decimal_length(v as uint64) } else { stdio::field_length(false, v as uint64, width) },
        PrintField::Number(arg, width, _) => stdio::field_length(stdio::argument_negative(arg), stdio::argument_magnitude(arg), width),
        PrintField::String(_, n) => n,
    }
}

function output_size(fields: List<PrintField>) -> uint64 decreases fields {
    match fields {
        List::Nil => 0u64,
        List::Cons(f, rest) => stdio::print_length(f) + stdio::output_size(rest),
    }
}

// A byte is either rendered from a value, or copied from a borrowed
// string. A pure function of a pointer must not fetch its contents.
spec enum PrintByte {
    Rendered(uint8),
    Copy(uint8*, uint64),
}

function output_byte(fields: List<PrintField>, k: uint64) -> PrintByte decreases fields {
    match fields {
        List::Nil => PrintByte::Rendered(0u8),
        List::Cons(f, rest) =>
            if k < stdio::print_length(f) {
                match f {
                    PrintField::Invalid => PrintByte::Rendered(0u8),
                    PrintField::Byte(b) => PrintByte::Rendered(b),
                    PrintField::String(p, _) => PrintByte::Copy(p, k),
                    PrintField::Unsigned(v, width, zero) => PrintByte::Rendered(
                        stdio::field_char(false, v as uint64, width, zero, k)),
                    PrintField::Number(arg, width, zero) => PrintByte::Rendered(
                        stdio::field_char(stdio::argument_negative(arg), stdio::argument_magnitude(arg), width, zero, k)),
                }
            } else {
                stdio::output_byte(rest, k - stdio::print_length(f))
            },
    }
}
