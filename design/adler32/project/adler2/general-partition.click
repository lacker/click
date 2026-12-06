import click::integer;

// Checked partition metadata and actual iterator steps for general Adler batches.
// Batch-local positions (at most 22,208 bytes) are int32; the outer metadata
// below keeps its full uint64 width, never a truncated usize.
// These lemmas do not establish the computation or checksum postcondition.

theorem adler_general_multiple_of_four(n: Integer) {
 requires 0 <= n;
 ensures truncating_remainder(n * 4, 4) == 0 by {
  apply(integer::positive_divisor_quotient_lower(n * 4, 4, n));
  have 0 < n + 1 by deduce(0 <= n);
  have n * 4 < (n + 1) * 4 by deduce();
  apply(integer::positive_divisor_quotient_strict_upper(n * 4, 4, n + 1));
  have truncating_quotient(n * 4, 4) == n by deduce(n <= truncating_quotient(n * 4, 4), truncating_quotient(n * 4, 4) < n + 1);
  apply(integer::truncation_identity(n * 4, 4));
  deduce(n * 4 == truncating_quotient(n * 4, 4) * 4 + truncating_remainder(n * 4, 4), truncating_quotient(n * 4, 4) == n);
 }
}

theorem adler_general_short_integer_remainder(n: Integer, d: Integer) {
 requires 0 <= n;
 requires n < d;
 requires 1 <= d;
 requires d != 0;
 ensures truncating_remainder(n, d) == n by {
  have 0 * d <= n by deduce(0 <= n);
  have n < 1 * d by deduce(n < d);
  apply(integer::positive_divisor_quotient_lower(n, d, 0));
  apply(integer::positive_divisor_quotient_strict_upper(n, d, 1));
  have truncating_quotient(n, d) == 0 by deduce(0 <= truncating_quotient(n, d), truncating_quotient(n, d) < 1);
  apply(integer::truncation_identity(n, d));
  have truncating_quotient(n, d) * d == 0 by { rewrite(truncating_quotient(n, d), 0); close(); }
  deduce(n == truncating_quotient(n, d) * d + truncating_remainder(n, d), truncating_quotient(n, d) * d == 0);
 }
}

theorem adler_u64_index_observation(value: uint64) {
 requires 0 <= to_integer(value);
 requires to_integer(value) <= 2147483647;
 ensures to_integer(value as uint32 as int32) == to_integer(value) and (0 <= value as uint32 as int32 and value as uint32 as int32 <= 2147483647) by {
  have to_integer(value as uint32 as int32) == to_integer(value) by { deduce(0 <= to_integer(value), to_integer(value) <= 2147483647); }
  have 0 <= to_integer(value as uint32 as int32) by { rewrite(to_integer(value as uint32 as int32), to_integer(value)); close(); }
  all { to_integer(((value as uint32) as int32)) == to_integer(value) => { close(); } 0 <= ((value as uint32) as int32) => { close(); } ((value as uint32) as int32) <= 2147483647 => { close(); } }
 }
}

theorem adler_multiple_of_full_batch(n: Integer) {
 requires 0 <= n;
 ensures truncating_remainder(n * 22208, 22208) == 0 by {
  apply(integer::positive_divisor_quotient_lower(n * 22208, 22208, n));
  have 0 < n + 1 by deduce(0 <= n);
  have n * 22208 < (n + 1) * 22208 by deduce();
  apply(integer::positive_divisor_quotient_strict_upper(n * 22208, 22208, n + 1));
  have truncating_quotient(n * 22208, 22208) == n by deduce(n <= truncating_quotient(n * 22208, 22208), truncating_quotient(n * 22208, 22208) < n + 1);
  apply(integer::truncation_identity(n * 22208, 22208));
  deduce(n * 22208 == truncating_quotient(n * 22208, 22208) * 22208 + truncating_remainder(n * 22208, 22208), truncating_quotient(n * 22208, 22208) == n);
 }
}

theorem adler_current_window(total: int32, remaining: int32) {
 requires 0 <= total;
 requires total <= 22204;
 requires 0 <= remaining;
 requires remaining <= total;
 ensures defined(total - remaining - 4) and defined((total - remaining - 4) + 4) and to_integer((total - remaining - 4) + 4) <= to_integer(total) by {
  have defined(total - remaining);
  have to_integer(total - remaining) == to_integer(total) - to_integer(remaining);
  have 0 <= to_integer(total - remaining) by { rewrite(to_integer(total - remaining), to_integer(total) - to_integer(remaining)); deduce(to_integer(remaining) <= to_integer(total)); }
  have to_integer(total - remaining) <= 22204 by { rewrite(to_integer(total - remaining), to_integer(total) - to_integer(remaining)); deduce(to_integer(0) <= to_integer(remaining), to_integer(total) <= to_integer(22204)); }
  have to_integer(total - remaining) - to_integer(4) >= -2147483648 by deduce(0 <= to_integer(total - remaining));
  have to_integer(total - remaining) - to_integer(4) <= 2147483647 by deduce(to_integer(total - remaining) <= 22204);
  have defined(total - remaining - 4) by { all { to_integer(total - remaining) - 4 <= 2147483647 => { close(); } to_integer(total - remaining) - 4 >= -2147483648 => { close(); } } }
  have to_integer((total - remaining) - 4) == to_integer((total - remaining)) - to_integer(4);
  have to_integer(total - remaining - 4) + to_integer(4) >= -2147483648 by { rewrite(to_integer(total - remaining - 4), to_integer(total - remaining) - to_integer(4)); deduce(0 <= to_integer(total - remaining)); }
  have to_integer(total - remaining - 4) + to_integer(4) <= 2147483647 by { rewrite(to_integer(total - remaining - 4), to_integer(total - remaining) - to_integer(4)); deduce(to_integer(total - remaining) <= 22204); }
  have defined((total - remaining - 4) + 4) by { all { to_integer(total - remaining - 4) + 4 <= 2147483647 => { close(); } to_integer(total - remaining - 4) + 4 >= -2147483648 => { close(); } } }
  have to_integer((total - remaining - 4) + 4) == to_integer((total - remaining - 4)) + to_integer(4);
  have to_integer((total - remaining - 4) + 4) <= to_integer(total) by {
   rewrite(to_integer((total - remaining - 4) + 4), to_integer(total - remaining - 4) + to_integer(4));
   rewrite(to_integer(total - remaining - 4), to_integer(total - remaining) - to_integer(4));
   rewrite(to_integer(total - remaining), to_integer(total) - to_integer(remaining));
   deduce(to_integer(0) <= to_integer(remaining));
  }
  all { defined(((total - remaining) - 4)) => { close(); } defined((((total - remaining) - 4) + 4)) => { close(); } to_integer((((total - remaining) - 4) + 4)) <= to_integer(total) => { close(); } }
 }
}

theorem adler_full_batch_within_advance(remaining: int32) {
 requires 0 <= remaining;
 requires remaining <= 22204;
 ensures to_integer((22208 - remaining - 4) + 4) == to_integer(22208 - remaining) by deduce(0 <= remaining, remaining <= 22204);
}

// Full-width partition as uint64 facts for the per-batch general proof.
// They need no signed-range bound: each is proved through exact Integers.

theorem adler_aligned_outer_partition_u64(p: Integer) {
 requires 0 <= p;
 requires truncating_remainder(p, 4) == 0;
 ensures 0 <= truncating_remainder(p, 22208) and truncating_remainder(p, 22208) <= 22204 by {
  apply(integer::truncation_identity(p, 4));
  apply(integer::truncation_identity(p, 22208));
  apply(integer::nonnegative_dividend_remainder(p, 22208));
  apply(integer::positive_divisor_remainder_upper(p, 22208));
  have truncating_remainder(p, 22208) <= 22207 by { deduce(truncating_remainder(p, 22208) <= 22208 - 1); }
  have truncating_remainder(p, 22208) == (truncating_quotient(p, 4) - 5552 * truncating_quotient(p, 22208)) * 4 by deduce(p == truncating_quotient(p, 4) * 4 + truncating_remainder(p, 4), truncating_remainder(p, 4) == 0, p == truncating_quotient(p, 22208) * 22208 + truncating_remainder(p, 22208));
  have truncating_quotient(p, 4) - 5552 * truncating_quotient(p, 22208) <= 5551 by {
   if 5551 < truncating_quotient(p, 4) - 5552 * truncating_quotient(p, 22208) {
    have 5552 <= truncating_quotient(p, 4) - 5552 * truncating_quotient(p, 22208) by deduce(5551 < truncating_quotient(p, 4) - 5552 * truncating_quotient(p, 22208));
    have 22208 <= truncating_remainder(p, 22208) by deduce(truncating_remainder(p, 22208) == (truncating_quotient(p, 4) - 5552 * truncating_quotient(p, 22208)) * 4, 5552 <= truncating_quotient(p, 4) - 5552 * truncating_quotient(p, 22208));
    have not (truncating_remainder(p, 22208) <= 22207) by deduce(22208 <= truncating_remainder(p, 22208));
    close();
   } else {
    deduce(not (5551 < truncating_quotient(p, 4) - 5552 * truncating_quotient(p, 22208)));
   }
  }
  all {
      0 <= truncating_remainder(p, 22208) => { close(); }
      truncating_remainder(p, 22208) <= 22204 => {
          deduce(truncating_remainder(p, 22208) == (truncating_quotient(p, 4) - 5552 * truncating_quotient(p, 22208)) * 4, truncating_quotient(p, 4) - 5552 * truncating_quotient(p, 22208) <= 5551);
      }
  }
 }
 ensures truncating_remainder(truncating_remainder(p, 22208), 4) == 0 by {
  apply(integer::truncation_identity(p, 4));
  apply(integer::truncation_identity(p, 22208));
  apply(integer::nonnegative_dividend_remainder(p, 22208));
  have truncating_remainder(p, 22208) == (truncating_quotient(p, 4) - 5552 * truncating_quotient(p, 22208)) * 4 by deduce(p == truncating_quotient(p, 4) * 4 + truncating_remainder(p, 4), truncating_remainder(p, 4) == 0, p == truncating_quotient(p, 22208) * 22208 + truncating_remainder(p, 22208));
  have 0 <= truncating_quotient(p, 4) - 5552 * truncating_quotient(p, 22208) by {
   if truncating_quotient(p, 4) - 5552 * truncating_quotient(p, 22208) < 0 {
    have truncating_quotient(p, 4) - 5552 * truncating_quotient(p, 22208) <= -1 by deduce(truncating_quotient(p, 4) - 5552 * truncating_quotient(p, 22208) < 0);
    have truncating_remainder(p, 22208) <= -4 by deduce(truncating_remainder(p, 22208) == (truncating_quotient(p, 4) - 5552 * truncating_quotient(p, 22208)) * 4, truncating_quotient(p, 4) - 5552 * truncating_quotient(p, 22208) <= -1);
    have not (0 <= truncating_remainder(p, 22208)) by deduce(truncating_remainder(p, 22208) <= -4);
    close();
   } else {
    deduce(not (truncating_quotient(p, 4) - 5552 * truncating_quotient(p, 22208) < 0));
   }
  }
  apply(adler_general_multiple_of_four(truncating_quotient(p, 4) - 5552 * truncating_quotient(p, 22208)));
  rewrite(truncating_remainder(p, 22208), (truncating_quotient(p, 4) - 5552 * truncating_quotient(p, 22208)) * 4);
  close();
 }
}

theorem adler_general_prefix_divisible_u64(n: uint64) {
 ensures (n - n % 4u64) % 4u64 == 0u64 by {
  have 0u64 <= n by close();
  apply(integer::positive_divisor_quotient_lower(to_integer(n), 4, 0));
  apply(adler_general_multiple_of_four(truncating_quotient(to_integer(n), 4)));
  apply(integer::truncation_identity(to_integer(n), 4));
  have n % 4u64 <= n by close();
  have to_integer(4u64) != 0 by { close(); }
  apply(integer::uint64_remainder_to_integer(n, 4u64));
  have to_integer(n - (n % 4u64)) == to_integer(n) - to_integer((n % 4u64));
  have to_integer(n - n % 4u64) == truncating_quotient(to_integer(n), 4) * 4 by {
   rewrite(to_integer(n - n % 4u64), to_integer(n) - to_integer(n % 4u64));
   rewrite(to_integer(n % 4u64), truncating_remainder(to_integer(n), to_integer(4u64)));
   deduce(to_integer(n) == truncating_quotient(to_integer(n), 4) * 4 + truncating_remainder(to_integer(n), 4));
  }
  apply(integer::uint64_remainder_to_integer(n - n % 4u64, 4u64));
  have to_integer((n - n % 4u64) % 4u64) == to_integer(0u64) by {
   rewrite(to_integer((n - n % 4u64) % 4u64), truncating_remainder(to_integer(n - n % 4u64), to_integer(4u64)));
   rewrite(to_integer(n - n % 4u64), truncating_quotient(to_integer(n), 4) * 4);
   deduce(truncating_remainder(truncating_quotient(to_integer(n), 4) * 4, 4) == 0);
  }
  close();
 }
}

theorem adler_outer_remainder_bounds_u64(p: uint64) {
 requires p % 4u64 == 0u64;
 ensures p % 22208u64 <= 22204u64 by {
  have 0u64 <= p by close();
  have to_integer(4u64) != 0 by { close(); }
  apply(integer::uint64_remainder_to_integer(p, 4u64));
  have to_integer(p % 4u64) == 0 by { rewrite(p % 4u64, 0u64); close(); }
  have truncating_remainder(to_integer(p), 4) == 0 by deduce(to_integer(p % 4u64) == truncating_remainder(to_integer(p), to_integer(4u64)), to_integer(p % 4u64) == 0);
  apply(adler_aligned_outer_partition_u64(to_integer(p)));
  have to_integer(22208u64) != 0 by { close(); }
  apply(integer::uint64_remainder_to_integer(p, 22208u64));
  have to_integer(p % 22208u64) <= to_integer(22204u64) by {
   rewrite(to_integer(p % 22208u64), truncating_remainder(to_integer(p), to_integer(22208u64)));
   deduce(truncating_remainder(to_integer(p), 22208) <= 22204);
  }
  close();
 }
 ensures (p % 22208u64) % 4u64 == 0u64 by {
  have 0u64 <= p by close();
  have to_integer(4u64) != 0 by { close(); }
  apply(integer::uint64_remainder_to_integer(p, 4u64));
  have to_integer(p % 4u64) == 0 by { rewrite(p % 4u64, 0u64); close(); }
  have truncating_remainder(to_integer(p), 4) == 0 by deduce(to_integer(p % 4u64) == truncating_remainder(to_integer(p), to_integer(4u64)), to_integer(p % 4u64) == 0);
  apply(adler_aligned_outer_partition_u64(to_integer(p)));
  have to_integer(22208u64) != 0 by { close(); }
  apply(integer::uint64_remainder_to_integer(p, 22208u64));
  apply(integer::uint64_remainder_to_integer(p % 22208u64, 4u64));
  have to_integer((p % 22208u64) % 4u64) == to_integer(0u64) by {
   rewrite(to_integer((p % 22208u64) % 4u64), truncating_remainder(to_integer(p % 22208u64), to_integer(4u64)));
   rewrite(to_integer(p % 22208u64), truncating_remainder(to_integer(p), to_integer(22208u64)));
   close();
  }
  close();
 }
}

theorem adler_outer_bulk_divisible_u64(p: uint64) {
 ensures (p - p % 22208u64) % 22208u64 == 0u64 by {
  have 0u64 <= p by close();
  have 0 * 22208 <= to_integer(p) by { deduce(0u64 <= p); }
  apply(integer::positive_divisor_quotient_lower(to_integer(p), 22208, 0));
  apply(adler_multiple_of_full_batch(truncating_quotient(to_integer(p), 22208)));
  apply(integer::truncation_identity(to_integer(p), 22208));
  have p % 22208u64 <= p by close();
  have to_integer(22208u64) != 0 by { close(); }
  apply(integer::uint64_remainder_to_integer(p, 22208u64));
  have to_integer(p - (p % 22208u64)) == to_integer(p) - to_integer((p % 22208u64));
  have to_integer(p - p % 22208u64) == truncating_quotient(to_integer(p), 22208) * 22208 by {
   rewrite(to_integer(p - p % 22208u64), to_integer(p) - to_integer(p % 22208u64));
   rewrite(to_integer(p % 22208u64), truncating_remainder(to_integer(p), to_integer(22208u64)));
   deduce(to_integer(p) == truncating_quotient(to_integer(p), 22208) * 22208 + truncating_remainder(to_integer(p), 22208));
  }
  apply(integer::uint64_remainder_to_integer(p - p % 22208u64, 22208u64));
  have to_integer((p - p % 22208u64) % 22208u64) == to_integer(0u64) by {
   rewrite(to_integer((p - p % 22208u64) % 22208u64), truncating_remainder(to_integer(p - p % 22208u64), to_integer(22208u64)));
   rewrite(to_integer(p - p % 22208u64), truncating_quotient(to_integer(p), 22208) * 22208);
   deduce(truncating_remainder(truncating_quotient(to_integer(p), 22208) * 22208, 22208) == 0);
  }
  close();
 }
}

theorem adler_outer_remaining_step_divisible_u64(remaining: uint64) {
 requires 22208u64 <= remaining;
 requires remaining % 22208u64 == 0u64;
 ensures (remaining - 22208u64) % 22208u64 == 0u64 by {
  have to_integer(22208u64) != 0 by { close(); }
  apply(integer::uint64_remainder_to_integer(remaining, 22208u64));
  have truncating_remainder(to_integer(remaining), 22208) == 0 by {
   rewrite(truncating_remainder(to_integer(remaining), 22208), truncating_remainder(to_integer(remaining), to_integer(22208u64)));
   rewrite(truncating_remainder(to_integer(remaining), to_integer(22208u64)), to_integer(remaining % 22208u64));
   rewrite(remaining % 22208u64, 0u64);
   close();
  }
  apply(integer::truncation_identity(to_integer(remaining), 22208));
  have to_integer(remaining) == truncating_quotient(to_integer(remaining), 22208) * 22208 by deduce(to_integer(remaining) == truncating_quotient(to_integer(remaining), 22208) * 22208 + truncating_remainder(to_integer(remaining), 22208), truncating_remainder(to_integer(remaining), 22208) == 0);
  have 1 * 22208 <= to_integer(remaining) by { deduce(22208u64 <= remaining); }
  apply(integer::positive_divisor_quotient_lower(to_integer(remaining), 22208, 1));
  have 0 <= truncating_quotient(to_integer(remaining), 22208) - 1 by deduce(1 <= truncating_quotient(to_integer(remaining), 22208));
  apply(adler_multiple_of_full_batch(truncating_quotient(to_integer(remaining), 22208) - 1));
  have to_integer(remaining - 22208u64) == to_integer(remaining) - to_integer(22208u64);
  have to_integer(remaining - 22208u64) == (truncating_quotient(to_integer(remaining), 22208) - 1) * 22208 by deduce(to_integer(remaining - 22208u64) == to_integer(remaining) - to_integer(22208u64), to_integer(remaining) == truncating_quotient(to_integer(remaining), 22208) * 22208);
  apply(integer::uint64_remainder_to_integer(remaining - 22208u64, 22208u64));
  have to_integer((remaining - 22208u64) % 22208u64) == to_integer(0u64) by {
   rewrite(to_integer((remaining - 22208u64) % 22208u64), truncating_remainder(to_integer(remaining - 22208u64), to_integer(22208u64)));
   rewrite(to_integer(remaining - 22208u64), (truncating_quotient(to_integer(remaining), 22208) - 1) * 22208);
   deduce(truncating_remainder((truncating_quotient(to_integer(remaining), 22208) - 1) * 22208, 22208) == 0);
  }
  close();
 }
}

theorem adler_outer_exhausted_remaining_u64(remaining: uint64) {
 requires remaining < 22208u64;
 requires remaining % 22208u64 == 0u64;
 ensures remaining == 0u64 by {
  have to_integer(remaining) <= 18446744073709551615;
  apply(adler_general_short_integer_remainder(to_integer(remaining), 22208));
  have to_integer(remaining % 22208u64) == truncating_remainder(to_integer(remaining), to_integer(22208u64)) by apply(integer::uint64_remainder_to_integer(remaining, 22208u64));
  have to_integer(remaining) == to_integer(0u64) by {
   rewrite(to_integer(remaining), truncating_remainder(to_integer(remaining), 22208));
   rewrite(truncating_remainder(to_integer(remaining), 22208), truncating_remainder(to_integer(remaining), to_integer(22208u64)));
   rewrite(truncating_remainder(to_integer(remaining), to_integer(22208u64)), to_integer(remaining % 22208u64));
   rewrite(remaining % 22208u64, 0u64);
   close();
  }
  close();
 }
}


theorem adler_outer_remainder_integer_bounds_u64(p: uint64) {
 requires p % 4u64 == 0u64;
 ensures 0 <= to_integer(p % 22208u64) and to_integer(p % 22208u64) <= 22204 by {
  have 0u64 <= p by close();
  have to_integer(4u64) != 0 by { close(); }
  apply(integer::uint64_remainder_to_integer(p, 4u64));
  have to_integer(p % 4u64) == 0 by { rewrite(p % 4u64, 0u64); close(); }
  have truncating_remainder(to_integer(p), 4) == 0 by deduce(to_integer(p % 4u64) == truncating_remainder(to_integer(p), to_integer(4u64)), to_integer(p % 4u64) == 0);
  apply(adler_aligned_outer_partition_u64(to_integer(p)));
  have to_integer(22208u64) != 0 by { close(); }
  apply(integer::uint64_remainder_to_integer(p, 22208u64));
  rewrite(to_integer(p % 22208u64), truncating_remainder(to_integer(p), to_integer(22208u64)));
  all { 0 <= truncating_remainder(to_integer(p), to_integer(22208u64)) => { close(); } truncating_remainder(to_integer(p), to_integer(22208u64)) <= 22204 => { close(); } }
 }
}

theorem adler_outer_remainder_signed_bound_u64(p: uint64) {
 requires p % 4u64 == 0u64;
 ensures 0 <= (p % 22208u64) as uint32 as int32 and (p % 22208u64) as uint32 as int32 <= 22204 by {
  apply(adler_outer_remainder_integer_bounds_u64(p));
  have to_integer(p % 22208u64) <= 2147483647 by deduce(to_integer(p % 22208u64) <= 22204);
  apply(adler_u64_index_observation(p % 22208u64));
  have to_integer((p % 22208u64) as uint32 as int32) <= 22204 by { rewrite(to_integer((p % 22208u64) as uint32 as int32), to_integer(p % 22208u64)); close(); }
  all { 0 <= (((p % 22208u64) as uint32) as int32) => { close(); } (((p % 22208u64) as uint32) as int32) <= 22204 => { close(); } }
 }
}

theorem adler_outer_remainder_signed_divisible_u64(p: uint64) {
 requires p % 4u64 == 0u64;
 ensures ((p % 22208u64) as uint32 as int32) % 4 == 0 by {
  apply(adler_outer_remainder_bounds_u64(p));
  apply(adler_outer_remainder_integer_bounds_u64(p));
  have to_integer(p % 22208u64) <= 2147483647 by deduce(to_integer(p % 22208u64) <= 22204);
  apply(adler_u64_index_observation(p % 22208u64));
  have to_integer(4u64) != 0 by { close(); }
  apply(integer::uint64_remainder_to_integer(p % 22208u64, 4u64));
  have to_integer((p % 22208u64) % 4u64) == 0 by { rewrite((p % 22208u64) % 4u64, 0u64); close(); }
  have truncating_remainder(to_integer(p % 22208u64), 4) == 0 by deduce(to_integer((p % 22208u64) % 4u64) == truncating_remainder(to_integer(p % 22208u64), to_integer(4u64)), to_integer((p % 22208u64) % 4u64) == 0);
  have defined(((p % 22208u64) as uint32 as int32) % 4) by close();
  have to_integer(4) != 0 by { close(); }
  apply(integer::int32_remainder_to_integer((p % 22208u64) as uint32 as int32, 4));
  have to_integer(((p % 22208u64) as uint32 as int32) % 4) == 0 by {
   rewrite(to_integer(((p % 22208u64) as uint32 as int32) % 4), truncating_remainder(to_integer((p % 22208u64) as uint32 as int32), to_integer(4)));
   rewrite(to_integer((p % 22208u64) as uint32 as int32), to_integer(p % 22208u64));
   close();
  }
  close();
 }
}

theorem adler_general_tail_metadata_u64(n: uint64) {
 ensures to_integer(n - (n - n % 4u64)) == to_integer(n % 4u64) by close();
 ensures n % 4u64 <= 3u64 by {
  have 0u64 <= n by close();
  have to_integer(4u64) != 0 by { close(); }
  apply(integer::uint64_remainder_to_integer(n, 4u64));
  apply(integer::positive_divisor_remainder_upper(to_integer(n), 4));
  have truncating_remainder(to_integer(n), 4) <= 3 by { deduce(truncating_remainder(to_integer(n), 4) <= 4 - 1); }
  have to_integer(n % 4u64) <= to_integer(3u64) by { rewrite(to_integer(n % 4u64), truncating_remainder(to_integer(n), to_integer(4u64))); close(); }
  close();
 }
}
