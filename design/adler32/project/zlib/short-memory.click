import click::integer;
import click::separation;

target "x86_64-unknown-linux-gnu";
verifying "../../vendor/zlib-1.3.1/adler32.c";
import "byte.click";
import "../adler32-spec-bridge.click";
import "short-prefix.click";
uint64 adler32_z(uint64 adler, const uint8* buf, uint64 len) {
 requires adler == 1u64;
 requires 2u64 <= len;
 requires len <= 15u64;
 requires buf != 0;
 views buf[0u64..len];
 ensures to_integer(result) == adler_spec_checksum_u64(old(buf), old(len), 1, 0);
 ensures result <= 4294967295u64;
 ensures forall (k: uint64) { k < old(len) implies old(buf)[k] == old(buf[k]) };
} by {
 have len <= 2147483647u64 by deduce(len <= 15u64);
 have to_integer(len as uint32 as int32) == to_integer(len) by {
  deduce(0 <= to_integer(len), to_integer(len) <= 2147483647);
 }
 have viewable(buf[0u64..len]) by close();
 step_until(loop(0).entry);
 have viewable(buf[0u64..len]) by close();
 loop {
  decreases to_integer(len);
  views buf[0u64..len];
  invariant to_integer(len) <= 15;
  invariant to_integer(old(len)) <= 15;
  invariant len <= old(len);
  invariant buf == old(buf) + (old(len) - len);
  invariant viewable(buf[0u64..len]);
  invariant old(len) - len <= 15u64;
  invariant to_integer(adler) == 1 + adler_byte_sum(old(buf), zlib_prefix_count(old(len), len));
  invariant to_integer(sum2) == to_integer(zlib_prefix_count(old(len), len)) + adler_weighted_sum(old(buf), zlib_prefix_count(old(len), len), zlib_prefix_count(old(len), len));
  invariant 1 <= to_integer(adler);
  invariant to_integer(adler) <= 1 + 255 * (to_integer(old(len)) - to_integer(len));
  invariant to_integer(adler) <= 3826;
  invariant 0 <= to_integer(sum2);
  invariant to_integer(sum2) <= 3826 * (to_integer(old(len)) - to_integer(len));
  invariant to_integer(sum2) <= 57390;
  initialize by {
   have adler == 1u64 by close();
   have sum2 == 0u64 by close();
   apply(adler_sum_empty(old(buf), 0));
   have old(len) - len == 0u64 by close();
   have to_integer(adler) == 1 by { deduce(adler == 1u64); }
   have to_integer(sum2) == 0 by { deduce(sum2 == 0u64); }
   have 1 <= to_integer(adler) by deduce(to_integer(adler) == 1);
   have to_integer(adler) <= 3826 by deduce(to_integer(adler) == 1);
   have 0 <= to_integer(sum2) by deduce(to_integer(sum2) == 0);
   have to_integer(sum2) <= 57390 by deduce(to_integer(sum2) == 0);
   have to_integer(old(len)) == to_integer(len) by close();
   have zlib_prefix_count(old(len), len) == 0 by {
    reveal(zlib_prefix_count(old(len), len));
    close();
   }
   have to_integer(adler) == 1 + adler_byte_sum(old(buf), zlib_prefix_count(old(len), len)) by {
    rewrite(zlib_prefix_count(old(len), len), 0);
    rewrite(adler_byte_sum(old(buf), 0), 0);
    deduce(to_integer(adler) == 1);
   }
   have to_integer(sum2) == to_integer(zlib_prefix_count(old(len), len)) + adler_weighted_sum(old(buf), zlib_prefix_count(old(len), len), zlib_prefix_count(old(len), len)) by {
    rewrite(zlib_prefix_count(old(len), len), 0);
    rewrite(adler_weighted_sum(old(buf), 0, 0), 0);
    deduce(to_integer(sum2) == 0);
   }
   have to_integer(adler) <= 1 + 255 * (to_integer(old(len)) - to_integer(len)) by deduce(to_integer(adler) == 1, to_integer(old(len)) == to_integer(len));
   have to_integer(sum2) <= 3826 * (to_integer(old(len)) - to_integer(len)) by deduce(to_integer(sum2) == 0, to_integer(old(len)) == to_integer(len));
   close();
  }
  maintain by {
   if len == 0u64 {
    have old(len) - len == old(len) by close();
    have zlib_prefix_count(old(len), len) == old(len as uint32 as int32) by {
     reveal(zlib_prefix_count(old(len), len));
     close();
    }
    have to_integer(adler) == 1 + adler_byte_sum(old(buf), old(len as uint32 as int32)) by {
     deduce(to_integer(adler) == 1 + adler_byte_sum(old(buf), zlib_prefix_count(old(len), len)), zlib_prefix_count(old(len), len) == old(len as uint32 as int32));
    }
    have to_integer(sum2) == to_integer(old(len as uint32 as int32)) + adler_weighted_sum(old(buf), old(len as uint32 as int32), old(len as uint32 as int32)) by {
     deduce(to_integer(sum2) == to_integer(zlib_prefix_count(old(len), len)) + adler_weighted_sum(old(buf), zlib_prefix_count(old(len), len), zlib_prefix_count(old(len), len)), zlib_prefix_count(old(len), len) == old(len as uint32 as int32));
    }
    step(); step();
   } else {
    have 0u64 <= len by close();
    have 0u64 < len by {
     if 0u64 < len { close(); } else {
      have 0u64 == len;
      have len == 0u64 by { rewrite(0u64, len); close(); }
      close();
     }
    }
   have to_integer(1u64) <= to_integer(len) by deduce(to_integer(0u64) < to_integer(len));
   have to_integer(len - 1u64) == to_integer(len) - to_integer(1u64);

   have viewable(buf[0u64..1u64]) by close();
   have viewable(buf[0u64..len]) by close();
   let before_decrement = loop(0).head;
   step(); step();
   have to_integer(len) == at(before_decrement, to_integer(len)) - 1 by close();
   have to_integer(len) <= 15 by deduce(to_integer(len) == at(before_decrement, to_integer(len)) - 1, at(before_decrement, to_integer(len)) <= 15);
   have 0 <= to_integer(len) by deduce(to_integer(len) == at(before_decrement, to_integer(len)) - 1, to_integer(1u64) <= at(before_decrement, to_integer(len)));
   have to_integer(len) < at(before_decrement, to_integer(len)) by deduce(to_integer(len) == at(before_decrement, to_integer(len)) - 1);
   step_until(assignment(adler, 3).entry);
   have at(before_decrement, buf) == old(buf) + (old(len) - at(before_decrement, len)) by close();
   have at(before_decrement, len) <= old(len) by close();
   have to_integer(old(len) - at(before_decrement, len)) == to_integer(old(len)) - to_integer(at(before_decrement, len));
   have to_integer(old(len) - at(before_decrement, len)) < to_integer(old(len)) by deduce(
    to_integer(old(len) - at(before_decrement, len)) == to_integer(old(len)) - at(before_decrement, to_integer(len)),
    to_integer(1u64) <= at(before_decrement, to_integer(len))
   );
   have to_integer(old(len) - at(before_decrement, len)) <= 14 by deduce(
    to_integer(old(len) - at(before_decrement, len)) == to_integer(old(len)) - at(before_decrement, to_integer(len)),
    to_integer(old(len)) <= 15,
    to_integer(1u64) <= at(before_decrement, to_integer(len))
   );
   have (old(len) - at(before_decrement, len)) <= 14u64;
   have old(len) - at(before_decrement, len) <= 22208u64 by deduce(old(len) - at(before_decrement, len) <= 14u64);
   have old(len) - at(before_decrement, len) <= 15u64 by deduce(old(len) - at(before_decrement, len) <= 14u64);
   apply(zlib_prefix_pointer(old(buf), old(len), at(before_decrement, len)));
   have at(before_decrement, buf) == old(buf) + zlib_prefix_count(old(len), at(before_decrement, len)) by deduce(
    at(before_decrement, buf) == old(buf) + (old(len) - at(before_decrement, len)),
    old(buf) + (old(len) - at(before_decrement, len)) == old(buf) + zlib_prefix_count(old(len), at(before_decrement, len))
   );
   have at(before_decrement, buf)[0] == old(buf)[zlib_prefix_count(old(len), at(before_decrement, len))] by deduce(
    at(before_decrement, buf) == old(buf) + zlib_prefix_count(old(len), at(before_decrement, len))
   );
   apply(zlib_byte_u64(at(before_decrement, buf)[0]));
   apply(zlib_byte_integer_identity(at(before_decrement, buf)[0]));
   have to_integer(adler) <= 3571 by deduce(
    to_integer(adler) <= 1 + 255 * (to_integer(old(len)) - at(before_decrement, to_integer(len))),
    to_integer(old(len)) <= 15,
    to_integer(1u64) <= at(before_decrement, to_integer(len))
   );
   have to_integer(adler) + to_integer(at(before_decrement, buf)[0] as uint32 as uint64) <= 18446744073709551615 by deduce(
    to_integer(adler) <= 3571,
    to_integer(at(before_decrement, buf)[0] as uint32 as uint64) == to_integer(at(before_decrement, buf)[0] as int32),
    to_integer(at(before_decrement, buf)[0] as int32) <= 255
   );
   have to_integer(adler + at(before_decrement, buf)[0] as uint32 as uint64) == to_integer(adler) + to_integer(at(before_decrement, buf)[0] as uint32 as uint64);
   // Carry the original byte range across the two accumulator stores.
   have viewable(memory(at(before_decrement, buf)[0u64..at(before_decrement, len)])) by close();
   let before_add = region(23).entry;
   step();
   have separate(statement(6).statement(0).statement(0).assignment(adler, 0).footprint, memory(at(before_decrement, buf)[0u64..at(before_decrement, len)])) by close();
   have viewable(memory(at(before_decrement, buf)[0u64..at(before_decrement, len)])) by {
    preserve(memory(at(before_decrement, buf)[0u64..at(before_decrement, len)]), statement(6).statement(0).statement(0).assignment(adler, 0));
   }
   have adler == at(before_add, adler + at(before_decrement, buf)[0] as uint32 as uint64) by close();
   have to_integer(adler) == at(before_add, to_integer(adler + at(before_decrement, buf)[0] as uint32 as uint64)) by deduce(adler == at(before_add, adler + at(before_decrement, buf)[0] as uint32 as uint64));
   have to_integer(adler) == at(before_add, to_integer(adler)) + at(before_add, to_integer(at(before_decrement, buf)[0] as int32)) by deduce(
    to_integer(adler) == at(before_add, to_integer(adler + at(before_decrement, buf)[0] as uint32 as uint64)),
    at(before_add, to_integer(adler + at(before_decrement, buf)[0] as uint32 as uint64)) == at(before_add, to_integer(adler)) + at(before_add, to_integer(at(before_decrement, buf)[0] as uint32 as uint64)),
    at(before_add, to_integer(at(before_decrement, buf)[0] as uint32 as uint64)) == at(before_add, to_integer(at(before_decrement, buf)[0] as int32))
   );
   have 1 <= to_integer(adler) by deduce(
    1 <= at(before_add, to_integer(adler)),
    0 <= at(before_add, to_integer(at(before_decrement, buf)[0] as int32)),
    to_integer(adler) == at(before_add, to_integer(adler)) + at(before_add, to_integer(at(before_decrement, buf)[0] as int32))
   );
   have to_integer(adler) <= 1 + 255 * (to_integer(old(len)) - to_integer(len)) by deduce(
    at(before_add, to_integer(adler)) <= 1 + 255 * (to_integer(old(len)) - at(before_decrement, to_integer(len))),
    at(before_add, to_integer(at(before_decrement, buf)[0] as int32)) <= 255,
    to_integer(adler) == at(before_add, to_integer(adler)) + at(before_add, to_integer(at(before_decrement, buf)[0] as int32)),
    to_integer(len) == at(before_decrement, to_integer(len)) - 1
   );
   have to_integer(adler) <= 3826 by deduce(
    at(before_add, to_integer(adler)) <= 3571,
    at(before_add, to_integer(at(before_decrement, buf)[0] as int32)) <= 255,
    to_integer(adler) == at(before_add, to_integer(adler)) + at(before_add, to_integer(at(before_decrement, buf)[0] as int32))
   );
   have to_integer(sum2) + to_integer(adler) <= 18446744073709551615 by deduce(
    to_integer(sum2) <= 57390,
    to_integer(adler) <= 3826
   );
   have to_integer(sum2 + adler) == to_integer(sum2) + to_integer(adler);
   let before_sum = region(24).entry;
   step_until(loop.back_edge);
   have separate(statement(6).statement(0).statement(1).footprint, memory(at(before_decrement, buf)[0u64..at(before_decrement, len)])) by close();
   have viewable(memory(at(before_decrement, buf)[0u64..at(before_decrement, len)])) by {
    preserve(memory(at(before_decrement, buf)[0u64..at(before_decrement, len)]), statement(6).statement(0).statement(1));
   }
   have to_integer(sum2) == at(before_sum, to_integer(sum2)) + to_integer(adler) by close();
   have 0 <= to_integer(sum2);
   have to_integer(sum2) <= 3826 * (to_integer(old(len)) - to_integer(len)) by deduce(
    at(before_sum, to_integer(sum2)) <= 3826 * (to_integer(old(len)) - at(before_decrement, to_integer(len))),
    to_integer(adler) <= 3826,
    to_integer(sum2) == at(before_sum, to_integer(sum2)) + to_integer(adler),
    to_integer(len) == at(before_decrement, to_integer(len)) - 1
   );
   have to_integer(sum2) <= 57390 by deduce(
    to_integer(sum2) <= 3826 * (to_integer(old(len)) - to_integer(len)),
    to_integer(old(len)) <= 15,
    0 <= to_integer(len)
   );
   have to_integer(len) <= to_integer(old(len)) by deduce(
    to_integer(len) == at(before_decrement, to_integer(len)) - 1,
    at(before_decrement, to_integer(len)) <= to_integer(old(len))
   );
   have to_integer(old(len) - len) == to_integer(old(len)) - to_integer(len);
   have to_integer(old(len) - at(before_decrement, len)) <= 14 by deduce(
    to_integer(old(len) - at(before_decrement, len)) == to_integer(old(len)) - at(before_decrement, to_integer(len)),
    to_integer(old(len)) <= 15,
    to_integer(1u64) <= at(before_decrement, to_integer(len))
   );
   have to_integer(old(len) - at(before_decrement, len)) + to_integer(1u64) <= 18446744073709551615 by deduce(to_integer(old(len) - at(before_decrement, len)) <= 14);
   have to_integer((old(len) - at(before_decrement, len)) + 1u64) == to_integer(old(len) - at(before_decrement, len)) + to_integer(1u64);
   have to_integer(old(len) - len) == to_integer((old(len) - at(before_decrement, len)) + 1u64) by deduce(
    to_integer(old(len) - len) == to_integer(old(len)) - to_integer(len),
    to_integer(len) == at(before_decrement, to_integer(len)) - 1,
    to_integer(old(len) - at(before_decrement, len)) == to_integer(old(len)) - at(before_decrement, to_integer(len)),
    to_integer((old(len) - at(before_decrement, len)) + 1u64) == to_integer(old(len) - at(before_decrement, len)) + to_integer(1u64)
   );
   have buf == at(before_decrement, buf) + 1u64 by close();
   apply(integer::uint8_pointer_add_associate_uint64(old(buf), old(len) - at(before_decrement, len), 1u64));
   have buf == old(buf) + (old(len) - len) by {
    rewrite(buf, at(before_decrement, buf) + 1u64);
    rewrite(old(len) - len, (old(len) - at(before_decrement, len)) + 1u64);
    rewrite(at(before_decrement, buf), old(buf) + (old(len) - at(before_decrement, len)));
    close();
   }
   have to_integer(len) == to_integer(at(before_decrement, len) - 1u64) by close();
   have len == (at(before_decrement, len) - 1u64);
   have len <= at(before_decrement, len) - 1u64 by close();
   have len <= 15u64;
   have len <= 9223372036854775807u64;
   have contains(
    memory(at(before_decrement, buf)[0u64..at(before_decrement, len)]),
    memory(at(before_decrement, buf)[1u64..at(before_decrement, len)])
   ) by {
    apply(separation::contains_subrange(at(before_decrement, buf), 0u64, at(before_decrement, len), 1u64, at(before_decrement, len)));
   }
   have contains(
    memory(at(before_decrement, buf)[1u64..at(before_decrement, len)]), memory(buf[0u64..len])
   ) by {
    rewrite(buf, at(before_decrement, buf) + 1u64);
    rewrite(len, at(before_decrement, len) - 1u64);
    apply(separation::contains_rebase(at(before_decrement, buf), 1u64, at(before_decrement, len)));
   }
   apply(separation::contains_trans(
    memory(at(before_decrement, buf)[0u64..at(before_decrement, len)]),
    memory(at(before_decrement, buf)[1u64..at(before_decrement, len)]),
    memory(buf[0u64..len])
   ));
   apply(separation::viewable_restrict(memory(at(before_decrement, buf)[0u64..at(before_decrement, len)]), memory(buf[0u64..len])));
   have old(len) - len <= 15u64 by {
    have to_integer(old(len) - len) <= 15 by deduce(
     to_integer(old(len) - len) == to_integer(old(len)) - to_integer(len),
     to_integer(old(len)) <= 15,
     0 <= to_integer(len)
    );
    have (old(len) - len) <= 15u64;
   }
   have old(len) - len <= 22208u64 by deduce(old(len) - len <= 15u64);
   apply(zlib_prefix_observation(old(len), len));
   apply(zlib_prefix_observation(old(len), at(before_decrement, len)));
   have to_integer(zlib_prefix_count(old(len), len)) == to_integer(zlib_prefix_count(old(len), at(before_decrement, len))) + 1 by deduce(
    to_integer(zlib_prefix_count(old(len), len)) == to_integer(old(len) - len),
    to_integer(zlib_prefix_count(old(len), at(before_decrement, len))) == to_integer(old(len) - at(before_decrement, len)),
    to_integer(old(len) - len) == to_integer(old(len)) - to_integer(len),
    to_integer(old(len) - at(before_decrement, len)) == to_integer(old(len)) - at(before_decrement, to_integer(len)),
    to_integer(len) == at(before_decrement, to_integer(len)) - 1
   );

   have 0 < to_integer(zlib_prefix_count(old(len), len)) by deduce(
    to_integer(zlib_prefix_count(old(len), len)) == to_integer(zlib_prefix_count(old(len), at(before_decrement, len))) + 1,
    to_integer(zlib_prefix_count(old(len), at(before_decrement, len))) == to_integer(old(len) - at(before_decrement, len)),
    to_integer(old(len) - at(before_decrement, len)) == to_integer(old(len)) - at(before_decrement, to_integer(len)),
    at(before_decrement, to_integer(len)) <= to_integer(old(len))
   );
   have to_integer(1) <= to_integer(zlib_prefix_count(old(len), len)) by deduce(0 < to_integer(zlib_prefix_count(old(len), len)));
   have 1 <= zlib_prefix_count(old(len), len);
   apply(zlib_positive_count(zlib_prefix_count(old(len), len)));
   have defined(zlib_prefix_count(old(len), len) - 1);
   have to_integer(zlib_prefix_count(old(len), len) - 1) == to_integer(zlib_prefix_count(old(len), len)) - to_integer(1);
   have to_integer(zlib_prefix_count(old(len), len) - 1) == to_integer(zlib_prefix_count(old(len), at(before_decrement, len))) by deduce(
    to_integer(zlib_prefix_count(old(len), len) - 1) == to_integer(zlib_prefix_count(old(len), len)) - to_integer(1),
    to_integer(zlib_prefix_count(old(len), len)) == to_integer(zlib_prefix_count(old(len), at(before_decrement, len))) + 1
   );
   apply(zlib_prefix_append(old(buf), old(len), len));
   apply(adler_weighted_prefix_step(old(buf), zlib_prefix_count(old(len), len)));
   have old(buf)[zlib_prefix_count(old(len), len) - 1] == at(before_add, at(before_decrement, buf)[0]) by deduce(
    zlib_prefix_count(old(len), len) - 1 == zlib_prefix_count(old(len), at(before_decrement, len)),
    at(before_add, at(before_decrement, buf)[0]) == old(buf)[zlib_prefix_count(old(len), at(before_decrement, len))]
   );
   have adler_byte_sum(old(buf), zlib_prefix_count(old(len), len) - 1) == adler_byte_sum(old(buf), zlib_prefix_count(old(len), at(before_decrement, len))) by deduce(
    zlib_prefix_count(old(len), len) - 1 == zlib_prefix_count(old(len), at(before_decrement, len))
   );
   have adler_weighted_sum(old(buf), zlib_prefix_count(old(len), len) - 1, zlib_prefix_count(old(len), len) - 1) == adler_weighted_sum(old(buf), zlib_prefix_count(old(len), at(before_decrement, len)), zlib_prefix_count(old(len), at(before_decrement, len))) by deduce(
    zlib_prefix_count(old(len), len) - 1 == zlib_prefix_count(old(len), at(before_decrement, len))
   );
   apply(zlib_equal_byte_integers(old(buf)[zlib_prefix_count(old(len), len) - 1], at(before_add, at(before_decrement, buf)[0])));
   have zlib_byte_integer(old(buf)[zlib_prefix_count(old(len), len) - 1]) == at(before_add, to_integer(at(before_decrement, buf)[0] as int32)) by deduce(
    zlib_byte_integer(old(buf)[zlib_prefix_count(old(len), len) - 1]) == zlib_byte_integer(at(before_add, at(before_decrement, buf)[0])),
    at(before_add, zlib_byte_integer(at(before_decrement, buf)[0])) == at(before_add, to_integer(at(before_decrement, buf)[0] as int32))
   );
   have to_integer(adler) == 1 + adler_byte_sum(old(buf), zlib_prefix_count(old(len), len)) by deduce(
    adler_byte_sum(old(buf), zlib_prefix_count(old(len), len)) == adler_byte_sum(old(buf), zlib_prefix_count(old(len), len) - 1) + zlib_byte_integer(old(buf)[zlib_prefix_count(old(len), len) - 1]),
    adler_byte_sum(old(buf), zlib_prefix_count(old(len), len) - 1) == adler_byte_sum(old(buf), zlib_prefix_count(old(len), at(before_decrement, len))),
    zlib_byte_integer(old(buf)[zlib_prefix_count(old(len), len) - 1]) == at(before_add, to_integer(at(before_decrement, buf)[0] as int32)),
    to_integer(adler) == at(before_add, to_integer(adler)) + at(before_add, to_integer(at(before_decrement, buf)[0] as int32)),
    at(before_add, to_integer(adler)) == 1 + adler_byte_sum(old(buf), zlib_prefix_count(old(len), at(before_decrement, len)))
   );
   have to_integer(sum2) == to_integer(zlib_prefix_count(old(len), len)) + adler_weighted_sum(old(buf), zlib_prefix_count(old(len), len), zlib_prefix_count(old(len), len)) by deduce(
    adler_weighted_sum(old(buf), zlib_prefix_count(old(len), len), zlib_prefix_count(old(len), len)) == adler_weighted_sum(old(buf), zlib_prefix_count(old(len), len) - 1, zlib_prefix_count(old(len), len) - 1) + adler_byte_sum(old(buf), zlib_prefix_count(old(len), len)),
    adler_weighted_sum(old(buf), zlib_prefix_count(old(len), len) - 1, zlib_prefix_count(old(len), len) - 1) == adler_weighted_sum(old(buf), zlib_prefix_count(old(len), at(before_decrement, len)), zlib_prefix_count(old(len), at(before_decrement, len))),
    to_integer(sum2) == at(before_sum, to_integer(sum2)) + to_integer(adler),
    at(before_sum, to_integer(sum2)) == to_integer(zlib_prefix_count(old(len), at(before_decrement, len))) + adler_weighted_sum(old(buf), zlib_prefix_count(old(len), at(before_decrement, len)), zlib_prefix_count(old(len), at(before_decrement, len))),
    to_integer(adler) == 1 + adler_byte_sum(old(buf), zlib_prefix_count(old(len), len)),
    to_integer(zlib_prefix_count(old(len), len)) == to_integer(zlib_prefix_count(old(len), at(before_decrement, len))) + 1
   );
   }
  }
 }
 have adler <= 3826u64;
 have sum2 <= 57390u64;
 have adler < 65521u64 by deduce(adler <= 3826u64);
 apply(integer::uint64_not_ge_of_lt(adler, 65521u64));
 step_until(assignment(sum2, 4).entry);
 apply(zlib_short_result(old(buf), old(len as uint32 as int32), adler, sum2));
 apply(integer::uint64_remainder_to_integer(sum2, 65521u64));
 apply(integer::positive_divisor_remainder_upper(to_integer(sum2), 65521));
 let before_reduction = region(28).entry;
 step();
 have sum2 == at(before_reduction, sum2 % 65521u64) by close();
 have to_integer(sum2) == at(before_reduction, to_integer(sum2 % 65521u64)) by deduce(sum2 == at(before_reduction, sum2 % 65521u64));
 have to_integer(sum2) <= 65520 by deduce(
  to_integer(sum2) == at(before_reduction, to_integer(sum2 % 65521u64)),
  at(before_reduction, to_integer(sum2 % 65521u64)) == truncating_remainder(at(before_reduction, to_integer(sum2)), 65521),
  truncating_remainder(at(before_reduction, to_integer(sum2)), 65521) <= 65521 - 1
 );
 have sum2 <= 65520u64;
 have adler <= 65535u64 by deduce(adler <= 3826u64);
 have sum2 <= 65535u64 by deduce(sum2 <= 65520u64);
 apply(integer::uint64_pack_uint16_to_integer(adler, sum2));
 have to_integer(adler | (sum2 << 16)) <= to_integer(4294967295u64) by deduce(
  to_integer(adler | (sum2 << 16)) == to_integer(adler) + 65536 * to_integer(sum2),
  to_integer(adler) <= 3826,
  to_integer(sum2) <= 65520
 );
 have (adler | (sum2 << 16)) <= 4294967295u64;
 apply(adler_spec_checksum_bridge(old(buf), old(len as uint32 as int32), old(len), 1, 0));
}
