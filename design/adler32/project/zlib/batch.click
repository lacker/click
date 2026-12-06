import click::integer;
import click::separation;

target "x86_64-unknown-linux-gnu";
verifying "../../vendor/zlib-1.3.1/adler32.c";
import "batch-helpers.click";
uint64 adler32_z(uint64 adler, const uint8* buf, uint64 len) {
 requires adler == 1u64;
 requires len == 5552u64;
 requires buf != 0;
 views buf[0u64..len];
 ensures to_integer(result) == adler_spec_checksum_u64(old(buf), 5552u64, 1, 0);
 ensures forall (k: uint64) { k < old(len) implies old(buf)[k] == old(buf[k]) };
 } by {
 have to_integer(5552) == to_integer(5552u64) by close();
 apply(adler_spec_checksum_bridge(buf, 5552, 5552u64, 1, 0));
 have viewable(buf[0u64..len]) by close();
 step_until(loop(1).entry);
 loop {
  decreases to_integer(len);
  invariant len == 5552u64 or len == 0u64;
  invariant len <= 5552u64;
  invariant old(len) == 5552u64;
  invariant buf == old(buf) + (old(len) - len);
  invariant viewable(buf[0u64..len]);
  invariant adler <= 65520u64;
  invariant sum2 <= 65520u64;
  invariant to_integer(adler) == adler_spec_a(old(buf), zlib_prefix_count(old(len), len), 1);
  invariant to_integer(sum2) == adler_spec_b(old(buf), zlib_prefix_count(old(len), len), 1, 0);
  initialize by {
   have zlib_prefix_count(old(len), len) == 0 by { unfold(zlib_prefix_count(old(len), len)); close(); }
   apply(zlib_batch_empty_components(old(buf)));
   have adler == 1u64 by close();
   have sum2 == 0u64 by close();
   have to_integer(adler) == 1 by deduce(adler == 1u64);
   have to_integer(sum2) == 0 by deduce(sum2 == 0u64);
   have adler_spec_a(old(buf), zlib_prefix_count(old(len), len), 1) == 1 by { rewrite(zlib_prefix_count(old(len), len), 0); close(); }
   have adler_spec_b(old(buf), zlib_prefix_count(old(len), len), 1, 0) == 0 by { rewrite(zlib_prefix_count(old(len), len), 0); close(); }
   have to_integer(adler) == adler_spec_a(old(buf), zlib_prefix_count(old(len), len), 1) by deduce(
    to_integer(adler) == 1,
    adler_spec_a(old(buf), zlib_prefix_count(old(len), len), 1) == 1
   );
   have to_integer(sum2) == adler_spec_b(old(buf), zlib_prefix_count(old(len), len), 1, 0) by deduce(
    to_integer(sum2) == 0,
    adler_spec_b(old(buf), zlib_prefix_count(old(len), len), 1, 0) == 0
   );
   close();
  }
  maintain by {
   have 5552u64 <= len by close();
   have len == 5552u64 by deduce(5552u64 <= len, len <= 5552u64);
   have zlib_prefix_count(old(len), len) == 0 by { unfold(zlib_prefix_count(old(len), len)); close(); }
   apply(zlib_batch_empty_components(old(buf)));
   have adler_spec_a(old(buf), zlib_prefix_count(old(len), len), 1) == 1 by { rewrite(zlib_prefix_count(old(len), len), 0); close(); }
   have adler_spec_b(old(buf), zlib_prefix_count(old(len), len), 1, 0) == 0 by { rewrite(zlib_prefix_count(old(len), len), 0); close(); }
   have to_integer(adler) == 1 by deduce(
    to_integer(adler) == adler_spec_a(old(buf), zlib_prefix_count(old(len), len), 1),
    adler_spec_a(old(buf), zlib_prefix_count(old(len), len), 1) == 1
   );
   have to_integer(sum2) == 0 by deduce(
    to_integer(sum2) == adler_spec_b(old(buf), zlib_prefix_count(old(len), len), 1, 0),
    adler_spec_b(old(buf), zlib_prefix_count(old(len), len), 1, 0) == 0
   );
   have viewable(buf[0u64..5552u64]) by close();
   mark batch_entry;
   step(); step();
   step_until(loop(2).entry);
   loop {
    decreases to_integer(n);
    invariant 1u32 <= n;
    invariant n <= 347u32;
    invariant len == 0u64;
    invariant old(len) == 5552u64;
    invariant buf == old(buf) + zlib_batch_count(n);
    invariant viewable(buf[0u64..16u64 * n as uint64]);
    invariant to_integer(adler) == 1 + adler_byte_sum(old(buf), zlib_batch_count(n));
    invariant to_integer(sum2) == to_integer(zlib_batch_count(n)) + adler_weighted_sum(old(buf), zlib_batch_count(n), zlib_batch_count(n));
    invariant to_integer(adler) <= 1 + 255 * to_integer(zlib_batch_count(n));
    invariant to_integer(sum2) <= 1415761 * to_integer(zlib_batch_count(n));
    initialize by {
     have n == 347u32 by close();
     have len == 0u64 by close();
     have buf == old(buf) by close();
     have to_integer(adler) == 1 by close();
     have to_integer(sum2) == 0 by close();
     have viewable(buf[0u64..5552u64]) by {
      have at(statement(7).statement(1).entry, viewable(buf[0u64..5552u64])) by { close(); }
      have separate(statement(7).statement(1).footprint, memory(buf[0u64..5552u64])) by { close(); }
      preserve(memory(buf[0u64..5552u64]), statement(7).statement(1));
     }
     have viewable(buf[0u64..16u64 * n as uint64]) by close();
     apply(zlib_batch_prefix_initial());
     have zlib_batch_count(n) == 0 by close();
     apply(adler_sum_empty(old(buf), 0));
     have buf == old(buf) + zlib_batch_count(n) by { rewrite(zlib_batch_count(n), 0); close(); }
     have to_integer(adler) == 1 + adler_byte_sum(old(buf), zlib_batch_count(n)) by {
      rewrite(zlib_batch_count(n), 0); rewrite(adler_byte_sum(old(buf), 0), 0); close();
     }
     have to_integer(sum2) == to_integer(zlib_batch_count(n)) + adler_weighted_sum(old(buf), zlib_batch_count(n), zlib_batch_count(n)) by {
      rewrite(zlib_batch_count(n), 0); rewrite(adler_weighted_sum(old(buf), 0, 0), 0); close();
     }
     have to_integer(adler) <= 1 + 255 * to_integer(zlib_batch_count(n)) by { rewrite(zlib_batch_count(n), 0); deduce(to_integer(adler) == 1); }
     have to_integer(sum2) <= 1415761 * to_integer(zlib_batch_count(n)) by { rewrite(zlib_batch_count(n), 0); deduce(to_integer(sum2) == 0); }
     close();
    }
    maintain by {
     apply(zlib_batch_prefix_limit(n));
     apply(zlib_batch_nonempty_prefix(n));
     apply(zlib_batch_remaining_limit(n));
     apply(zlib_batch_nonempty_remaining(n));
     have 16u64 <= 16u64 * n as uint64 by { unfold(zlib_batch_remaining(n)); close(); }
     have 16u64 * n as uint64 <= 5552u64 by { unfold(zlib_batch_remaining(n)); close(); }
     have 1u64 <= 16u64 * n as uint64 by deduce(16u64 <= 16u64 * n as uint64);
     have 16u64 * n as uint64 <= 9223372036854775807u64 by deduce(16u64 * n as uint64 <= 5552u64);
     apply(zlib_batch_cursor(old(buf), n));
     have buf == old(buf) + (5552u64 - zlib_batch_remaining(n)) by deduce(
      buf == old(buf) + zlib_batch_count(n),
      old(buf) + zlib_batch_count(n) == old(buf) + (5552u64 - zlib_batch_remaining(n))
     );
     have 5552u64 - zlib_batch_remaining(n) < 5552u64 by deduce(16u64 <= zlib_batch_remaining(n), zlib_batch_remaining(n) <= 5552u64);
     have 5552u64 - zlib_batch_remaining(n) < old(len) by {
      rewrite(old(len), 5552u64);
      deduce(5552u64 - zlib_batch_remaining(n) < 5552u64);
     }
     have old(len) <= 9223372036854775807u64 by {
      rewrite(old(len), 5552u64);
      close();
     }

     // Keep the original input view across the accumulator stores. The next
     // iteration uses the suffix after the sixteen bytes consumed here.
     mark before_block;
     have viewable(memory(at(before_block, buf)[0u64..16u64 * at(before_block, n) as uint64])) by close();
   step_until(assignment(adler, 5).entry);
   apply(zlib_batch_read_bound(n, 0u64));
   apply(zlib_batch_lane_defined(n, 0)); apply(zlib_batch_lane(n, 0));
   apply(zlib_batch_byte_lane(old(buf), n, 0));
   have buf[0] == old(buf)[zlib_batch_count(n)] by deduce(
    buf == old(buf) + zlib_batch_count(n),
    (old(buf) + zlib_batch_count(n))[0] == old(buf)[zlib_batch_count(n) + 0]
   );
   apply(zlib_native_component_step(old(buf), zlib_batch_count(n), adler, sum2, buf[0]));
   have viewable(buf[0u64..1u64]) by {
    have viewable(buf[0u64..16u64 * n as uint64]) by { close(); }
    have contains(memory(buf[0u64..16u64 * n as uint64]), memory(buf[0u64..1u64])) by {
     apply(click::separation::contains_subrange(buf, 0u64, 16u64 * n as uint64, 0u64, 1u64));
    }
    apply(click::separation::viewable_restrict(memory(buf[0u64..16u64 * n as uint64]), memory(buf[0u64..1u64])));
   }
   mark byte_0;
   step();
   step_until(assignment(sum2, 5).entry);
   step();
   have separate(loop(2).statement(0).statement(1).assignment(sum2, 0).footprint, memory(at(before_block, buf)[0u64..16u64 * at(before_block, n) as uint64])) by close();
   have viewable(memory(at(before_block, buf)[0u64..16u64 * at(before_block, n) as uint64])) by { preserve(memory(at(before_block, buf)[0u64..16u64 * at(before_block, n) as uint64]), loop(2).statement(0).statement(1).assignment(sum2, 0)); }
   have adler == at(byte_0, adler + buf[0] as uint32 as uint64) by close();
   have sum2 == at(byte_0, sum2 + (adler + buf[0] as uint32 as uint64)) by close();
   have to_integer(adler) == at(byte_0, to_integer(adler + buf[0] as uint32 as uint64)) by {
    rewrite(adler, at(byte_0, adler + buf[0] as uint32 as uint64));
    close();
   }
   have to_integer(adler) == 1 + adler_byte_sum(old(buf), zlib_batch_count(n) + 1) by {
    rewrite(to_integer(adler), at(byte_0, to_integer(adler + buf[0] as uint32 as uint64)));
    deduce(at(byte_0, to_integer(adler + buf[0] as uint32 as uint64)) == 1 + adler_byte_sum(old(buf), zlib_batch_count(n) + 1));
   }
   have to_integer(sum2) == at(byte_0, to_integer(sum2 + (adler + buf[0] as uint32 as uint64))) by {
    rewrite(sum2, at(byte_0, sum2 + (adler + buf[0] as uint32 as uint64)));
    close();
   }
   have to_integer(sum2) == to_integer(zlib_batch_count(n) + 1) + adler_weighted_sum(old(buf), zlib_batch_count(n) + 1, zlib_batch_count(n) + 1) by {
    rewrite(to_integer(sum2), at(byte_0, to_integer(sum2 + (adler + buf[0] as uint32 as uint64))));
    deduce(at(byte_0, to_integer(sum2 + (adler + buf[0] as uint32 as uint64))) == to_integer(zlib_batch_count(n) + 1) + adler_weighted_sum(old(buf), zlib_batch_count(n) + 1, zlib_batch_count(n) + 1));
   }
   have to_integer(adler) <= 1 + 255 * to_integer(zlib_batch_count(n) + 1) by deduce(
    adler == at(byte_0, adler + buf[0] as uint32 as uint64),
    at(byte_0, to_integer(adler + buf[0] as uint32 as uint64)) <= 1 + 255 * to_integer(zlib_batch_count(n) + 1)
   );
   have to_integer(sum2) <= 1415761 * to_integer(zlib_batch_count(n) + 1) by deduce(
    sum2 == at(byte_0, sum2 + (adler + buf[0] as uint32 as uint64)),
    at(byte_0, to_integer(sum2 + (adler + buf[0] as uint32 as uint64))) <= 1415761 * to_integer(zlib_batch_count(n) + 1)
   );
   have to_integer(adler) == 1 + adler_byte_sum(old(buf), (zlib_batch_count(n) + 1)) by close();
   have to_integer(sum2) == to_integer((zlib_batch_count(n) + 1)) + adler_weighted_sum(old(buf), (zlib_batch_count(n) + 1), (zlib_batch_count(n) + 1)) by close();
   have to_integer(adler) <= 1 + 255 * to_integer((zlib_batch_count(n) + 1)) by close();
   have to_integer(sum2) <= 1415761 * to_integer((zlib_batch_count(n) + 1)) by close();
   step_until(assignment(adler, 6).entry);
   apply(zlib_batch_read_bound(n, 1u64));
   apply(zlib_batch_lane_defined(n, 1)); apply(zlib_batch_lane(n, 1));
   have buf + 1 == old(buf) + (zlib_batch_count(n) + 1) by {
    rewrite(buf, old(buf) + zlib_batch_count(n));
    apply(integer::uint8_pointer_add_associate_int32(old(buf), zlib_batch_count(n), 1));
   }
   have buf[1] == old(buf)[zlib_batch_count(n) + 1] by {
    deduce(buf + 1 == old(buf) + (zlib_batch_count(n) + 1));
   }
   apply(zlib_native_component_step(old(buf), (zlib_batch_count(n) + 1), adler, sum2, buf[1]));
   mark byte_1;
   step();
   step_until(assignment(sum2, 6).entry);
   step();
   have separate(loop(2).statement(2).statement(1).assignment(sum2, 0).footprint, memory(at(before_block, buf)[0u64..16u64 * at(before_block, n) as uint64])) by close();
   have viewable(memory(at(before_block, buf)[0u64..16u64 * at(before_block, n) as uint64])) by { preserve(memory(at(before_block, buf)[0u64..16u64 * at(before_block, n) as uint64]), loop(2).statement(2).statement(1).assignment(sum2, 0)); }
   have adler == at(byte_1, adler + buf[1] as uint32 as uint64) by close();
   have sum2 == at(byte_1, sum2 + (adler + buf[1] as uint32 as uint64)) by close();
   have zlib_batch_count(n) + 2 == (zlib_batch_count(n) + 1) + 1 by close();
   have to_integer(adler) == at(byte_1, to_integer(adler + buf[1] as uint32 as uint64)) by {
    rewrite(adler, at(byte_1, adler + buf[1] as uint32 as uint64));
    close();
   }
   have to_integer(adler) == 1 + adler_byte_sum(old(buf), (zlib_batch_count(n) + 2)) by {
    rewrite(zlib_batch_count(n) + 2, (zlib_batch_count(n) + 1) + 1);
    rewrite(to_integer(adler), at(byte_1, to_integer(adler + buf[1] as uint32 as uint64)));
    deduce(at(byte_1, to_integer(adler + buf[1] as uint32 as uint64)) == 1 + adler_byte_sum(old(buf), (zlib_batch_count(n) + 1) + 1));
   }
   have to_integer(sum2) == at(byte_1, to_integer(sum2 + (adler + buf[1] as uint32 as uint64))) by {
    rewrite(sum2, at(byte_1, sum2 + (adler + buf[1] as uint32 as uint64)));
    close();
   }
   have to_integer(sum2) == to_integer((zlib_batch_count(n) + 2)) + adler_weighted_sum(old(buf), (zlib_batch_count(n) + 2), (zlib_batch_count(n) + 2)) by {
    rewrite(zlib_batch_count(n) + 2, (zlib_batch_count(n) + 1) + 1);
    rewrite(to_integer(sum2), at(byte_1, to_integer(sum2 + (adler + buf[1] as uint32 as uint64))));
    deduce(at(byte_1, to_integer(sum2 + (adler + buf[1] as uint32 as uint64))) == to_integer((zlib_batch_count(n) + 1) + 1) + adler_weighted_sum(old(buf), (zlib_batch_count(n) + 1) + 1, (zlib_batch_count(n) + 1) + 1));
   }
   have to_integer(adler) <= 1 + 255 * to_integer((zlib_batch_count(n) + 2)) by {
    rewrite(zlib_batch_count(n) + 2, (zlib_batch_count(n) + 1) + 1);
    deduce(
     adler == at(byte_1, adler + buf[1] as uint32 as uint64),
     at(byte_1, to_integer(adler + buf[1] as uint32 as uint64)) <= 1 + 255 * to_integer((zlib_batch_count(n) + 1) + 1)
    );
   }
   have to_integer(sum2) <= 1415761 * to_integer((zlib_batch_count(n) + 2)) by {
    rewrite(zlib_batch_count(n) + 2, (zlib_batch_count(n) + 1) + 1);
    deduce(
     sum2 == at(byte_1, sum2 + (adler + buf[1] as uint32 as uint64)),
     at(byte_1, to_integer(sum2 + (adler + buf[1] as uint32 as uint64))) <= 1415761 * to_integer((zlib_batch_count(n) + 1) + 1)
    );
   }
   step_until(assignment(adler, 7).entry);
   apply(zlib_batch_read_bound(n, 2u64));
   apply(zlib_batch_lane_defined(n, 2)); apply(zlib_batch_lane(n, 2));
   have buf + 2 == old(buf) + (zlib_batch_count(n) + 2) by {
    rewrite(buf, old(buf) + zlib_batch_count(n));
    apply(integer::uint8_pointer_add_associate_int32(old(buf), zlib_batch_count(n), 2));
   }
   have buf[2] == old(buf)[zlib_batch_count(n) + 2] by {
    deduce(buf + 2 == old(buf) + (zlib_batch_count(n) + 2));
   }
   apply(zlib_native_component_step(old(buf), (zlib_batch_count(n) + 2), adler, sum2, buf[2]));
   mark byte_2;
   step();
   step_until(assignment(sum2, 7).entry);
   step();
   have separate(loop(2).statement(5).statement(1).assignment(sum2, 0).footprint, memory(at(before_block, buf)[0u64..16u64 * at(before_block, n) as uint64])) by close();
   have viewable(memory(at(before_block, buf)[0u64..16u64 * at(before_block, n) as uint64])) by { preserve(memory(at(before_block, buf)[0u64..16u64 * at(before_block, n) as uint64]), loop(2).statement(5).statement(1).assignment(sum2, 0)); }
   have adler == at(byte_2, adler + buf[2] as uint32 as uint64) by close();
   have sum2 == at(byte_2, sum2 + (adler + buf[2] as uint32 as uint64)) by close();
   have zlib_batch_count(n) + 3 == (zlib_batch_count(n) + 2) + 1 by close();
   have to_integer(adler) == at(byte_2, to_integer(adler + buf[2] as uint32 as uint64)) by {
    rewrite(adler, at(byte_2, adler + buf[2] as uint32 as uint64));
    close();
   }
   have to_integer(adler) == 1 + adler_byte_sum(old(buf), (zlib_batch_count(n) + 3)) by {
    rewrite(zlib_batch_count(n) + 3, (zlib_batch_count(n) + 2) + 1);
    rewrite(to_integer(adler), at(byte_2, to_integer(adler + buf[2] as uint32 as uint64)));
    deduce(at(byte_2, to_integer(adler + buf[2] as uint32 as uint64)) == 1 + adler_byte_sum(old(buf), (zlib_batch_count(n) + 2) + 1));
   }
   have to_integer(sum2) == at(byte_2, to_integer(sum2 + (adler + buf[2] as uint32 as uint64))) by {
    rewrite(sum2, at(byte_2, sum2 + (adler + buf[2] as uint32 as uint64)));
    close();
   }
   have to_integer(sum2) == to_integer((zlib_batch_count(n) + 3)) + adler_weighted_sum(old(buf), (zlib_batch_count(n) + 3), (zlib_batch_count(n) + 3)) by {
    rewrite(zlib_batch_count(n) + 3, (zlib_batch_count(n) + 2) + 1);
    rewrite(to_integer(sum2), at(byte_2, to_integer(sum2 + (adler + buf[2] as uint32 as uint64))));
    deduce(at(byte_2, to_integer(sum2 + (adler + buf[2] as uint32 as uint64))) == to_integer((zlib_batch_count(n) + 2) + 1) + adler_weighted_sum(old(buf), (zlib_batch_count(n) + 2) + 1, (zlib_batch_count(n) + 2) + 1));
   }
   have to_integer(adler) <= 1 + 255 * to_integer((zlib_batch_count(n) + 3)) by {
    rewrite(zlib_batch_count(n) + 3, (zlib_batch_count(n) + 2) + 1);
    deduce(
     adler == at(byte_2, adler + buf[2] as uint32 as uint64),
     at(byte_2, to_integer(adler + buf[2] as uint32 as uint64)) <= 1 + 255 * to_integer((zlib_batch_count(n) + 2) + 1)
    );
   }
   have to_integer(sum2) <= 1415761 * to_integer((zlib_batch_count(n) + 3)) by {
    rewrite(zlib_batch_count(n) + 3, (zlib_batch_count(n) + 2) + 1);
    deduce(
     sum2 == at(byte_2, sum2 + (adler + buf[2] as uint32 as uint64)),
     at(byte_2, to_integer(sum2 + (adler + buf[2] as uint32 as uint64))) <= 1415761 * to_integer((zlib_batch_count(n) + 2) + 1)
    );
   }
   step_until(assignment(adler, 8).entry);
   apply(zlib_batch_read_bound(n, 3u64));
   apply(zlib_batch_lane_defined(n, 3)); apply(zlib_batch_lane(n, 3));
   have buf + 3 == old(buf) + (zlib_batch_count(n) + 3) by {
    rewrite(buf, old(buf) + zlib_batch_count(n));
    apply(integer::uint8_pointer_add_associate_int32(old(buf), zlib_batch_count(n), 3));
   }
   have buf[3] == old(buf)[zlib_batch_count(n) + 3] by {
    deduce(buf + 3 == old(buf) + (zlib_batch_count(n) + 3));
   }
   apply(zlib_native_component_step(old(buf), (zlib_batch_count(n) + 3), adler, sum2, buf[3]));
   mark byte_3;
   step();
   step_until(assignment(sum2, 8).entry);
   step();
   have separate(loop(2).statement(7).statement(1).assignment(sum2, 0).footprint, memory(at(before_block, buf)[0u64..16u64 * at(before_block, n) as uint64])) by close();
   have viewable(memory(at(before_block, buf)[0u64..16u64 * at(before_block, n) as uint64])) by { preserve(memory(at(before_block, buf)[0u64..16u64 * at(before_block, n) as uint64]), loop(2).statement(7).statement(1).assignment(sum2, 0)); }
   have adler == at(byte_3, adler + buf[3] as uint32 as uint64) by close();
   have sum2 == at(byte_3, sum2 + (adler + buf[3] as uint32 as uint64)) by close();
   have zlib_batch_count(n) + 4 == (zlib_batch_count(n) + 3) + 1 by close();
   have to_integer(adler) == at(byte_3, to_integer(adler + buf[3] as uint32 as uint64)) by {
    rewrite(adler, at(byte_3, adler + buf[3] as uint32 as uint64));
    close();
   }
   have to_integer(adler) == 1 + adler_byte_sum(old(buf), (zlib_batch_count(n) + 4)) by {
    rewrite(zlib_batch_count(n) + 4, (zlib_batch_count(n) + 3) + 1);
    rewrite(to_integer(adler), at(byte_3, to_integer(adler + buf[3] as uint32 as uint64)));
    deduce(at(byte_3, to_integer(adler + buf[3] as uint32 as uint64)) == 1 + adler_byte_sum(old(buf), (zlib_batch_count(n) + 3) + 1));
   }
   have to_integer(sum2) == at(byte_3, to_integer(sum2 + (adler + buf[3] as uint32 as uint64))) by {
    rewrite(sum2, at(byte_3, sum2 + (adler + buf[3] as uint32 as uint64)));
    close();
   }
   have to_integer(sum2) == to_integer((zlib_batch_count(n) + 4)) + adler_weighted_sum(old(buf), (zlib_batch_count(n) + 4), (zlib_batch_count(n) + 4)) by {
    rewrite(zlib_batch_count(n) + 4, (zlib_batch_count(n) + 3) + 1);
    rewrite(to_integer(sum2), at(byte_3, to_integer(sum2 + (adler + buf[3] as uint32 as uint64))));
    deduce(at(byte_3, to_integer(sum2 + (adler + buf[3] as uint32 as uint64))) == to_integer((zlib_batch_count(n) + 3) + 1) + adler_weighted_sum(old(buf), (zlib_batch_count(n) + 3) + 1, (zlib_batch_count(n) + 3) + 1));
   }
   have to_integer(adler) <= 1 + 255 * to_integer((zlib_batch_count(n) + 4)) by {
    rewrite(zlib_batch_count(n) + 4, (zlib_batch_count(n) + 3) + 1);
    deduce(
     adler == at(byte_3, adler + buf[3] as uint32 as uint64),
     at(byte_3, to_integer(adler + buf[3] as uint32 as uint64)) <= 1 + 255 * to_integer((zlib_batch_count(n) + 3) + 1)
    );
   }
   have to_integer(sum2) <= 1415761 * to_integer((zlib_batch_count(n) + 4)) by {
    rewrite(zlib_batch_count(n) + 4, (zlib_batch_count(n) + 3) + 1);
    deduce(
     sum2 == at(byte_3, sum2 + (adler + buf[3] as uint32 as uint64)),
     at(byte_3, to_integer(sum2 + (adler + buf[3] as uint32 as uint64))) <= 1415761 * to_integer((zlib_batch_count(n) + 3) + 1)
    );
   }
   step_until(assignment(adler, 9).entry);
   apply(zlib_batch_read_bound(n, 4u64));
   apply(zlib_batch_lane_defined(n, 4)); apply(zlib_batch_lane(n, 4));
   have buf + 4 == old(buf) + (zlib_batch_count(n) + 4) by {
    rewrite(buf, old(buf) + zlib_batch_count(n));
    apply(integer::uint8_pointer_add_associate_int32(old(buf), zlib_batch_count(n), 4));
   }
   have buf[4] == old(buf)[zlib_batch_count(n) + 4] by {
    deduce(buf + 4 == old(buf) + (zlib_batch_count(n) + 4));
   }
   apply(zlib_native_component_step(old(buf), (zlib_batch_count(n) + 4), adler, sum2, buf[4]));
   mark byte_4;
   step();
   step_until(assignment(sum2, 9).entry);
   step();
   have separate(loop(2).statement(11).statement(1).assignment(sum2, 0).footprint, memory(at(before_block, buf)[0u64..16u64 * at(before_block, n) as uint64])) by close();
   have viewable(memory(at(before_block, buf)[0u64..16u64 * at(before_block, n) as uint64])) by { preserve(memory(at(before_block, buf)[0u64..16u64 * at(before_block, n) as uint64]), loop(2).statement(11).statement(1).assignment(sum2, 0)); }
   have adler == at(byte_4, adler + buf[4] as uint32 as uint64) by close();
   have sum2 == at(byte_4, sum2 + (adler + buf[4] as uint32 as uint64)) by close();
   have zlib_batch_count(n) + 5 == (zlib_batch_count(n) + 4) + 1 by close();
   have to_integer(adler) == at(byte_4, to_integer(adler + buf[4] as uint32 as uint64)) by {
    rewrite(adler, at(byte_4, adler + buf[4] as uint32 as uint64));
    close();
   }
   have to_integer(adler) == 1 + adler_byte_sum(old(buf), (zlib_batch_count(n) + 5)) by {
    rewrite(zlib_batch_count(n) + 5, (zlib_batch_count(n) + 4) + 1);
    rewrite(to_integer(adler), at(byte_4, to_integer(adler + buf[4] as uint32 as uint64)));
    deduce(at(byte_4, to_integer(adler + buf[4] as uint32 as uint64)) == 1 + adler_byte_sum(old(buf), (zlib_batch_count(n) + 4) + 1));
   }
   have to_integer(sum2) == at(byte_4, to_integer(sum2 + (adler + buf[4] as uint32 as uint64))) by {
    rewrite(sum2, at(byte_4, sum2 + (adler + buf[4] as uint32 as uint64)));
    close();
   }
   have to_integer(sum2) == to_integer((zlib_batch_count(n) + 5)) + adler_weighted_sum(old(buf), (zlib_batch_count(n) + 5), (zlib_batch_count(n) + 5)) by {
    rewrite(zlib_batch_count(n) + 5, (zlib_batch_count(n) + 4) + 1);
    rewrite(to_integer(sum2), at(byte_4, to_integer(sum2 + (adler + buf[4] as uint32 as uint64))));
    deduce(at(byte_4, to_integer(sum2 + (adler + buf[4] as uint32 as uint64))) == to_integer((zlib_batch_count(n) + 4) + 1) + adler_weighted_sum(old(buf), (zlib_batch_count(n) + 4) + 1, (zlib_batch_count(n) + 4) + 1));
   }
   have to_integer(adler) <= 1 + 255 * to_integer((zlib_batch_count(n) + 5)) by {
    rewrite(zlib_batch_count(n) + 5, (zlib_batch_count(n) + 4) + 1);
    deduce(
     adler == at(byte_4, adler + buf[4] as uint32 as uint64),
     at(byte_4, to_integer(adler + buf[4] as uint32 as uint64)) <= 1 + 255 * to_integer((zlib_batch_count(n) + 4) + 1)
    );
   }
   have to_integer(sum2) <= 1415761 * to_integer((zlib_batch_count(n) + 5)) by {
    rewrite(zlib_batch_count(n) + 5, (zlib_batch_count(n) + 4) + 1);
    deduce(
     sum2 == at(byte_4, sum2 + (adler + buf[4] as uint32 as uint64)),
     at(byte_4, to_integer(sum2 + (adler + buf[4] as uint32 as uint64))) <= 1415761 * to_integer((zlib_batch_count(n) + 4) + 1)
    );
   }
   step_until(assignment(adler, 10).entry);
   apply(zlib_batch_read_bound(n, 5u64));
   apply(zlib_batch_lane_defined(n, 5)); apply(zlib_batch_lane(n, 5));
   have buf + 5 == old(buf) + (zlib_batch_count(n) + 5) by {
    rewrite(buf, old(buf) + zlib_batch_count(n));
    apply(integer::uint8_pointer_add_associate_int32(old(buf), zlib_batch_count(n), 5));
   }
   have buf[5] == old(buf)[zlib_batch_count(n) + 5] by {
    deduce(buf + 5 == old(buf) + (zlib_batch_count(n) + 5));
   }
   apply(zlib_native_component_step(old(buf), (zlib_batch_count(n) + 5), adler, sum2, buf[5]));
   mark byte_5;
   step();
   step_until(assignment(sum2, 10).entry);
   step();
   have separate(loop(2).statement(13).statement(1).assignment(sum2, 0).footprint, memory(at(before_block, buf)[0u64..16u64 * at(before_block, n) as uint64])) by close();
   have viewable(memory(at(before_block, buf)[0u64..16u64 * at(before_block, n) as uint64])) by { preserve(memory(at(before_block, buf)[0u64..16u64 * at(before_block, n) as uint64]), loop(2).statement(13).statement(1).assignment(sum2, 0)); }
   have adler == at(byte_5, adler + buf[5] as uint32 as uint64) by close();
   have sum2 == at(byte_5, sum2 + (adler + buf[5] as uint32 as uint64)) by close();
   have zlib_batch_count(n) + 6 == (zlib_batch_count(n) + 5) + 1 by close();
   have to_integer(adler) == at(byte_5, to_integer(adler + buf[5] as uint32 as uint64)) by {
    rewrite(adler, at(byte_5, adler + buf[5] as uint32 as uint64));
    close();
   }
   have to_integer(adler) == 1 + adler_byte_sum(old(buf), (zlib_batch_count(n) + 6)) by {
    rewrite(zlib_batch_count(n) + 6, (zlib_batch_count(n) + 5) + 1);
    rewrite(to_integer(adler), at(byte_5, to_integer(adler + buf[5] as uint32 as uint64)));
    deduce(at(byte_5, to_integer(adler + buf[5] as uint32 as uint64)) == 1 + adler_byte_sum(old(buf), (zlib_batch_count(n) + 5) + 1));
   }
   have to_integer(sum2) == at(byte_5, to_integer(sum2 + (adler + buf[5] as uint32 as uint64))) by {
    rewrite(sum2, at(byte_5, sum2 + (adler + buf[5] as uint32 as uint64)));
    close();
   }
   have to_integer(sum2) == to_integer((zlib_batch_count(n) + 6)) + adler_weighted_sum(old(buf), (zlib_batch_count(n) + 6), (zlib_batch_count(n) + 6)) by {
    rewrite(zlib_batch_count(n) + 6, (zlib_batch_count(n) + 5) + 1);
    rewrite(to_integer(sum2), at(byte_5, to_integer(sum2 + (adler + buf[5] as uint32 as uint64))));
    deduce(at(byte_5, to_integer(sum2 + (adler + buf[5] as uint32 as uint64))) == to_integer((zlib_batch_count(n) + 5) + 1) + adler_weighted_sum(old(buf), (zlib_batch_count(n) + 5) + 1, (zlib_batch_count(n) + 5) + 1));
   }
   have to_integer(adler) <= 1 + 255 * to_integer((zlib_batch_count(n) + 6)) by {
    rewrite(zlib_batch_count(n) + 6, (zlib_batch_count(n) + 5) + 1);
    deduce(
     adler == at(byte_5, adler + buf[5] as uint32 as uint64),
     at(byte_5, to_integer(adler + buf[5] as uint32 as uint64)) <= 1 + 255 * to_integer((zlib_batch_count(n) + 5) + 1)
    );
   }
   have to_integer(sum2) <= 1415761 * to_integer((zlib_batch_count(n) + 6)) by {
    rewrite(zlib_batch_count(n) + 6, (zlib_batch_count(n) + 5) + 1);
    deduce(
     sum2 == at(byte_5, sum2 + (adler + buf[5] as uint32 as uint64)),
     at(byte_5, to_integer(sum2 + (adler + buf[5] as uint32 as uint64))) <= 1415761 * to_integer((zlib_batch_count(n) + 5) + 1)
    );
   }
   step_until(assignment(adler, 11).entry);
   apply(zlib_batch_read_bound(n, 6u64));
   apply(zlib_batch_lane_defined(n, 6)); apply(zlib_batch_lane(n, 6));
   have buf + 6 == old(buf) + (zlib_batch_count(n) + 6) by {
    rewrite(buf, old(buf) + zlib_batch_count(n));
    apply(integer::uint8_pointer_add_associate_int32(old(buf), zlib_batch_count(n), 6));
   }
   have buf[6] == old(buf)[zlib_batch_count(n) + 6] by {
    deduce(buf + 6 == old(buf) + (zlib_batch_count(n) + 6));
   }
   apply(zlib_native_component_step(old(buf), (zlib_batch_count(n) + 6), adler, sum2, buf[6]));
   mark byte_6;
   step();
   step_until(assignment(sum2, 11).entry);
   step();
   have separate(loop(2).statement(16).statement(1).assignment(sum2, 0).footprint, memory(at(before_block, buf)[0u64..16u64 * at(before_block, n) as uint64])) by close();
   have viewable(memory(at(before_block, buf)[0u64..16u64 * at(before_block, n) as uint64])) by { preserve(memory(at(before_block, buf)[0u64..16u64 * at(before_block, n) as uint64]), loop(2).statement(16).statement(1).assignment(sum2, 0)); }
   have adler == at(byte_6, adler + buf[6] as uint32 as uint64) by close();
   have sum2 == at(byte_6, sum2 + (adler + buf[6] as uint32 as uint64)) by close();
   have zlib_batch_count(n) + 7 == (zlib_batch_count(n) + 6) + 1 by close();
   have to_integer(adler) == at(byte_6, to_integer(adler + buf[6] as uint32 as uint64)) by {
    rewrite(adler, at(byte_6, adler + buf[6] as uint32 as uint64));
    close();
   }
   have to_integer(adler) == 1 + adler_byte_sum(old(buf), (zlib_batch_count(n) + 7)) by {
    rewrite(zlib_batch_count(n) + 7, (zlib_batch_count(n) + 6) + 1);
    rewrite(to_integer(adler), at(byte_6, to_integer(adler + buf[6] as uint32 as uint64)));
    deduce(at(byte_6, to_integer(adler + buf[6] as uint32 as uint64)) == 1 + adler_byte_sum(old(buf), (zlib_batch_count(n) + 6) + 1));
   }
   have to_integer(sum2) == at(byte_6, to_integer(sum2 + (adler + buf[6] as uint32 as uint64))) by {
    rewrite(sum2, at(byte_6, sum2 + (adler + buf[6] as uint32 as uint64)));
    close();
   }
   have to_integer(sum2) == to_integer((zlib_batch_count(n) + 7)) + adler_weighted_sum(old(buf), (zlib_batch_count(n) + 7), (zlib_batch_count(n) + 7)) by {
    rewrite(zlib_batch_count(n) + 7, (zlib_batch_count(n) + 6) + 1);
    rewrite(to_integer(sum2), at(byte_6, to_integer(sum2 + (adler + buf[6] as uint32 as uint64))));
    deduce(at(byte_6, to_integer(sum2 + (adler + buf[6] as uint32 as uint64))) == to_integer((zlib_batch_count(n) + 6) + 1) + adler_weighted_sum(old(buf), (zlib_batch_count(n) + 6) + 1, (zlib_batch_count(n) + 6) + 1));
   }
   have to_integer(adler) <= 1 + 255 * to_integer((zlib_batch_count(n) + 7)) by {
    rewrite(zlib_batch_count(n) + 7, (zlib_batch_count(n) + 6) + 1);
    deduce(
     adler == at(byte_6, adler + buf[6] as uint32 as uint64),
     at(byte_6, to_integer(adler + buf[6] as uint32 as uint64)) <= 1 + 255 * to_integer((zlib_batch_count(n) + 6) + 1)
    );
   }
   have to_integer(sum2) <= 1415761 * to_integer((zlib_batch_count(n) + 7)) by {
    rewrite(zlib_batch_count(n) + 7, (zlib_batch_count(n) + 6) + 1);
    deduce(
     sum2 == at(byte_6, sum2 + (adler + buf[6] as uint32 as uint64)),
     at(byte_6, to_integer(sum2 + (adler + buf[6] as uint32 as uint64))) <= 1415761 * to_integer((zlib_batch_count(n) + 6) + 1)
    );
   }
   step_until(assignment(adler, 12).entry);
   apply(zlib_batch_read_bound(n, 7u64));
   apply(zlib_batch_lane_defined(n, 7)); apply(zlib_batch_lane(n, 7));
   have buf + 7 == old(buf) + (zlib_batch_count(n) + 7) by {
    rewrite(buf, old(buf) + zlib_batch_count(n));
    apply(integer::uint8_pointer_add_associate_int32(old(buf), zlib_batch_count(n), 7));
   }
   have buf[7] == old(buf)[zlib_batch_count(n) + 7] by {
    deduce(buf + 7 == old(buf) + (zlib_batch_count(n) + 7));
   }
   apply(zlib_native_component_step(old(buf), (zlib_batch_count(n) + 7), adler, sum2, buf[7]));
   mark byte_7;
   step();
   step_until(assignment(sum2, 12).entry);
   step();
   have separate(loop(2).statement(18).statement(1).assignment(sum2, 0).footprint, memory(at(before_block, buf)[0u64..16u64 * at(before_block, n) as uint64])) by close();
   have viewable(memory(at(before_block, buf)[0u64..16u64 * at(before_block, n) as uint64])) by { preserve(memory(at(before_block, buf)[0u64..16u64 * at(before_block, n) as uint64]), loop(2).statement(18).statement(1).assignment(sum2, 0)); }
   have adler == at(byte_7, adler + buf[7] as uint32 as uint64) by close();
   have sum2 == at(byte_7, sum2 + (adler + buf[7] as uint32 as uint64)) by close();
   have zlib_batch_count(n) + 8 == (zlib_batch_count(n) + 7) + 1 by close();
   have to_integer(adler) == at(byte_7, to_integer(adler + buf[7] as uint32 as uint64)) by {
    rewrite(adler, at(byte_7, adler + buf[7] as uint32 as uint64));
    close();
   }
   have to_integer(zlib_batch_count(n)) + 8 <= 2147483647 by deduce(to_integer(zlib_batch_count(n)) <= 5536);
   have to_integer(zlib_batch_count(n)) + 8 >= -2147483648 by deduce(0 <= to_integer(zlib_batch_count(n)));
   have to_integer(adler) == 1 + adler_byte_sum(old(buf), (zlib_batch_count(n) + 8)) by {
    rewrite(zlib_batch_count(n) + 8, (zlib_batch_count(n) + 7) + 1);
    rewrite(to_integer(adler), at(byte_7, to_integer(adler + buf[7] as uint32 as uint64)));
    deduce(at(byte_7, to_integer(adler + buf[7] as uint32 as uint64)) == 1 + adler_byte_sum(old(buf), (zlib_batch_count(n) + 7) + 1));
   }
   have to_integer(sum2) == at(byte_7, to_integer(sum2 + (adler + buf[7] as uint32 as uint64))) by {
    rewrite(sum2, at(byte_7, sum2 + (adler + buf[7] as uint32 as uint64)));
    close();
   }
   have to_integer(sum2) == to_integer((zlib_batch_count(n) + 8)) + adler_weighted_sum(old(buf), (zlib_batch_count(n) + 8), (zlib_batch_count(n) + 8)) by {
    rewrite(zlib_batch_count(n) + 8, (zlib_batch_count(n) + 7) + 1);
    rewrite(to_integer(sum2), at(byte_7, to_integer(sum2 + (adler + buf[7] as uint32 as uint64))));
    deduce(at(byte_7, to_integer(sum2 + (adler + buf[7] as uint32 as uint64))) == to_integer((zlib_batch_count(n) + 7) + 1) + adler_weighted_sum(old(buf), (zlib_batch_count(n) + 7) + 1, (zlib_batch_count(n) + 7) + 1));
   }
   have to_integer(adler) <= 1 + 255 * to_integer((zlib_batch_count(n) + 8)) by {
    rewrite(zlib_batch_count(n) + 8, (zlib_batch_count(n) + 7) + 1);
    deduce(
     adler == at(byte_7, adler + buf[7] as uint32 as uint64),
     at(byte_7, to_integer(adler + buf[7] as uint32 as uint64)) <= 1 + 255 * to_integer((zlib_batch_count(n) + 7) + 1)
    );
   }
   have to_integer(sum2) <= 1415761 * to_integer((zlib_batch_count(n) + 8)) by {
    rewrite(zlib_batch_count(n) + 8, (zlib_batch_count(n) + 7) + 1);
    deduce(
     sum2 == at(byte_7, sum2 + (adler + buf[7] as uint32 as uint64)),
     at(byte_7, to_integer(sum2 + (adler + buf[7] as uint32 as uint64))) <= 1415761 * to_integer((zlib_batch_count(n) + 7) + 1)
    );
   }
   step_until(assignment(adler, 13).entry);
   apply(zlib_batch_read_bound(n, 8u64));
   apply(zlib_batch_lane_defined(n, 8)); apply(zlib_batch_lane(n, 8));
   have buf + 8 == old(buf) + (zlib_batch_count(n) + 8) by {
    rewrite(buf, old(buf) + zlib_batch_count(n));
    apply(integer::uint8_pointer_add_associate_int32(old(buf), zlib_batch_count(n), 8));
   }
   have buf[8] == old(buf)[zlib_batch_count(n) + 8] by {
    deduce(buf + 8 == old(buf) + (zlib_batch_count(n) + 8));
   }
   apply(zlib_native_component_step(old(buf), (zlib_batch_count(n) + 8), adler, sum2, buf[8]));
   mark byte_8;
   step();
   step_until(assignment(sum2, 13).entry);
   step();
   have separate(loop(2).statement(23).statement(1).assignment(sum2, 0).footprint, memory(at(before_block, buf)[0u64..16u64 * at(before_block, n) as uint64])) by close();
   have viewable(memory(at(before_block, buf)[0u64..16u64 * at(before_block, n) as uint64])) by { preserve(memory(at(before_block, buf)[0u64..16u64 * at(before_block, n) as uint64]), loop(2).statement(23).statement(1).assignment(sum2, 0)); }
   have adler == at(byte_8, adler + buf[8] as uint32 as uint64) by close();
   have sum2 == at(byte_8, sum2 + (adler + buf[8] as uint32 as uint64)) by close();
   have zlib_batch_count(n) + 9 == (zlib_batch_count(n) + 8) + 1 by close();
   have to_integer(adler) == at(byte_8, to_integer(adler + buf[8] as uint32 as uint64)) by {
    rewrite(adler, at(byte_8, adler + buf[8] as uint32 as uint64));
    close();
   }
   have to_integer(zlib_batch_count(n)) + 9 <= 2147483647 by deduce(to_integer(zlib_batch_count(n)) <= 5536);
   have to_integer(zlib_batch_count(n)) + 9 >= -2147483648 by deduce(0 <= to_integer(zlib_batch_count(n)));
   have to_integer(adler) == 1 + adler_byte_sum(old(buf), (zlib_batch_count(n) + 9)) by {
    rewrite(zlib_batch_count(n) + 9, (zlib_batch_count(n) + 8) + 1);
    rewrite(to_integer(adler), at(byte_8, to_integer(adler + buf[8] as uint32 as uint64)));
    deduce(at(byte_8, to_integer(adler + buf[8] as uint32 as uint64)) == 1 + adler_byte_sum(old(buf), (zlib_batch_count(n) + 8) + 1));
   }
   have to_integer(sum2) == at(byte_8, to_integer(sum2 + (adler + buf[8] as uint32 as uint64))) by {
    rewrite(sum2, at(byte_8, sum2 + (adler + buf[8] as uint32 as uint64)));
    close();
   }
   have to_integer(sum2) == to_integer((zlib_batch_count(n) + 9)) + adler_weighted_sum(old(buf), (zlib_batch_count(n) + 9), (zlib_batch_count(n) + 9)) by {
    rewrite(zlib_batch_count(n) + 9, (zlib_batch_count(n) + 8) + 1);
    rewrite(to_integer(sum2), at(byte_8, to_integer(sum2 + (adler + buf[8] as uint32 as uint64))));
    deduce(at(byte_8, to_integer(sum2 + (adler + buf[8] as uint32 as uint64))) == to_integer((zlib_batch_count(n) + 8) + 1) + adler_weighted_sum(old(buf), (zlib_batch_count(n) + 8) + 1, (zlib_batch_count(n) + 8) + 1));
   }
   have to_integer(adler) <= 1 + 255 * to_integer((zlib_batch_count(n) + 9)) by {
    rewrite(zlib_batch_count(n) + 9, (zlib_batch_count(n) + 8) + 1);
    deduce(
     adler == at(byte_8, adler + buf[8] as uint32 as uint64),
     at(byte_8, to_integer(adler + buf[8] as uint32 as uint64)) <= 1 + 255 * to_integer((zlib_batch_count(n) + 8) + 1)
    );
   }
   have to_integer(sum2) <= 1415761 * to_integer((zlib_batch_count(n) + 9)) by {
    rewrite(zlib_batch_count(n) + 9, (zlib_batch_count(n) + 8) + 1);
    deduce(
     sum2 == at(byte_8, sum2 + (adler + buf[8] as uint32 as uint64)),
     at(byte_8, to_integer(sum2 + (adler + buf[8] as uint32 as uint64))) <= 1415761 * to_integer((zlib_batch_count(n) + 8) + 1)
    );
   }
   step_until(assignment(adler, 14).entry);
   apply(zlib_batch_read_bound(n, 9u64));
   apply(zlib_batch_lane_defined(n, 9)); apply(zlib_batch_lane(n, 9));
   have buf + 9 == old(buf) + (zlib_batch_count(n) + 9) by {
    rewrite(buf, old(buf) + zlib_batch_count(n));
    apply(integer::uint8_pointer_add_associate_int32(old(buf), zlib_batch_count(n), 9));
   }
   have buf[9] == old(buf)[zlib_batch_count(n) + 9] by {
    deduce(buf + 9 == old(buf) + (zlib_batch_count(n) + 9));
   }
   apply(zlib_native_component_step(old(buf), (zlib_batch_count(n) + 9), adler, sum2, buf[9]));
   mark byte_9;
   step();
   step_until(assignment(sum2, 14).entry);
   step();
   have separate(loop(2).statement(25).statement(1).assignment(sum2, 0).footprint, memory(at(before_block, buf)[0u64..16u64 * at(before_block, n) as uint64])) by close();
   have viewable(memory(at(before_block, buf)[0u64..16u64 * at(before_block, n) as uint64])) by { preserve(memory(at(before_block, buf)[0u64..16u64 * at(before_block, n) as uint64]), loop(2).statement(25).statement(1).assignment(sum2, 0)); }
   have adler == at(byte_9, adler + buf[9] as uint32 as uint64) by close();
   have sum2 == at(byte_9, sum2 + (adler + buf[9] as uint32 as uint64)) by close();
   have zlib_batch_count(n) + 10 == (zlib_batch_count(n) + 9) + 1 by close();
   have to_integer(adler) == at(byte_9, to_integer(adler + buf[9] as uint32 as uint64)) by {
    rewrite(adler, at(byte_9, adler + buf[9] as uint32 as uint64));
    close();
   }
   have to_integer(zlib_batch_count(n)) + 10 <= 2147483647 by deduce(to_integer(zlib_batch_count(n)) <= 5536);
   have to_integer(zlib_batch_count(n)) + 10 >= -2147483648 by deduce(0 <= to_integer(zlib_batch_count(n)));
   have to_integer(adler) == 1 + adler_byte_sum(old(buf), (zlib_batch_count(n) + 10)) by {
    rewrite(zlib_batch_count(n) + 10, (zlib_batch_count(n) + 9) + 1);
    rewrite(to_integer(adler), at(byte_9, to_integer(adler + buf[9] as uint32 as uint64)));
    deduce(at(byte_9, to_integer(adler + buf[9] as uint32 as uint64)) == 1 + adler_byte_sum(old(buf), (zlib_batch_count(n) + 9) + 1));
   }
   have to_integer(sum2) == at(byte_9, to_integer(sum2 + (adler + buf[9] as uint32 as uint64))) by {
    rewrite(sum2, at(byte_9, sum2 + (adler + buf[9] as uint32 as uint64)));
    close();
   }
   have to_integer(sum2) == to_integer((zlib_batch_count(n) + 10)) + adler_weighted_sum(old(buf), (zlib_batch_count(n) + 10), (zlib_batch_count(n) + 10)) by {
    rewrite(zlib_batch_count(n) + 10, (zlib_batch_count(n) + 9) + 1);
    rewrite(to_integer(sum2), at(byte_9, to_integer(sum2 + (adler + buf[9] as uint32 as uint64))));
    deduce(at(byte_9, to_integer(sum2 + (adler + buf[9] as uint32 as uint64))) == to_integer((zlib_batch_count(n) + 9) + 1) + adler_weighted_sum(old(buf), (zlib_batch_count(n) + 9) + 1, (zlib_batch_count(n) + 9) + 1));
   }
   have to_integer(adler) <= 1 + 255 * to_integer((zlib_batch_count(n) + 10)) by {
    rewrite(zlib_batch_count(n) + 10, (zlib_batch_count(n) + 9) + 1);
    deduce(
     adler == at(byte_9, adler + buf[9] as uint32 as uint64),
     at(byte_9, to_integer(adler + buf[9] as uint32 as uint64)) <= 1 + 255 * to_integer((zlib_batch_count(n) + 9) + 1)
    );
   }
   have to_integer(sum2) <= 1415761 * to_integer((zlib_batch_count(n) + 10)) by {
    rewrite(zlib_batch_count(n) + 10, (zlib_batch_count(n) + 9) + 1);
    deduce(
     sum2 == at(byte_9, sum2 + (adler + buf[9] as uint32 as uint64)),
     at(byte_9, to_integer(sum2 + (adler + buf[9] as uint32 as uint64))) <= 1415761 * to_integer((zlib_batch_count(n) + 9) + 1)
    );
   }
   step_until(assignment(adler, 15).entry);
   apply(zlib_batch_read_bound(n, 10u64));
   apply(zlib_batch_lane_defined(n, 10)); apply(zlib_batch_lane(n, 10));
   have buf + 10 == old(buf) + (zlib_batch_count(n) + 10) by {
    rewrite(buf, old(buf) + zlib_batch_count(n));
    apply(integer::uint8_pointer_add_associate_int32(old(buf), zlib_batch_count(n), 10));
   }
   have buf[10] == old(buf)[zlib_batch_count(n) + 10] by {
    deduce(buf + 10 == old(buf) + (zlib_batch_count(n) + 10));
   }
   apply(zlib_native_component_step(old(buf), (zlib_batch_count(n) + 10), adler, sum2, buf[10]));
   mark byte_10;
   step();
   step_until(assignment(sum2, 15).entry);
   step();
   have separate(loop(2).statement(28).statement(1).assignment(sum2, 0).footprint, memory(at(before_block, buf)[0u64..16u64 * at(before_block, n) as uint64])) by close();
   have viewable(memory(at(before_block, buf)[0u64..16u64 * at(before_block, n) as uint64])) by { preserve(memory(at(before_block, buf)[0u64..16u64 * at(before_block, n) as uint64]), loop(2).statement(28).statement(1).assignment(sum2, 0)); }
   have adler == at(byte_10, adler + buf[10] as uint32 as uint64) by close();
   have sum2 == at(byte_10, sum2 + (adler + buf[10] as uint32 as uint64)) by close();
   have zlib_batch_count(n) + 11 == (zlib_batch_count(n) + 10) + 1 by close();
   have to_integer(adler) == at(byte_10, to_integer(adler + buf[10] as uint32 as uint64)) by {
    rewrite(adler, at(byte_10, adler + buf[10] as uint32 as uint64));
    close();
   }
   have to_integer(zlib_batch_count(n)) + 11 <= 2147483647 by deduce(to_integer(zlib_batch_count(n)) <= 5536);
   have to_integer(zlib_batch_count(n)) + 11 >= -2147483648 by deduce(0 <= to_integer(zlib_batch_count(n)));
   have to_integer(adler) == 1 + adler_byte_sum(old(buf), (zlib_batch_count(n) + 11)) by {
    rewrite(zlib_batch_count(n) + 11, (zlib_batch_count(n) + 10) + 1);
    rewrite(to_integer(adler), at(byte_10, to_integer(adler + buf[10] as uint32 as uint64)));
    deduce(at(byte_10, to_integer(adler + buf[10] as uint32 as uint64)) == 1 + adler_byte_sum(old(buf), (zlib_batch_count(n) + 10) + 1));
   }
   have to_integer(sum2) == at(byte_10, to_integer(sum2 + (adler + buf[10] as uint32 as uint64))) by {
    rewrite(sum2, at(byte_10, sum2 + (adler + buf[10] as uint32 as uint64)));
    close();
   }
   have to_integer(sum2) == to_integer((zlib_batch_count(n) + 11)) + adler_weighted_sum(old(buf), (zlib_batch_count(n) + 11), (zlib_batch_count(n) + 11)) by {
    rewrite(zlib_batch_count(n) + 11, (zlib_batch_count(n) + 10) + 1);
    rewrite(to_integer(sum2), at(byte_10, to_integer(sum2 + (adler + buf[10] as uint32 as uint64))));
    deduce(at(byte_10, to_integer(sum2 + (adler + buf[10] as uint32 as uint64))) == to_integer((zlib_batch_count(n) + 10) + 1) + adler_weighted_sum(old(buf), (zlib_batch_count(n) + 10) + 1, (zlib_batch_count(n) + 10) + 1));
   }
   have to_integer(adler) <= 1 + 255 * to_integer((zlib_batch_count(n) + 11)) by {
    rewrite(zlib_batch_count(n) + 11, (zlib_batch_count(n) + 10) + 1);
    deduce(
     adler == at(byte_10, adler + buf[10] as uint32 as uint64),
     at(byte_10, to_integer(adler + buf[10] as uint32 as uint64)) <= 1 + 255 * to_integer((zlib_batch_count(n) + 10) + 1)
    );
   }
   have to_integer(sum2) <= 1415761 * to_integer((zlib_batch_count(n) + 11)) by {
    rewrite(zlib_batch_count(n) + 11, (zlib_batch_count(n) + 10) + 1);
    deduce(
     sum2 == at(byte_10, sum2 + (adler + buf[10] as uint32 as uint64)),
     at(byte_10, to_integer(sum2 + (adler + buf[10] as uint32 as uint64))) <= 1415761 * to_integer((zlib_batch_count(n) + 10) + 1)
    );
   }
   step_until(assignment(adler, 16).entry);
   apply(zlib_batch_read_bound(n, 11u64));
   apply(zlib_batch_lane_defined(n, 11)); apply(zlib_batch_lane(n, 11));
   have buf + 11 == old(buf) + (zlib_batch_count(n) + 11) by {
    rewrite(buf, old(buf) + zlib_batch_count(n));
    apply(integer::uint8_pointer_add_associate_int32(old(buf), zlib_batch_count(n), 11));
   }
   have buf[11] == old(buf)[zlib_batch_count(n) + 11] by {
    deduce(buf + 11 == old(buf) + (zlib_batch_count(n) + 11));
   }
   apply(zlib_native_component_step(old(buf), (zlib_batch_count(n) + 11), adler, sum2, buf[11]));
   mark byte_11;
   step();
   step_until(assignment(sum2, 16).entry);
   step();
   have separate(loop(2).statement(30).statement(1).assignment(sum2, 0).footprint, memory(at(before_block, buf)[0u64..16u64 * at(before_block, n) as uint64])) by close();
   have viewable(memory(at(before_block, buf)[0u64..16u64 * at(before_block, n) as uint64])) by { preserve(memory(at(before_block, buf)[0u64..16u64 * at(before_block, n) as uint64]), loop(2).statement(30).statement(1).assignment(sum2, 0)); }
   have adler == at(byte_11, adler + buf[11] as uint32 as uint64) by close();
   have sum2 == at(byte_11, sum2 + (adler + buf[11] as uint32 as uint64)) by close();
   have zlib_batch_count(n) + 12 == (zlib_batch_count(n) + 11) + 1 by close();
   have to_integer(adler) == at(byte_11, to_integer(adler + buf[11] as uint32 as uint64)) by {
    rewrite(adler, at(byte_11, adler + buf[11] as uint32 as uint64));
    close();
   }
   have to_integer(zlib_batch_count(n)) + 12 <= 2147483647 by deduce(to_integer(zlib_batch_count(n)) <= 5536);
   have to_integer(zlib_batch_count(n)) + 12 >= -2147483648 by deduce(0 <= to_integer(zlib_batch_count(n)));
   have to_integer(adler) == 1 + adler_byte_sum(old(buf), (zlib_batch_count(n) + 12)) by {
    rewrite(zlib_batch_count(n) + 12, (zlib_batch_count(n) + 11) + 1);
    rewrite(to_integer(adler), at(byte_11, to_integer(adler + buf[11] as uint32 as uint64)));
    deduce(at(byte_11, to_integer(adler + buf[11] as uint32 as uint64)) == 1 + adler_byte_sum(old(buf), (zlib_batch_count(n) + 11) + 1));
   }
   have to_integer(sum2) == at(byte_11, to_integer(sum2 + (adler + buf[11] as uint32 as uint64))) by {
    rewrite(sum2, at(byte_11, sum2 + (adler + buf[11] as uint32 as uint64)));
    close();
   }
   have to_integer(sum2) == to_integer((zlib_batch_count(n) + 12)) + adler_weighted_sum(old(buf), (zlib_batch_count(n) + 12), (zlib_batch_count(n) + 12)) by {
    rewrite(zlib_batch_count(n) + 12, (zlib_batch_count(n) + 11) + 1);
    rewrite(to_integer(sum2), at(byte_11, to_integer(sum2 + (adler + buf[11] as uint32 as uint64))));
    deduce(at(byte_11, to_integer(sum2 + (adler + buf[11] as uint32 as uint64))) == to_integer((zlib_batch_count(n) + 11) + 1) + adler_weighted_sum(old(buf), (zlib_batch_count(n) + 11) + 1, (zlib_batch_count(n) + 11) + 1));
   }
   have to_integer(adler) <= 1 + 255 * to_integer((zlib_batch_count(n) + 12)) by {
    rewrite(zlib_batch_count(n) + 12, (zlib_batch_count(n) + 11) + 1);
    deduce(
     adler == at(byte_11, adler + buf[11] as uint32 as uint64),
     at(byte_11, to_integer(adler + buf[11] as uint32 as uint64)) <= 1 + 255 * to_integer((zlib_batch_count(n) + 11) + 1)
    );
   }
   have to_integer(sum2) <= 1415761 * to_integer((zlib_batch_count(n) + 12)) by {
    rewrite(zlib_batch_count(n) + 12, (zlib_batch_count(n) + 11) + 1);
    deduce(
     sum2 == at(byte_11, sum2 + (adler + buf[11] as uint32 as uint64)),
     at(byte_11, to_integer(sum2 + (adler + buf[11] as uint32 as uint64))) <= 1415761 * to_integer((zlib_batch_count(n) + 11) + 1)
    );
   }
   step_until(assignment(adler, 17).entry);
   apply(zlib_batch_read_bound(n, 12u64));
   apply(zlib_batch_lane_defined(n, 12)); apply(zlib_batch_lane(n, 12));
   have buf + 12 == old(buf) + (zlib_batch_count(n) + 12) by {
    rewrite(buf, old(buf) + zlib_batch_count(n));
    apply(integer::uint8_pointer_add_associate_int32(old(buf), zlib_batch_count(n), 12));
   }
   have buf[12] == old(buf)[zlib_batch_count(n) + 12] by {
    deduce(buf + 12 == old(buf) + (zlib_batch_count(n) + 12));
   }
   apply(zlib_native_component_step(old(buf), (zlib_batch_count(n) + 12), adler, sum2, buf[12]));
   mark byte_12;
   step();
   step_until(assignment(sum2, 17).entry);
   step();
   have separate(loop(2).statement(34).statement(1).assignment(sum2, 0).footprint, memory(at(before_block, buf)[0u64..16u64 * at(before_block, n) as uint64])) by close();
   have viewable(memory(at(before_block, buf)[0u64..16u64 * at(before_block, n) as uint64])) by { preserve(memory(at(before_block, buf)[0u64..16u64 * at(before_block, n) as uint64]), loop(2).statement(34).statement(1).assignment(sum2, 0)); }
   have adler == at(byte_12, adler + buf[12] as uint32 as uint64) by close();
   have sum2 == at(byte_12, sum2 + (adler + buf[12] as uint32 as uint64)) by close();
   have zlib_batch_count(n) + 13 == (zlib_batch_count(n) + 12) + 1 by close();
   have to_integer(adler) == at(byte_12, to_integer(adler + buf[12] as uint32 as uint64)) by {
    rewrite(adler, at(byte_12, adler + buf[12] as uint32 as uint64));
    close();
   }
   have to_integer(zlib_batch_count(n)) + 13 <= 2147483647 by deduce(to_integer(zlib_batch_count(n)) <= 5536);
   have to_integer(zlib_batch_count(n)) + 13 >= -2147483648 by deduce(0 <= to_integer(zlib_batch_count(n)));
   have to_integer(adler) == 1 + adler_byte_sum(old(buf), (zlib_batch_count(n) + 13)) by {
    rewrite(zlib_batch_count(n) + 13, (zlib_batch_count(n) + 12) + 1);
    rewrite(to_integer(adler), at(byte_12, to_integer(adler + buf[12] as uint32 as uint64)));
    deduce(at(byte_12, to_integer(adler + buf[12] as uint32 as uint64)) == 1 + adler_byte_sum(old(buf), (zlib_batch_count(n) + 12) + 1));
   }
   have to_integer(sum2) == at(byte_12, to_integer(sum2 + (adler + buf[12] as uint32 as uint64))) by {
    rewrite(sum2, at(byte_12, sum2 + (adler + buf[12] as uint32 as uint64)));
    close();
   }
   have to_integer(sum2) == to_integer((zlib_batch_count(n) + 13)) + adler_weighted_sum(old(buf), (zlib_batch_count(n) + 13), (zlib_batch_count(n) + 13)) by {
    rewrite(zlib_batch_count(n) + 13, (zlib_batch_count(n) + 12) + 1);
    rewrite(to_integer(sum2), at(byte_12, to_integer(sum2 + (adler + buf[12] as uint32 as uint64))));
    deduce(at(byte_12, to_integer(sum2 + (adler + buf[12] as uint32 as uint64))) == to_integer((zlib_batch_count(n) + 12) + 1) + adler_weighted_sum(old(buf), (zlib_batch_count(n) + 12) + 1, (zlib_batch_count(n) + 12) + 1));
   }
   have to_integer(adler) <= 1 + 255 * to_integer((zlib_batch_count(n) + 13)) by {
    rewrite(zlib_batch_count(n) + 13, (zlib_batch_count(n) + 12) + 1);
    deduce(
     adler == at(byte_12, adler + buf[12] as uint32 as uint64),
     at(byte_12, to_integer(adler + buf[12] as uint32 as uint64)) <= 1 + 255 * to_integer((zlib_batch_count(n) + 12) + 1)
    );
   }
   have to_integer(sum2) <= 1415761 * to_integer((zlib_batch_count(n) + 13)) by {
    rewrite(zlib_batch_count(n) + 13, (zlib_batch_count(n) + 12) + 1);
    deduce(
     sum2 == at(byte_12, sum2 + (adler + buf[12] as uint32 as uint64)),
     at(byte_12, to_integer(sum2 + (adler + buf[12] as uint32 as uint64))) <= 1415761 * to_integer((zlib_batch_count(n) + 12) + 1)
    );
   }
   step_until(assignment(adler, 18).entry);
   apply(zlib_batch_read_bound(n, 13u64));
   apply(zlib_batch_lane_defined(n, 13)); apply(zlib_batch_lane(n, 13));
   have buf + 13 == old(buf) + (zlib_batch_count(n) + 13) by {
    rewrite(buf, old(buf) + zlib_batch_count(n));
    apply(integer::uint8_pointer_add_associate_int32(old(buf), zlib_batch_count(n), 13));
   }
   have buf[13] == old(buf)[zlib_batch_count(n) + 13] by {
    deduce(buf + 13 == old(buf) + (zlib_batch_count(n) + 13));
   }
   apply(zlib_native_component_step(old(buf), (zlib_batch_count(n) + 13), adler, sum2, buf[13]));
   mark byte_13;
   step();
   step_until(assignment(sum2, 18).entry);
   step();
   have separate(loop(2).statement(36).statement(1).assignment(sum2, 0).footprint, memory(at(before_block, buf)[0u64..16u64 * at(before_block, n) as uint64])) by close();
   have viewable(memory(at(before_block, buf)[0u64..16u64 * at(before_block, n) as uint64])) by { preserve(memory(at(before_block, buf)[0u64..16u64 * at(before_block, n) as uint64]), loop(2).statement(36).statement(1).assignment(sum2, 0)); }
   have adler == at(byte_13, adler + buf[13] as uint32 as uint64) by close();
   have sum2 == at(byte_13, sum2 + (adler + buf[13] as uint32 as uint64)) by close();
   have zlib_batch_count(n) + 14 == (zlib_batch_count(n) + 13) + 1 by close();
   have to_integer(adler) == at(byte_13, to_integer(adler + buf[13] as uint32 as uint64)) by {
    rewrite(adler, at(byte_13, adler + buf[13] as uint32 as uint64));
    close();
   }
   have to_integer(zlib_batch_count(n)) + 14 <= 2147483647 by deduce(to_integer(zlib_batch_count(n)) <= 5536);
   have to_integer(zlib_batch_count(n)) + 14 >= -2147483648 by deduce(0 <= to_integer(zlib_batch_count(n)));
   have to_integer(adler) == 1 + adler_byte_sum(old(buf), (zlib_batch_count(n) + 14)) by {
    rewrite(zlib_batch_count(n) + 14, (zlib_batch_count(n) + 13) + 1);
    rewrite(to_integer(adler), at(byte_13, to_integer(adler + buf[13] as uint32 as uint64)));
    deduce(at(byte_13, to_integer(adler + buf[13] as uint32 as uint64)) == 1 + adler_byte_sum(old(buf), (zlib_batch_count(n) + 13) + 1));
   }
   have to_integer(sum2) == at(byte_13, to_integer(sum2 + (adler + buf[13] as uint32 as uint64))) by {
    rewrite(sum2, at(byte_13, sum2 + (adler + buf[13] as uint32 as uint64)));
    close();
   }
   have to_integer(sum2) == to_integer((zlib_batch_count(n) + 14)) + adler_weighted_sum(old(buf), (zlib_batch_count(n) + 14), (zlib_batch_count(n) + 14)) by {
    rewrite(zlib_batch_count(n) + 14, (zlib_batch_count(n) + 13) + 1);
    rewrite(to_integer(sum2), at(byte_13, to_integer(sum2 + (adler + buf[13] as uint32 as uint64))));
    deduce(at(byte_13, to_integer(sum2 + (adler + buf[13] as uint32 as uint64))) == to_integer((zlib_batch_count(n) + 13) + 1) + adler_weighted_sum(old(buf), (zlib_batch_count(n) + 13) + 1, (zlib_batch_count(n) + 13) + 1));
   }
   have to_integer(adler) <= 1 + 255 * to_integer((zlib_batch_count(n) + 14)) by {
    rewrite(zlib_batch_count(n) + 14, (zlib_batch_count(n) + 13) + 1);
    deduce(
     adler == at(byte_13, adler + buf[13] as uint32 as uint64),
     at(byte_13, to_integer(adler + buf[13] as uint32 as uint64)) <= 1 + 255 * to_integer((zlib_batch_count(n) + 13) + 1)
    );
   }
   have to_integer(sum2) <= 1415761 * to_integer((zlib_batch_count(n) + 14)) by {
    rewrite(zlib_batch_count(n) + 14, (zlib_batch_count(n) + 13) + 1);
    deduce(
     sum2 == at(byte_13, sum2 + (adler + buf[13] as uint32 as uint64)),
     at(byte_13, to_integer(sum2 + (adler + buf[13] as uint32 as uint64))) <= 1415761 * to_integer((zlib_batch_count(n) + 13) + 1)
    );
   }
   step_until(assignment(adler, 19).entry);
   apply(zlib_batch_read_bound(n, 14u64));
   apply(zlib_batch_lane_defined(n, 14)); apply(zlib_batch_lane(n, 14));
   have buf + 14 == old(buf) + (zlib_batch_count(n) + 14) by {
    rewrite(buf, old(buf) + zlib_batch_count(n));
    apply(integer::uint8_pointer_add_associate_int32(old(buf), zlib_batch_count(n), 14));
   }
   have buf[14] == old(buf)[zlib_batch_count(n) + 14] by {
    deduce(buf + 14 == old(buf) + (zlib_batch_count(n) + 14));
   }
   apply(zlib_native_component_step(old(buf), (zlib_batch_count(n) + 14), adler, sum2, buf[14]));
   mark byte_14;
   step();
   step_until(assignment(sum2, 19).entry);
   step();
   have separate(loop(2).statement(39).statement(1).assignment(sum2, 0).footprint, memory(at(before_block, buf)[0u64..16u64 * at(before_block, n) as uint64])) by close();
   have viewable(memory(at(before_block, buf)[0u64..16u64 * at(before_block, n) as uint64])) by { preserve(memory(at(before_block, buf)[0u64..16u64 * at(before_block, n) as uint64]), loop(2).statement(39).statement(1).assignment(sum2, 0)); }
   have adler == at(byte_14, adler + buf[14] as uint32 as uint64) by close();
   have sum2 == at(byte_14, sum2 + (adler + buf[14] as uint32 as uint64)) by close();
   have zlib_batch_count(n) + 15 == (zlib_batch_count(n) + 14) + 1 by close();
   have to_integer(adler) == at(byte_14, to_integer(adler + buf[14] as uint32 as uint64)) by {
    rewrite(adler, at(byte_14, adler + buf[14] as uint32 as uint64));
    close();
   }
   have to_integer(zlib_batch_count(n)) + 15 <= 2147483647 by deduce(to_integer(zlib_batch_count(n)) <= 5536);
   have to_integer(zlib_batch_count(n)) + 15 >= -2147483648 by deduce(0 <= to_integer(zlib_batch_count(n)));
   have to_integer(adler) == 1 + adler_byte_sum(old(buf), (zlib_batch_count(n) + 15)) by {
    rewrite(zlib_batch_count(n) + 15, (zlib_batch_count(n) + 14) + 1);
    rewrite(to_integer(adler), at(byte_14, to_integer(adler + buf[14] as uint32 as uint64)));
    deduce(at(byte_14, to_integer(adler + buf[14] as uint32 as uint64)) == 1 + adler_byte_sum(old(buf), (zlib_batch_count(n) + 14) + 1));
   }
   have to_integer(sum2) == at(byte_14, to_integer(sum2 + (adler + buf[14] as uint32 as uint64))) by {
    rewrite(sum2, at(byte_14, sum2 + (adler + buf[14] as uint32 as uint64)));
    close();
   }
   have to_integer(sum2) == to_integer((zlib_batch_count(n) + 15)) + adler_weighted_sum(old(buf), (zlib_batch_count(n) + 15), (zlib_batch_count(n) + 15)) by {
    rewrite(zlib_batch_count(n) + 15, (zlib_batch_count(n) + 14) + 1);
    rewrite(to_integer(sum2), at(byte_14, to_integer(sum2 + (adler + buf[14] as uint32 as uint64))));
    deduce(at(byte_14, to_integer(sum2 + (adler + buf[14] as uint32 as uint64))) == to_integer((zlib_batch_count(n) + 14) + 1) + adler_weighted_sum(old(buf), (zlib_batch_count(n) + 14) + 1, (zlib_batch_count(n) + 14) + 1));
   }
   have to_integer(adler) <= 1 + 255 * to_integer((zlib_batch_count(n) + 15)) by {
    rewrite(zlib_batch_count(n) + 15, (zlib_batch_count(n) + 14) + 1);
    deduce(
     adler == at(byte_14, adler + buf[14] as uint32 as uint64),
     at(byte_14, to_integer(adler + buf[14] as uint32 as uint64)) <= 1 + 255 * to_integer((zlib_batch_count(n) + 14) + 1)
    );
   }
   have to_integer(sum2) <= 1415761 * to_integer((zlib_batch_count(n) + 15)) by {
    rewrite(zlib_batch_count(n) + 15, (zlib_batch_count(n) + 14) + 1);
    deduce(
     sum2 == at(byte_14, sum2 + (adler + buf[14] as uint32 as uint64)),
     at(byte_14, to_integer(sum2 + (adler + buf[14] as uint32 as uint64))) <= 1415761 * to_integer((zlib_batch_count(n) + 14) + 1)
    );
   }
   step_until(assignment(adler, 20).entry);
   apply(zlib_batch_read_bound(n, 15u64));
   apply(zlib_batch_lane_defined(n, 15)); apply(zlib_batch_lane(n, 15));
   have buf + 15 == old(buf) + (zlib_batch_count(n) + 15) by {
    rewrite(buf, old(buf) + zlib_batch_count(n));
    apply(integer::uint8_pointer_add_associate_int32(old(buf), zlib_batch_count(n), 15));
   }
   have buf[15] == old(buf)[zlib_batch_count(n) + 15] by {
    deduce(buf + 15 == old(buf) + (zlib_batch_count(n) + 15));
   }
   apply(zlib_native_component_step(old(buf), (zlib_batch_count(n) + 15), adler, sum2, buf[15]));
   mark byte_15;
   step();
   step_until(assignment(sum2, 20).entry);
   step();
   have separate(loop(2).statement(41).statement(1).assignment(sum2, 0).footprint, memory(at(before_block, buf)[0u64..16u64 * at(before_block, n) as uint64])) by close();
   have viewable(memory(at(before_block, buf)[0u64..16u64 * at(before_block, n) as uint64])) by { preserve(memory(at(before_block, buf)[0u64..16u64 * at(before_block, n) as uint64]), loop(2).statement(41).statement(1).assignment(sum2, 0)); }
   have adler == at(byte_15, adler + buf[15] as uint32 as uint64) by close();
   have sum2 == at(byte_15, sum2 + (adler + buf[15] as uint32 as uint64)) by close();
   have zlib_batch_count(n) + 16 == (zlib_batch_count(n) + 15) + 1 by close();
   have to_integer(adler) == at(byte_15, to_integer(adler + buf[15] as uint32 as uint64)) by {
    rewrite(adler, at(byte_15, adler + buf[15] as uint32 as uint64));
    close();
   }
   have to_integer(zlib_batch_count(n)) + 16 <= 2147483647 by deduce(to_integer(zlib_batch_count(n)) <= 5536);
   have to_integer(zlib_batch_count(n)) + 16 >= -2147483648 by deduce(0 <= to_integer(zlib_batch_count(n)));
   have to_integer(adler) == 1 + adler_byte_sum(old(buf), (zlib_batch_count(n) + 16)) by {
    rewrite(zlib_batch_count(n) + 16, (zlib_batch_count(n) + 15) + 1);
    rewrite(to_integer(adler), at(byte_15, to_integer(adler + buf[15] as uint32 as uint64)));
    deduce(at(byte_15, to_integer(adler + buf[15] as uint32 as uint64)) == 1 + adler_byte_sum(old(buf), (zlib_batch_count(n) + 15) + 1));
   }
   have to_integer(sum2) == at(byte_15, to_integer(sum2 + (adler + buf[15] as uint32 as uint64))) by {
    rewrite(sum2, at(byte_15, sum2 + (adler + buf[15] as uint32 as uint64)));
    close();
   }
   have to_integer(sum2) == to_integer((zlib_batch_count(n) + 16)) + adler_weighted_sum(old(buf), (zlib_batch_count(n) + 16), (zlib_batch_count(n) + 16)) by {
    rewrite(zlib_batch_count(n) + 16, (zlib_batch_count(n) + 15) + 1);
    rewrite(to_integer(sum2), at(byte_15, to_integer(sum2 + (adler + buf[15] as uint32 as uint64))));
    deduce(at(byte_15, to_integer(sum2 + (adler + buf[15] as uint32 as uint64))) == to_integer((zlib_batch_count(n) + 15) + 1) + adler_weighted_sum(old(buf), (zlib_batch_count(n) + 15) + 1, (zlib_batch_count(n) + 15) + 1));
   }
   have to_integer(adler) <= 1 + 255 * to_integer((zlib_batch_count(n) + 16)) by {
    rewrite(zlib_batch_count(n) + 16, (zlib_batch_count(n) + 15) + 1);
    deduce(
     adler == at(byte_15, adler + buf[15] as uint32 as uint64),
     at(byte_15, to_integer(adler + buf[15] as uint32 as uint64)) <= 1 + 255 * to_integer((zlib_batch_count(n) + 15) + 1)
    );
   }
   have to_integer(sum2) <= 1415761 * to_integer((zlib_batch_count(n) + 16)) by {
    rewrite(zlib_batch_count(n) + 16, (zlib_batch_count(n) + 15) + 1);
    deduce(
     sum2 == at(byte_15, sum2 + (adler + buf[15] as uint32 as uint64)),
     at(byte_15, to_integer(sum2 + (adler + buf[15] as uint32 as uint64))) <= 1415761 * to_integer((zlib_batch_count(n) + 15) + 1)
    );
   }

     apply(zlib_batch_prefix_step(n));
     apply(zlib_batch_prefix_limit(n));
     apply(zlib_batch_nonempty_prefix(n));
     have to_integer(zlib_batch_count(n)) + to_integer(16) >= -2147483648 by deduce(0 <= to_integer(zlib_batch_count(n)));
     have to_integer(zlib_batch_count(n)) + to_integer(16) <= 2147483647 by deduce(to_integer(zlib_batch_count(n)) <= 5552);
     have defined(zlib_batch_count(n) + 16);
     have defined(zlib_batch_count(n) + 16) by close();
     step_until(assignment(buf, 1).entry);
     mark before_advance;
     step();
     have buf == at(before_advance, buf) + 16 by close();
     have old(buf) + zlib_batch_count(n) + 16 == old(buf) + (zlib_batch_count(n) + 16) by { apply(integer::uint8_pointer_add_associate_int32(old(buf), zlib_batch_count(n), 16)); }
     have buf + 0 == old(buf) + (zlib_batch_count(n) + 16) by {
      rewrite(buf, at(before_advance, buf) + 16);
      rewrite(at(before_advance, buf), old(buf) + zlib_batch_count(n));
      deduce(old(buf) + zlib_batch_count(n) + 16 == old(buf) + (zlib_batch_count(n) + 16));
     }
     have buf == old(buf) + zlib_batch_count(n - 1u32) by {
      have to_integer(0) - to_integer(0) == to_integer(zlib_batch_count(n - 1u32)) - to_integer(zlib_batch_count(n) + 16) by {
       deduce(to_integer(zlib_batch_count(n - 1u32)) == to_integer(zlib_batch_count(n) + 16));
      }
      apply(integer::uint8_pointer_translate_int32(buf, old(buf), 0, zlib_batch_count(n) + 16, 0, zlib_batch_count(n - 1u32)));
      close();
     }
     have to_integer(adler) == 1 + adler_byte_sum(old(buf), zlib_batch_count(n - 1u32)) by {
      rewrite(zlib_batch_count(n - 1u32), zlib_batch_count(n) + 16);
      deduce(to_integer(adler) == 1 + adler_byte_sum(old(buf), zlib_batch_count(n) + 16));
     }
     have adler_weighted_sum(old(buf), zlib_batch_count(n - 1u32), zlib_batch_count(n - 1u32))
       == adler_weighted_sum(old(buf), zlib_batch_count(n) + 16, zlib_batch_count(n) + 16) by {
      rewrite(to_integer(zlib_batch_count(n - 1u32)), to_integer(zlib_batch_count(n) + 16));
      close();
     }
     have to_integer(sum2) == to_integer(zlib_batch_count(n - 1u32)) + adler_weighted_sum(old(buf), zlib_batch_count(n - 1u32), zlib_batch_count(n - 1u32)) by {
      have to_integer(zlib_batch_count(n - 1u32)) + adler_weighted_sum(old(buf), zlib_batch_count(n - 1u32), zlib_batch_count(n - 1u32))
        == to_integer(zlib_batch_count(n) + 16) + adler_weighted_sum(old(buf), zlib_batch_count(n) + 16, zlib_batch_count(n) + 16) by {
       apply(integer::equal_add(
        to_integer(zlib_batch_count(n - 1u32)),
        to_integer(zlib_batch_count(n) + 16),
        adler_weighted_sum(old(buf), zlib_batch_count(n - 1u32), zlib_batch_count(n - 1u32)),
        adler_weighted_sum(old(buf), zlib_batch_count(n) + 16, zlib_batch_count(n) + 16)
       ));
      }
      rewrite(to_integer(zlib_batch_count(n - 1u32)) + adler_weighted_sum(old(buf), zlib_batch_count(n - 1u32), zlib_batch_count(n - 1u32)),
              to_integer(zlib_batch_count(n) + 16) + adler_weighted_sum(old(buf), zlib_batch_count(n) + 16, zlib_batch_count(n) + 16));
      deduce(
       to_integer(sum2) == to_integer(zlib_batch_count(n) + 16) + adler_weighted_sum(old(buf), zlib_batch_count(n) + 16, zlib_batch_count(n) + 16)
      );
     }
     mark after_advance;
     step();
     have separate(statement(7).statement(2).region(1).footprint, memory(at(before_block, buf)[0u64..16u64 * at(before_block, n) as uint64])) by close();
     have viewable(memory(at(before_block, buf)[0u64..16u64 * at(before_block, n) as uint64])) by { preserve(memory(at(before_block, buf)[0u64..16u64 * at(before_block, n) as uint64]), statement(7).statement(2).region(1)); }
     if n == 0u32 {
      step();
      // The loop exits after its body: carry the sums the body established
      // before the counter's decrement to the exit state.
      have adler == at(after_advance, adler) by close();
      have sum2 == at(after_advance, sum2) by close();
      have zlib_batch_count(n) == at(after_advance, zlib_batch_count(n - 1u32)) by close();
      have buf == at(after_advance, buf) by close();
      have buf == old(buf) + zlib_batch_count(n) by {
       rewrite(zlib_batch_count(n), at(after_advance, zlib_batch_count(n - 1u32)));
       rewrite(buf, at(after_advance, buf));
       close();
      }
      have to_integer(adler) == 1 + adler_byte_sum(old(buf), zlib_batch_count(n)) by {
       rewrite(zlib_batch_count(n), at(after_advance, zlib_batch_count(n - 1u32)));
       rewrite(adler, at(after_advance, adler));
       close();
      }
      have to_integer(sum2) == to_integer(zlib_batch_count(n)) + adler_weighted_sum(old(buf), zlib_batch_count(n), zlib_batch_count(n)) by {
       rewrite(zlib_batch_count(n), at(after_advance, zlib_batch_count(n - 1u32)));
       rewrite(sum2, at(after_advance, sum2));
       close();
      }
     } else {
      step();
      apply(zlib_batch_positive(n));
      have n <= 347u32 by close();
      have len == 0u64 by deduce(at(batch_entry, len) == 5552u64);
      have old(len) == 5552u64 by close();
      apply(zlib_batch_remaining_limit(n));
      apply(zlib_batch_native_capacity_observation(n));
      have 0 <= to_integer(n) by close();
      have to_integer(n) <= 347 by deduce(n <= 347u32);
      have to_integer(n as uint64) == to_integer(n) by deduce(
       0 <= to_integer(n),
       to_integer(n) <= 347
      );
      have to_integer(16u64 * n as uint64) <= 9223372036854775807 by deduce(
       to_integer(16u64 * n as uint64) == 16 * to_integer(n),
       to_integer(n) <= 347
      );
      apply(zlib_batch_cursor(old(buf), n));
      have buf == old(buf) + (5552u64 - zlib_batch_remaining(n)) by deduce(
       buf == old(buf) + zlib_batch_count(n),
       old(buf) + zlib_batch_count(n) == old(buf) + (5552u64 - zlib_batch_remaining(n))
      );
      have n == at(before_advance, n) - 1u32 by close();
      have to_integer(at(before_advance, n) - 1u32) == to_integer(at(before_advance, n)) - to_integer(1u32);
      have to_integer(n) == at(before_advance, to_integer(n)) - 1 by deduce(
       n == at(before_advance, n) - 1u32,
       to_integer(at(before_advance, n) - 1u32) == to_integer(at(before_advance, n)) - to_integer(1u32)
      );
      apply(zlib_batch_native_capacity_observation(at(before_advance, n)));
      have 16u64 * n as uint64 == at(before_advance, 16u64 * n as uint64) - 16u64 by deduce(
       to_integer(n as uint64) == to_integer(n),
       to_integer(at(before_advance, n) as uint64) == to_integer(at(before_advance, n)),
       to_integer(n) == at(before_advance, to_integer(n)) - 1
      );
      have 16u64 * n as uint64 <= at(before_block, 16u64 * n as uint64) - 16u64 by deduce(
       16u64 * n as uint64 == at(before_advance, 16u64 * n as uint64) - 16u64
      );
      have buf == at(before_block, buf) + 16 by close();
      apply(zlib_batch_native_capacity_observation(at(before_block, n)));
      have 1 <= to_integer(at(before_block, n)) by deduce(1u32 <= at(before_block, n));
      have 16 <= to_integer(16u64 * at(before_block, n) as uint64) by deduce(
       to_integer(16u64 * at(before_block, n) as uint64) == 16 * to_integer(at(before_block, n)),
       1 <= to_integer(at(before_block, n))
      );
      have contains(memory(at(before_block, buf)[0u64..16u64 * at(before_block, n) as uint64]), memory(at(before_block, buf)[16u64..16u64 * at(before_block, n) as uint64])) by {
       apply(separation::contains_subrange(at(before_block, buf), 0u64, 16u64 * at(before_block, n) as uint64, 16u64, 16u64 * at(before_block, n) as uint64));
      }
      have contains(memory(at(before_block, buf)[16u64..16u64 * at(before_block, n) as uint64]), memory(buf[0u64..16u64 * n as uint64])) by {
       rewrite(buf, at(before_block, buf) + 16);
       rewrite(16u64 * n as uint64, 16u64 * at(before_block, n) as uint64 - 16u64);
       apply(separation::contains_rebase(at(before_block, buf), 16u64, 16u64 * at(before_block, n) as uint64));
      }
      apply(separation::contains_trans(memory(at(before_block, buf)[0u64..16u64 * at(before_block, n) as uint64]), memory(at(before_block, buf)[16u64..16u64 * at(before_block, n) as uint64]), memory(buf[0u64..16u64 * n as uint64])));
      apply(separation::viewable_restrict(memory(at(before_block, buf)[0u64..16u64 * at(before_block, n) as uint64]), memory(buf[0u64..16u64 * n as uint64])));
      have zlib_batch_count(n) == at(before_advance, zlib_batch_count(n) + 16) by deduce(
       n == at(before_advance, n) - 1u32,
       at(before_advance, zlib_batch_count(n - 1u32)) == at(before_advance, zlib_batch_count(n) + 16)
      );
      have adler == at(before_advance, adler) by close();
      have sum2 == at(before_advance, sum2) by close();
      have to_integer(adler) <= 1 + 255 * to_integer(zlib_batch_count(n)) by deduce(
       adler == at(before_advance, adler),
       at(before_advance, to_integer(adler) <= 1 + 255 * to_integer(zlib_batch_count(n) + 16)),
       zlib_batch_count(n) == at(before_advance, zlib_batch_count(n) + 16)
      );
      have to_integer(sum2) <= 1415761 * to_integer(zlib_batch_count(n)) by deduce(
       sum2 == at(before_advance, sum2),
       at(before_advance, to_integer(sum2) <= 1415761 * to_integer(zlib_batch_count(n) + 16)),
       zlib_batch_count(n) == at(before_advance, zlib_batch_count(n) + 16)
      );
      have 0 <= to_integer(n); have to_integer(n) <= 4294967295;
      have to_integer(n) < at(before_advance, to_integer(n)) by deduce(
       to_integer(n) == at(before_advance, to_integer(n)) - 1
      );
     }
    }
   }
   have n == 0u32 by close();
   apply(zlib_batch_prefix_final());
   have zlib_batch_count(n) == 5552 by close();
   have len == 0u64 by deduce(at(batch_entry, len) == 5552u64);
   have to_integer(adler) == 1 + adler_byte_sum(old(buf), 5552) by deduce(
    to_integer(adler) == 1 + adler_byte_sum(old(buf), zlib_batch_count(n)),
    zlib_batch_count(n) == 5552
   );
   have to_integer(zlib_batch_count(n)) == 5552 by deduce(zlib_batch_count(n) == 5552);
   have adler_weighted_sum(old(buf), zlib_batch_count(n), zlib_batch_count(n)) == adler_weighted_sum(old(buf), 5552, 5552) by deduce(zlib_batch_count(n) == 5552);
   have to_integer(sum2) == to_integer(5552) + adler_weighted_sum(old(buf), 5552, 5552) by {
    rewrite(to_integer(sum2), to_integer(zlib_batch_count(n)) + adler_weighted_sum(old(buf), zlib_batch_count(n), zlib_batch_count(n)));
    rewrite(zlib_batch_count(n), 5552);
    close();
   }
   apply(zlib_batch_reduced_components(old(buf), adler, sum2));
   mark before_reductions;
   step(); step();
   have adler == at(before_reductions, adler % 65521u64) by close();
   have sum2 == at(before_reductions, sum2 % 65521u64) by close();
   have to_integer(adler) == adler_spec_a(old(buf), 5552, 1) by deduce(
    adler == at(before_reductions, adler % 65521u64),
    at(before_reductions, to_integer(adler % 65521u64)) == adler_spec_a(old(buf), 5552, 1)
   );
   have to_integer(sum2) == adler_spec_b(old(buf), 5552, 1, 0) by deduce(
    sum2 == at(before_reductions, sum2 % 65521u64),
    at(before_reductions, to_integer(sum2 % 65521u64)) == adler_spec_b(old(buf), 5552, 1, 0)
   );
   apply(adler_spec_a_canonical(old(buf), 5552, 1));
   apply(adler_spec_b_canonical(old(buf), 5552, 1, 0));
   have to_integer(adler) <= 65520 by deduce(
    to_integer(adler) == adler_spec_a(old(buf), 5552, 1),
    adler_spec_a(old(buf), 5552, 1) <= 65520
   );
   have to_integer(sum2) <= 65520 by deduce(
    to_integer(sum2) == adler_spec_b(old(buf), 5552, 1, 0),
    adler_spec_b(old(buf), 5552, 1, 0) <= 65520
   );
   have adler <= 65520u64;
   have sum2 <= 65520u64;
   have buf == old(buf) + 5552 by deduce(
    buf == old(buf) + zlib_batch_count(n),
    zlib_batch_count(n) == 5552
   );
   have old(len) - len == 5552u64 by deduce(old(len) == 5552u64, len == 0u64);
   have buf == old(buf) + (old(len) - len) by {
    rewrite(old(len) - len, 5552u64);
    deduce(buf == old(buf) + 5552);
   }
   have len <= 9223372036854775807u64 by deduce(len == 0u64);
   have viewable(buf[0u64..len]) by deduce(len == 0u64);
   have zlib_prefix_count(old(len), len) == 5552 by {
    unfold(zlib_prefix_count(old(len), len)); deduce(old(len) == 5552u64, len == 0u64);
   }
   have to_integer(adler) == adler_spec_a(old(buf), zlib_prefix_count(old(len), len), 1) by deduce(
    to_integer(adler) == adler_spec_a(old(buf), 5552, 1),
    zlib_prefix_count(old(len), len) == 5552
   );
   have to_integer(sum2) == adler_spec_b(old(buf), zlib_prefix_count(old(len), len), 1, 0) by deduce(
    to_integer(sum2) == adler_spec_b(old(buf), 5552, 1, 0),
    zlib_prefix_count(old(len), len) == 5552
   );
   have len == 5552u64 or len == 0u64 by close();
   have len <= 5552u64 by deduce(len == 0u64);
   have 0 <= to_integer(len); have to_integer(len) <= 18446744073709551615;
   have to_integer(len) == 0 by deduce(len == 0u64);
   have at(batch_entry, to_integer(len)) == 5552 by deduce(at(batch_entry, len) == 5552u64);
   have to_integer(len) < at(batch_entry, to_integer(len)) by deduce(
    to_integer(len) == 0,
    at(batch_entry, to_integer(len)) == 5552
   );
  }
 }
 have len < 5552u64 by close();
 have len == 0u64 by {
  cases {
   len == 5552u64 => {
    have not (len < 5552u64) by deduce(len == 5552u64);
    close();
   }
   len == 0u64 => { close(); }
  }
 }
 have zlib_prefix_count(old(len), len) == 5552 by {
  unfold(zlib_prefix_count(old(len), len)); deduce(old(len) == 5552u64, len == 0u64);
 }
 have to_integer(adler) == adler_spec_a(old(buf), 5552, 1) by deduce(
  to_integer(adler) == adler_spec_a(old(buf), zlib_prefix_count(old(len), len), 1),
  zlib_prefix_count(old(len), len) == 5552
 );
 have to_integer(sum2) == adler_spec_b(old(buf), 5552, 1, 0) by deduce(
  to_integer(sum2) == adler_spec_b(old(buf), zlib_prefix_count(old(len), len), 1, 0),
  zlib_prefix_count(old(len), len) == 5552
 );
 have adler <= 65535u64 by deduce(adler <= 65520u64);
 have sum2 <= 65535u64 by deduce(sum2 <= 65520u64);
 apply(integer::uint64_pack_uint16_to_integer(adler, sum2));
 have to_integer(adler | (sum2 << 16)) == adler_spec_checksum(old(buf), 5552, 1, 0) by {
  unfold(adler_spec_checksum(old(buf), 5552, 1, 0));
  deduce(
   to_integer(adler | (sum2 << 16)) == to_integer(adler) + 65536 * to_integer(sum2),
   to_integer(adler) == adler_spec_a(old(buf), 5552, 1),
   to_integer(sum2) == adler_spec_b(old(buf), 5552, 1, 0)
  );
 }
}
