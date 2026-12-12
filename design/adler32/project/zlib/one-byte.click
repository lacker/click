import click::integer;

target "x86_64-unknown-linux-gnu";
verifying "../../vendor/zlib-1.3.1/adler32.c";
import "../adler32-spec-bridge.click";
theorem zlib_pack_order(value: Integer) {
 ensures value + 65536 * value == 65536 * value + value by { deduce(); }
}
import "byte.click";
uint64 adler32_z(uint64 adler, const uint8* buf, uint64 len) {
 requires adler == 1u64;
 requires len == 1u64;
 requires buf != 0;
 views buf[0u64..1u64];
 ensures result == (old(1u64 + buf[0]) | (old(1u64 + buf[0]) << 16i64));
 ensures buf[0] == old(buf[0]);
 ensures to_integer(result) == adler_spec_checksum_u64(old(buf), 1u64, 1, 0);
} by {
 step_until(assignment(adler, 0).entry); step();
 have adler == 1u64 by { close(); }
 have sum2 == 0u64 by { close(); }
 apply(zlib_byte_u64(buf[0]));
 have adler + buf[0] as uint64 < 65521u64 by { rewrite(adler, 1u64); deduce(buf[0] as uint64 <= 255u64); }
 step_until(assignment(adler, 1).entry); step();
 have adler == 1u64 + buf[0] as uint32 as uint64 by { close(); }
 have adler <= 256u64 by { deduce(buf[0] as uint32 as uint64 <= 255u64, adler == 1u64 + buf[0] as uint32 as uint64); }
 have adler < 65521u64 by { deduce(adler <= 256u64); }
 apply(integer::uint64_not_ge_of_lt(adler, 65521u64));
 step_until(assignment(sum2, 1).entry); step();
 have sum2 == adler by { close(); }
 have sum2 <= 256u64 by { rewrite(sum2, adler); close(); }
 have sum2 < 65521u64 by { deduce(sum2 <= 256u64); }
 apply(integer::uint64_not_ge_of_lt(sum2, 65521u64));
 have adler <= 65535u64 by { deduce(adler <= 256u64); }
 have sum2 <= 65535u64 by { deduce(sum2 <= 256u64); }
 apply(integer::uint64_pack_uint16_to_integer(adler, sum2));
 have to_integer(1u64) + to_integer(buf[0] as uint32 as uint64) <= 18446744073709551615 by { deduce(to_integer(buf[0] as uint32 as uint64) == to_integer(buf[0] as int32), to_integer(buf[0] as int32) <= 255); }
 have to_integer(1u64 + buf[0] as uint32 as uint64) == to_integer(1u64) + to_integer(buf[0] as uint32 as uint64);
 have to_integer(adler) == 1 + to_integer(buf[0] as int32) by { rewrite(adler, 1u64 + buf[0] as uint32 as uint64); rewrite(to_integer(1u64 + buf[0] as uint32 as uint64), to_integer(1u64) + to_integer(buf[0] as uint32 as uint64)); rewrite(to_integer(buf[0] as uint32 as uint64), to_integer(buf[0] as int32)); close(); }
 apply(adler_spec_one(buf));
 have 0 <= 1 + to_integer(buf[0] as int32) by { deduce(0 <= to_integer(buf[0] as int32)); }
 have 1 + to_integer(buf[0] as int32) < 65521 by { deduce(to_integer(buf[0] as int32) <= 255); }
 have 1 + to_integer(buf[0] as int32) <= 65520 by { deduce(to_integer(buf[0] as int32) <= 255); }
 have 1 + to_integer(buf[0] as int32) == 0 * 65521 + (1 + to_integer(buf[0] as int32)) by { deduce(); }
 apply(adler_residue_unique(1 + to_integer(buf[0] as int32), 0, 1 + to_integer(buf[0] as int32)));

 apply(zlib_pack_order(1 + to_integer(buf[0] as int32)));
 have to_integer(adler | (sum2 << 16)) == adler_spec_checksum(buf, 1, 1, 0) by {
  reveal(adler_spec_checksum(buf, 1, 1, 0));
  rewrite(adler_spec_checksum(buf, 1, 1, 0), (((65536 * adler_spec_b(buf, 1, 1, 0)) + adler_spec_a(buf, 1, 1)) : Integer));
  rewrite(adler_spec_a(buf, 1, 1), truncating_remainder(1 + to_integer(buf[0] as int32), 65521));
  rewrite(adler_spec_b(buf, 1, 1, 0), truncating_remainder(1 + to_integer(buf[0] as int32), 65521));
  rewrite(truncating_remainder(1 + to_integer(buf[0] as int32), 65521), 1 + to_integer(buf[0] as int32));
  rewrite(to_integer(adler | (sum2 << 16)), to_integer(adler) + 65536 * to_integer(sum2));
  rewrite(sum2, adler);
  rewrite(to_integer(adler), 1 + to_integer(buf[0] as int32));
  close();
 }
 have to_integer(1) == to_integer(1u64) by close();
 apply(adler_spec_checksum_bridge(buf, 1, 1u64, 1, 0));
 have to_integer(adler | (sum2 << 16)) == adler_spec_checksum_u64(buf, 1u64, 1, 0) by {
  rewrite(adler_spec_checksum_u64(buf, 1u64, 1, 0), adler_spec_checksum(buf, 1, 1, 0));
  close();
 }
 step_until(function.exit);
}
