// Four-byte boundary of the original, locked Adler32::compute body.
// The fixture harness combines this contract with the helper/getter contracts
// from helpers.click, checks all their bodies, and rechecks the proof tools.
theorem adler_four_byte_lane_below_modulus(value: uint32) {
    requires value <= 255u32;
    ensures value < 65521u32 by {
        apply(integer::uint32_to_integer_le(value, 255u32));
        have to_integer(value) + 1 <= 65521 by deduce(to_integer(value) <= 255);
        apply(integer::lt_of_add_one_le(to_integer(value), 65521));
    }
}

impl adler2::Adler32 {
    fn compute(&mut self, bytes: &[u8]) {
     requires bytes.len() == 4u64;
     requires self.a == 1;
     requires self.b == 0;
     owns self.a;
     owns self.b;
     views bytes[0..4];
     ensures to_integer(self.a) == to_integer((((((1u32 + (old((bytes[0] as u32)))) + (old((bytes[1] as u32)))) + (old((bytes[2] as u32)))) + (old((bytes[3] as u32))))) % 65521u32);
     ensures to_integer(self.b) == to_integer((((((4u32 + (old((bytes[0] as u32)) * 4u32)) + (old((bytes[1] as u32)) * 4u32 + (65521u32 - old((bytes[1] as u32))))) + (old((bytes[2] as u32)) * 4u32 + ((65521u32 - old((bytes[2] as u32))) * 2u32))) + (old((bytes[3] as u32)) * 4u32 + ((65521u32 - old((bytes[3] as u32))) * 3u32)))) % 65521u32);
     ensures bytes[0] == old(bytes[0]);
     ensures bytes[1] == old(bytes[1]);
     ensures bytes[2] == old(bytes[2]);
     ensures bytes[3] == old(bytes[3]);
     ensures to_integer(self.a) == old(adler_spec_a(bytes.as_ptr(), 4, 1));
     ensures to_integer(self.b) == old(adler_spec_b(bytes.as_ptr(), 4, 1, 0));
    } by {
     apply(adler_four_byte_result_spec(bytes.as_ptr()));
     have old(bytes.len()) == 4u64 by { close(); }
     step_until(assignment(b, 0).entry); step();
     have a == 1u32 by { close(); }
     step_until(loop(0).entry);
     // Four bytes fit in the remainder and form exactly one lane vector.
     have remainder_chunk.len() == 4u64;
     have remainder_chunk.as_ptr() == old(bytes.as_ptr());
     have loop(0).iter.chunk_size == 22208u64;
     have loop(0).iter.v.len() == 0u64;
     step_until(loop(2).entry);
     have loop(2).iter.chunk_size == 4u64;
     have loop(2).iter.v.len() == 4u64;
     have loop(2).iter.v.as_ptr() == old(bytes.as_ptr());
     step_until(loop(2).statement(0).entry);
     have loop(2).iter.v.len() == 0u64 by { close(); }
     have loop(2).iter.v.as_ptr() == old(bytes.as_ptr()) + 4u64 by {
      have loop(2).iter.v.as_ptr() == byte_offset(at(loop(2).entry, loop(2).iter.v.as_ptr()), 4) by close();
      have at(loop(2).entry, loop(2).iter.v.as_ptr()) == old(bytes.as_ptr()) by close();
      rewrite(loop(2).iter.v.as_ptr(), byte_offset(at(loop(2).entry, loop(2).iter.v.as_ptr()), 4));
      rewrite(at(loop(2).entry, loop(2).iter.v.as_ptr()), old(bytes.as_ptr()));
      deduce();
     }
     // Record the constructor's lane values before they are copied into val.
     step_until(statement(10).statement(0).call(0).entry);
     have byte_vec.as_ptr() == old(bytes.as_ptr()) by close();
     let { result: loaded_lanes } = step();
     have load<uint32>(loaded_lanes) == (byte_vec[0] as u32) by close();
     have byte_vec[0] == old(bytes[0]) by {
      rewrite(byte_vec.as_ptr(), old(bytes.as_ptr()));
      close();
     }
     have load<uint32>(loaded_lanes) == old((bytes[0] as u32)) by deduce(
      load<uint32>(loaded_lanes) == (byte_vec[0] as u32),
      byte_vec[0] == old(bytes[0])
     );
     have load<uint32>(byte_offset(loaded_lanes, 4)) == (byte_vec[1] as u32) by close();
     have byte_vec[1] == old(bytes[1]) by {
      rewrite(byte_vec.as_ptr(), old(bytes.as_ptr()));
      close();
     }
     have load<uint32>(byte_offset(loaded_lanes, 4)) == old((bytes[1] as u32)) by deduce(
      load<uint32>(byte_offset(loaded_lanes, 4)) == (byte_vec[1] as u32),
      byte_vec[1] == old(bytes[1])
     );
     have load<uint32>(byte_offset(loaded_lanes, 8)) == (byte_vec[2] as u32) by close();
     have byte_vec[2] == old(bytes[2]) by {
      rewrite(byte_vec.as_ptr(), old(bytes.as_ptr()));
      close();
     }
     have load<uint32>(byte_offset(loaded_lanes, 8)) == old((bytes[2] as u32)) by deduce(
      load<uint32>(byte_offset(loaded_lanes, 8)) == (byte_vec[2] as u32),
      byte_vec[2] == old(bytes[2])
     );
     have load<uint32>(byte_offset(loaded_lanes, 12)) == (byte_vec[3] as u32) by close();
     have byte_vec[3] == old(bytes[3]) by {
      rewrite(byte_vec.as_ptr(), old(bytes.as_ptr()));
      close();
     }
     have load<uint32>(byte_offset(loaded_lanes, 12)) == old((bytes[3] as u32)) by deduce(
      load<uint32>(byte_offset(loaded_lanes, 12)) == (byte_vec[3] as u32),
      byte_vec[3] == old(bytes[3])
     );
     step_until(loop(2).statement(1).entry);
     // The four lanes of the written val binding are uint32 cells.
     have to_integer(a_vec.0[0]) == 0;
     have val.0[0] == old((bytes[0] as u32));
     have to_integer(val.0[0]) <= 255;
     have to_integer(a_vec.0[1]) == 0;
     have val.0[1] == old((bytes[1] as u32));
     have to_integer(val.0[1]) <= 255;
     have to_integer(a_vec.0[2]) == 0;
     have val.0[2] == old((bytes[2] as u32));
     have to_integer(val.0[2]) <= 255;
     have to_integer(a_vec.0[3]) == 0;
     have val.0[3] == old((bytes[3] as u32));
     have to_integer(val.0[3]) <= 255;
     step_until(loop(2).statement(2).entry);
     have a_vec.0[0] == old((bytes[0] as u32));
     have to_integer(a_vec.0[0]) <= 255 by {
      rewrite(a_vec.0[0], old((bytes[0] as u32)));
      deduce();
     }
     have to_integer(b_vec.0[0]) == 0;
     have a_vec.0[1] == old((bytes[1] as u32));
     have to_integer(a_vec.0[1]) <= 255 by {
      rewrite(a_vec.0[1], old((bytes[1] as u32)));
      deduce();
     }
     have to_integer(b_vec.0[1]) == 0;
     have a_vec.0[2] == old((bytes[2] as u32));
     have to_integer(a_vec.0[2]) <= 255 by {
      rewrite(a_vec.0[2], old((bytes[2] as u32)));
      deduce();
     }
     have to_integer(b_vec.0[2]) == 0;
     have a_vec.0[3] == old((bytes[3] as u32));
     have to_integer(a_vec.0[3]) <= 255 by {
      rewrite(a_vec.0[3], old((bytes[3] as u32)));
      deduce();
     }
     have to_integer(b_vec.0[3]) == 0;
     have to_integer(b_vec.0[3]) + to_integer(a_vec.0[3]) <= 4294967295 by {
      deduce(to_integer(b_vec.0[3]) == 0, to_integer(a_vec.0[3]) <= 255);
     }
     step_until(assignment(b, 3).entry);
     have a_vec.0[0] == old((bytes[0] as u32));
     have b_vec.0[0] == old((bytes[0] as u32));
     have to_integer(b_vec.0[0]) <= 255 by {
      rewrite(b_vec.0[0], old((bytes[0] as u32)));
      deduce();
     }
     have a_vec.0[1] == old((bytes[1] as u32));
     have b_vec.0[1] == old((bytes[1] as u32));
     have to_integer(b_vec.0[1]) <= 255 by {
      rewrite(b_vec.0[1], old((bytes[1] as u32)));
      deduce();
     }
     have a_vec.0[2] == old((bytes[2] as u32));
     have b_vec.0[2] == old((bytes[2] as u32));
     have to_integer(b_vec.0[2]) <= 255 by {
      rewrite(b_vec.0[2], old((bytes[2] as u32)));
      deduce();
     }
     have a_vec.0[3] == old((bytes[3] as u32));
     have b_vec.0[3] == old((bytes[3] as u32));
     have to_integer(b_vec.0[3]) <= 255 by {
      rewrite(b_vec.0[3], old((bytes[3] as u32)));
      deduce();
     }
     have remainder_chunk.len() == 4u64;
     step();
     have b == 4u32;
     step_until(statement(12).entry);
     let reduce_a = statement(12).entry;
     have at(reduce_a, a_vec.0[0]) == old((bytes[0] as u32));
     have at(reduce_a, a_vec.0[0]) <= 255u32;
     apply(adler_four_byte_lane_below_modulus(at(reduce_a, a_vec.0[0])));
     have at(reduce_a, a_vec.0[1]) == old((bytes[1] as u32));
     have at(reduce_a, a_vec.0[1]) <= 255u32;
     apply(adler_four_byte_lane_below_modulus(at(reduce_a, a_vec.0[1])));
     have at(reduce_a, a_vec.0[2]) == old((bytes[2] as u32));
     have at(reduce_a, a_vec.0[2]) <= 255u32;
     apply(adler_four_byte_lane_below_modulus(at(reduce_a, a_vec.0[2])));
     have at(reduce_a, a_vec.0[3]) == old((bytes[3] as u32));
     have at(reduce_a, a_vec.0[3]) <= 255u32;
     apply(adler_four_byte_lane_below_modulus(at(reduce_a, a_vec.0[3])));
     step_until(statement(13).entry);
     have statement(12).call(0).result == 65521u32;
     have a_vec.0[0] == at(reduce_a, a_vec.0[0]) % statement(12).call(0).result;
     apply(integer::uint32_rem_eq_self_of_lt(at(reduce_a, a_vec.0[0]), 65521u32));
     have a_vec.0[0] == old((bytes[0] as u32));
     have a_vec.0[1] == at(reduce_a, a_vec.0[1]) % statement(12).call(0).result;
     apply(integer::uint32_rem_eq_self_of_lt(at(reduce_a, a_vec.0[1]), 65521u32));
     have a_vec.0[1] == old((bytes[1] as u32));
     have a_vec.0[2] == at(reduce_a, a_vec.0[2]) % statement(12).call(0).result;
     apply(integer::uint32_rem_eq_self_of_lt(at(reduce_a, a_vec.0[2]), 65521u32));
     have a_vec.0[2] == old((bytes[2] as u32));
     have a_vec.0[3] == at(reduce_a, a_vec.0[3]) % statement(12).call(0).result;
     apply(integer::uint32_rem_eq_self_of_lt(at(reduce_a, a_vec.0[3]), 65521u32));
     have a_vec.0[3] == old((bytes[3] as u32));
     let reduce_b = statement(13).entry;
     have at(reduce_b, b_vec.0[0]) == old((bytes[0] as u32));
     have at(reduce_b, b_vec.0[0]) <= 255u32;
     apply(adler_four_byte_lane_below_modulus(at(reduce_b, b_vec.0[0])));
     have at(reduce_b, b_vec.0[1]) == old((bytes[1] as u32));
     have at(reduce_b, b_vec.0[1]) <= 255u32;
     apply(adler_four_byte_lane_below_modulus(at(reduce_b, b_vec.0[1])));
     have at(reduce_b, b_vec.0[2]) == old((bytes[2] as u32));
     have at(reduce_b, b_vec.0[2]) <= 255u32;
     apply(adler_four_byte_lane_below_modulus(at(reduce_b, b_vec.0[2])));
     have at(reduce_b, b_vec.0[3]) == old((bytes[3] as u32));
     have at(reduce_b, b_vec.0[3]) <= 255u32;
     apply(adler_four_byte_lane_below_modulus(at(reduce_b, b_vec.0[3])));
     step_until(statement(14).entry);
     have statement(13).call(0).result == 65521u32;
     have b_vec.0[0] == at(reduce_b, b_vec.0[0]) % statement(13).call(0).result by { close(); }
     apply(integer::uint32_rem_eq_self_of_lt(at(reduce_b, b_vec.0[0]), 65521u32));
     have b_vec.0[0] == old((bytes[0] as u32));
     have b_vec.0[1] == at(reduce_b, b_vec.0[1]) % statement(13).call(0).result;
     apply(integer::uint32_rem_eq_self_of_lt(at(reduce_b, b_vec.0[1]), 65521u32));
     have b_vec.0[1] == old((bytes[1] as u32));
     have b_vec.0[2] == at(reduce_b, b_vec.0[2]) % statement(13).call(0).result;
     apply(integer::uint32_rem_eq_self_of_lt(at(reduce_b, b_vec.0[2]), 65521u32));
     have b_vec.0[2] == old((bytes[2] as u32));
     have b_vec.0[3] == at(reduce_b, b_vec.0[3]) % statement(13).call(0).result;
     apply(integer::uint32_rem_eq_self_of_lt(at(reduce_b, b_vec.0[3]), 65521u32));
     have b_vec.0[3] == old((bytes[3] as u32));
     step_until(statement(15).entry);
     have b == 4u32;
     have b_vec.0[0] <= 1073741823u32;
     have b_vec.0[1] <= 1073741823u32;
     have b_vec.0[2] <= 1073741823u32;
     have b_vec.0[3] <= 1073741823u32;
     let before_weight = statement(15).entry;
     step_until(statement(16).entry);
     have b_vec.0[0] == at(before_weight, b_vec.0[0]) * 4u32;
     have b_vec.0[0] == old((bytes[0] as u32)) * 4u32;
     have b_vec.0[1] == at(before_weight, b_vec.0[1]) * 4u32;
     have b_vec.0[1] == old((bytes[1] as u32)) * 4u32;
     have b_vec.0[2] == at(before_weight, b_vec.0[2]) * 4u32;
     have b_vec.0[2] == old((bytes[2] as u32)) * 4u32;
     have b_vec.0[3] == at(before_weight, b_vec.0[3]) * 4u32;
     have b_vec.0[3] == old((bytes[3] as u32)) * 4u32;
     have a_vec.0[1] < 65521u32;
     have to_integer(b_vec.0[1]) <= 262080;
     apply(adler_recombine_lane_1(a_vec.0[1], b_vec.0[1]));
     step_until(statement(17).entry);
     have statement(16).call(0).result == 65521u32;
     have b_vec.0[1] == (old((bytes[1] as u32)) * 4u32) + (65521u32 - old((bytes[1] as u32)));
     have a_vec.0[2] < 65521u32;
     have to_integer(b_vec.0[2]) <= 262080;
     apply(adler_recombine_lane_2(a_vec.0[2], b_vec.0[2]));
     step_until(statement(18).entry);
     have statement(17).call(0).result == 65521u32;
     have b_vec.0[2] == (old((bytes[2] as u32)) * 4u32) + ((65521u32 - old((bytes[2] as u32))) * 2u32);
     have a_vec.0[3] < 65521u32;
     have to_integer(b_vec.0[3]) <= 262080;
     apply(adler_recombine_lane_3(a_vec.0[3], b_vec.0[3]));
     step_until(statement(19).entry);
     have statement(18).call(0).result == 65521u32;
     have b_vec.0[3] == (old((bytes[3] as u32)) * 4u32) + ((65521u32 - old((bytes[3] as u32))) * 3u32);
     step_until(loop(3).entry);
     have a == 1u32;
     have to_integer(a) <= 1;
     step_until(loop(3).statement(0).entry);
     have av == a_vec.0[0];
     have av == old((bytes[0] as u32)) by { rewrite(av, a_vec.0[0]); close(); }
     have to_integer(av) <= 255;
     have to_integer(a) + to_integer(av) <= 4294967295 by deduce(to_integer(a) <= 1, to_integer(av) <= 255);
     let sum_a_0 = loop(3).statement(0).entry;
     apply(integer::uint32_add_to_integer(at(sum_a_0, a), at(sum_a_0, av)));
     step_until(assignment(a, 1).entry); step();
     have a == at(sum_a_0, a) + at(sum_a_0, av);
     have a == (1u32 + old((bytes[0] as u32)));
     have to_integer(a) == to_integer(at(sum_a_0, a)) + to_integer(at(sum_a_0, av)) by { close(); }
     have to_integer(a) <= 256 by {
      deduce(to_integer(a) == to_integer(at(sum_a_0, a)) + to_integer(at(sum_a_0, av)), to_integer(at(sum_a_0, a)) <= 1, to_integer(at(sum_a_0, av)) <= 255);
     }
     step(); step();
     step_until(loop(3).statement(0).entry);
     have av == a_vec.0[1];
     have av == old((bytes[1] as u32)) by { rewrite(av, a_vec.0[1]); close(); }
     have to_integer(av) <= 255;
     have to_integer(a) + to_integer(av) <= 4294967295 by deduce(to_integer(a) <= 256, to_integer(av) <= 255);
     let sum_a_1 = loop(3).statement(0).entry;
     apply(integer::uint32_add_to_integer(at(sum_a_1, a), at(sum_a_1, av)));
     step_until(assignment(a, 1).entry); step();
     have a == at(sum_a_1, a) + at(sum_a_1, av);
     have a == ((1u32 + old((bytes[0] as u32))) + old((bytes[1] as u32)));
     have to_integer(a) == to_integer(at(sum_a_1, a)) + to_integer(at(sum_a_1, av)) by { close(); }
     have to_integer(a) <= 511 by {
      deduce(to_integer(a) == to_integer(at(sum_a_1, a)) + to_integer(at(sum_a_1, av)), to_integer(at(sum_a_1, a)) <= 256, to_integer(at(sum_a_1, av)) <= 255);
     }
     step(); step();
     step_until(loop(3).statement(0).entry);
     have av == a_vec.0[2];
     have av == old((bytes[2] as u32)) by { rewrite(av, a_vec.0[2]); close(); }
     have to_integer(av) <= 255;
     have to_integer(a) + to_integer(av) <= 4294967295 by deduce(to_integer(a) <= 511, to_integer(av) <= 255);
     let sum_a_2 = loop(3).statement(0).entry;
     apply(integer::uint32_add_to_integer(at(sum_a_2, a), at(sum_a_2, av)));
     step_until(assignment(a, 1).entry); step();
     have a == at(sum_a_2, a) + at(sum_a_2, av);
     have a == (((1u32 + old((bytes[0] as u32))) + old((bytes[1] as u32))) + old((bytes[2] as u32)));
     have to_integer(a) == to_integer(at(sum_a_2, a)) + to_integer(at(sum_a_2, av)) by { close(); }
     have to_integer(a) <= 766 by {
      deduce(to_integer(a) == to_integer(at(sum_a_2, a)) + to_integer(at(sum_a_2, av)), to_integer(at(sum_a_2, a)) <= 511, to_integer(at(sum_a_2, av)) <= 255);
     }
     step(); step();
     step_until(loop(3).statement(0).entry);
     have av == a_vec.0[3];
     have av == old((bytes[3] as u32)) by {
      rewrite(av, a_vec.0[3]);
      deduce(a_vec.0[3] == old((bytes[3] as u32)));
     }
     have to_integer(av) <= 255;
     have to_integer(a) + to_integer(av) <= 4294967295 by deduce(to_integer(a) <= 766, to_integer(av) <= 255);
     let sum_a_3 = loop(3).statement(0).entry;
     apply(integer::uint32_add_to_integer(at(sum_a_3, a), at(sum_a_3, av)));
     step_until(assignment(a, 1).entry); step();
     have a == at(sum_a_3, a) + at(sum_a_3, av);
     have a == ((((1u32 + old((bytes[0] as u32))) + old((bytes[1] as u32))) + old((bytes[2] as u32))) + old((bytes[3] as u32)));
     step_until(loop(4).entry);
     step_until(loop(4).entry);
     have b == 4u32;
     have to_integer(b) <= 4;
     step_until(loop(4).statement(0).entry);
     have bv == b_vec.0[0];
     have bv == (old((bytes[0] as u32)) * 4u32);
     have to_integer(bv) <= 262080;
     have to_integer(b) + to_integer(bv) <= 4294967295 by deduce(to_integer(b) <= 4, to_integer(bv) <= 262080);
     let sum_b_0 = loop(4).statement(0).entry;
     apply(integer::uint32_add_to_integer(at(sum_b_0, b), at(sum_b_0, bv)));
     step_until(assignment(b, 5).entry); step();
     have b == at(sum_b_0, b) + at(sum_b_0, bv);
     have b == (4u32 + (old((bytes[0] as u32)) * 4u32));
     have to_integer(b) == to_integer(at(sum_b_0, b)) + to_integer(at(sum_b_0, bv)) by { close(); }
     have to_integer(b) <= 262084 by {
      deduce(to_integer(b) == to_integer(at(sum_b_0, b)) + to_integer(at(sum_b_0, bv)), to_integer(at(sum_b_0, b)) <= 4, to_integer(at(sum_b_0, bv)) <= 262080);
     }
     step(); step();
     step_until(loop(4).statement(0).entry);
     have bv == b_vec.0[1];
     have bv == ((old((bytes[1] as u32)) * 4u32) + (65521u32 - old((bytes[1] as u32))));
     have to_integer(bv) <= 327601;
     have to_integer(b) + to_integer(bv) <= 4294967295 by deduce(to_integer(b) <= 262084, to_integer(bv) <= 327601);
     let sum_b_1 = loop(4).statement(0).entry;
     apply(integer::uint32_add_to_integer(at(sum_b_1, b), at(sum_b_1, bv)));
     step_until(assignment(b, 5).entry); step();
     have b == at(sum_b_1, b) + at(sum_b_1, bv);
     have b == ((4u32 + (old((bytes[0] as u32)) * 4u32)) + ((old((bytes[1] as u32)) * 4u32) + (65521u32 - old((bytes[1] as u32)))));
     have to_integer(b) == to_integer(at(sum_b_1, b)) + to_integer(at(sum_b_1, bv)) by { close(); }
     have to_integer(b) <= 589685 by {
      deduce(to_integer(b) == to_integer(at(sum_b_1, b)) + to_integer(at(sum_b_1, bv)), to_integer(at(sum_b_1, b)) <= 262084, to_integer(at(sum_b_1, bv)) <= 327601);
     }
     step(); step();
     step_until(loop(4).statement(0).entry);
     have bv == b_vec.0[2];
     have bv == ((old((bytes[2] as u32)) * 4u32) + ((65521u32 - old((bytes[2] as u32))) * 2u32));
     have to_integer(bv) <= 393122;
     have to_integer(b) + to_integer(bv) <= 4294967295 by deduce(to_integer(b) <= 589685, to_integer(bv) <= 393122);
     let sum_b_2 = loop(4).statement(0).entry;
     apply(integer::uint32_add_to_integer(at(sum_b_2, b), at(sum_b_2, bv)));
     step_until(assignment(b, 5).entry); step();
     have b == at(sum_b_2, b) + at(sum_b_2, bv);
     have b == (((4u32 + (old((bytes[0] as u32)) * 4u32)) + ((old((bytes[1] as u32)) * 4u32) + (65521u32 - old((bytes[1] as u32))))) + ((old((bytes[2] as u32)) * 4u32) + ((65521u32 - old((bytes[2] as u32))) * 2u32)));
     have to_integer(b) == to_integer(at(sum_b_2, b)) + to_integer(at(sum_b_2, bv)) by { close(); }
     have to_integer(b) <= 982807 by {
      deduce(to_integer(b) == to_integer(at(sum_b_2, b)) + to_integer(at(sum_b_2, bv)), to_integer(at(sum_b_2, b)) <= 589685, to_integer(at(sum_b_2, bv)) <= 393122);
     }
     step(); step();
     step_until(loop(4).statement(0).entry);
     have bv == b_vec.0[3];
     have bv == ((old((bytes[3] as u32)) * 4u32) + ((65521u32 - old((bytes[3] as u32))) * 3u32));
     have to_integer(bv) <= 458643;
     have to_integer(b) + to_integer(bv) <= 4294967295 by deduce(to_integer(b) <= 982807, to_integer(bv) <= 458643);
     let sum_b_3 = loop(4).statement(0).entry;
     apply(integer::uint32_add_to_integer(at(sum_b_3, b), at(sum_b_3, bv)));
     step_until(assignment(b, 5).entry); step();
     have b == at(sum_b_3, b) + at(sum_b_3, bv);
     have b == ((((4u32 + (old((bytes[0] as u32)) * 4u32)) + ((old((bytes[1] as u32)) * 4u32) + (65521u32 - old((bytes[1] as u32))))) + ((old((bytes[2] as u32)) * 4u32) + ((65521u32 - old((bytes[2] as u32))) * 2u32))) + ((old((bytes[3] as u32)) * 4u32) + ((65521u32 - old((bytes[3] as u32))) * 3u32)));
     step_until(loop(5).entry);
     have remainder.len() == 0u64;
     step_until(statement(22).entry);
     let output_a = statement(22).entry;
     have at(output_a, a) == ((((1u32 + (old((bytes[0] as u32)))) + (old((bytes[1] as u32)))) + (old((bytes[2] as u32)))) + (old((bytes[3] as u32)))) by deduce(a == ((((1u32 + (old((bytes[0] as u32)))) + (old((bytes[1] as u32)))) + (old((bytes[2] as u32)))) + (old((bytes[3] as u32)))));
     have (at(output_a, a) % 65521u32) == (((((1u32 + (old((bytes[0] as u32)))) + (old((bytes[1] as u32)))) + (old((bytes[2] as u32)))) + (old((bytes[3] as u32))))) % 65521u32;
     have (at(output_a, a)) % 65521u32 < 65521u32;
     have 0 <= to_integer((at(output_a, a) % 65521u32));
     have to_integer((at(output_a, a) % 65521u32)) <= 4294967295;
     have to_integer((at(output_a, a) % 65521u32)) < to_integer(65521u32);
     apply(integer::le_of_lt(to_integer((at(output_a, a) % 65521u32)), 65521));
     apply(integer::le_trans(to_integer((at(output_a, a) % 65521u32)), 65521, 65535));
     step_until(statement(23).entry);
     let output_b = statement(23).entry;
     have at(output_b, b) == ((((4u32 + (old((bytes[0] as u32)) * 4u32)) + (old((bytes[1] as u32)) * 4u32 + (65521u32 - old((bytes[1] as u32))))) + (old((bytes[2] as u32)) * 4u32 + ((65521u32 - old((bytes[2] as u32))) * 2u32))) + (old((bytes[3] as u32)) * 4u32 + ((65521u32 - old((bytes[3] as u32))) * 3u32))) by deduce(b == ((((4u32 + (old((bytes[0] as u32)) * 4u32)) + (old((bytes[1] as u32)) * 4u32 + (65521u32 - old((bytes[1] as u32))))) + (old((bytes[2] as u32)) * 4u32 + ((65521u32 - old((bytes[2] as u32))) * 2u32))) + (old((bytes[3] as u32)) * 4u32 + ((65521u32 - old((bytes[3] as u32))) * 3u32))));
     have (at(output_b, b) % 65521u32) == (((((4u32 + (old((bytes[0] as u32)) * 4u32)) + (old((bytes[1] as u32)) * 4u32 + (65521u32 - old((bytes[1] as u32))))) + (old((bytes[2] as u32)) * 4u32 + ((65521u32 - old((bytes[2] as u32))) * 2u32))) + (old((bytes[3] as u32)) * 4u32 + ((65521u32 - old((bytes[3] as u32))) * 3u32)))) % 65521u32;
     have (at(output_b, b)) % 65521u32 < 65521u32;
     have 0 <= to_integer((at(output_b, b) % 65521u32));
     have to_integer((at(output_b, b) % 65521u32)) <= 4294967295;
     have to_integer((at(output_b, b) % 65521u32)) < to_integer(65521u32);
     apply(integer::le_of_lt(to_integer((at(output_b, b) % 65521u32)), 65521));
     apply(integer::le_trans(to_integer((at(output_b, b) % 65521u32)), 65521, 65535));
     step_until(function.exit);
     have statement(22).call(0).result == 65521u32 by close();
     have self.a == ((at(output_a, a) % statement(22).call(0).result) as u16) by close();
     have self.a == ((at(output_a, a) % 65521u32) as u16) by { rewrite(self.a, ((at(output_a, a) % statement(22).call(0).result) as u16)); rewrite(statement(22).call(0).result, 65521u32); close(); }
     have to_integer(self.a) == to_integer((at(output_a, a) % 65521u32)) by {
      rewrite(self.a, ((at(output_a, a) % 65521u32) as u16));
      apply(integer::to_uint16_round_trip(to_integer((at(output_a, a) % 65521u32))));
      close();
     }
     have statement(23).call(0).result == 65521u32 by close();
     have self.b == ((at(output_b, b) % statement(23).call(0).result) as u16) by close();
     have self.b == ((at(output_b, b) % 65521u32) as u16) by { rewrite(self.b, ((at(output_b, b) % statement(23).call(0).result) as u16)); rewrite(statement(23).call(0).result, 65521u32); close(); }
     have to_integer(self.b) == to_integer((at(output_b, b) % 65521u32)) by {
      rewrite(self.b, ((at(output_b, b) % 65521u32) as u16));
      apply(integer::to_uint16_round_trip(to_integer((at(output_b, b) % 65521u32))));
      close();
     }
     have bytes[0] == old(bytes[0]) by deduce();
     have bytes[1] == old(bytes[1]) by deduce();
     have bytes[2] == old(bytes[2]) by deduce();
     have bytes[3] == old(bytes[3]) by deduce();
     have to_integer(self.a) == to_integer((((((1u32 + (old((bytes[0] as u32)))) + (old((bytes[1] as u32)))) + (old((bytes[2] as u32)))) + (old((bytes[3] as u32))))) % 65521u32) by {
      rewrite(to_integer(self.a), to_integer((at(output_a, a) % 65521u32)));
      rewrite((at(output_a, a) % 65521u32), (((((1u32 + (old((bytes[0] as u32)))) + (old((bytes[1] as u32)))) + (old((bytes[2] as u32)))) + (old((bytes[3] as u32))))) % 65521u32); close();
     }
     have to_integer((((((1u32 + (old((bytes[0] as u32)))) + (old((bytes[1] as u32)))) + (old((bytes[2] as u32)))) + (old((bytes[3] as u32))))) % 65521u32) == old(adler_spec_a(bytes.as_ptr(), 4, 1)) by close();
     have to_integer(self.a) == old(adler_spec_a(bytes.as_ptr(), 4, 1)) by {
      rewrite(to_integer(self.a), to_integer((((((1u32 + (old((bytes[0] as u32)))) + (old((bytes[1] as u32)))) + (old((bytes[2] as u32)))) + (old((bytes[3] as u32))))) % 65521u32)); close();
     }
     have to_integer(self.b) == to_integer((((((4u32 + (old((bytes[0] as u32)) * 4u32)) + (old((bytes[1] as u32)) * 4u32 + (65521u32 - old((bytes[1] as u32))))) + (old((bytes[2] as u32)) * 4u32 + ((65521u32 - old((bytes[2] as u32))) * 2u32))) + (old((bytes[3] as u32)) * 4u32 + ((65521u32 - old((bytes[3] as u32))) * 3u32)))) % 65521u32) by {
      rewrite(to_integer(self.b), to_integer((at(output_b, b) % 65521u32)));
      rewrite((at(output_b, b) % 65521u32), (((((4u32 + (old((bytes[0] as u32)) * 4u32)) + (old((bytes[1] as u32)) * 4u32 + (65521u32 - old((bytes[1] as u32))))) + (old((bytes[2] as u32)) * 4u32 + ((65521u32 - old((bytes[2] as u32))) * 2u32))) + (old((bytes[3] as u32)) * 4u32 + ((65521u32 - old((bytes[3] as u32))) * 3u32)))) % 65521u32); close();
     }
     have to_integer((((((4u32 + (old((bytes[0] as u32)) * 4u32)) + (old((bytes[1] as u32)) * 4u32 + (65521u32 - old((bytes[1] as u32))))) + (old((bytes[2] as u32)) * 4u32 + ((65521u32 - old((bytes[2] as u32))) * 2u32))) + (old((bytes[3] as u32)) * 4u32 + ((65521u32 - old((bytes[3] as u32))) * 3u32)))) % 65521u32) == old(adler_spec_b(bytes.as_ptr(), 4, 1, 0)) by close();
     have to_integer(self.b) == old(adler_spec_b(bytes.as_ptr(), 4, 1, 0)) by {
      rewrite(to_integer(self.b), to_integer((((((4u32 + (old((bytes[0] as u32)) * 4u32)) + (old((bytes[1] as u32)) * 4u32 + (65521u32 - old((bytes[1] as u32))))) + (old((bytes[2] as u32)) * 4u32 + ((65521u32 - old((bytes[2] as u32))) * 2u32))) + (old((bytes[3] as u32)) * 4u32 + ((65521u32 - old((bytes[3] as u32))) * 3u32)))) % 65521u32)); close();
     }
     // Return the two owned fields and the proved postconditions.
     close();
     close();
     deduce(
      to_integer(self.a) == to_integer((((((1u32 + (old((bytes[0] as u32)))) + (old((bytes[1] as u32)))) + (old((bytes[2] as u32)))) + (old((bytes[3] as u32))))) % 65521u32)
     );
     deduce(
      to_integer(self.b) == to_integer((((((4u32 + (old((bytes[0] as u32)) * 4u32)) + (old((bytes[1] as u32)) * 4u32 + (65521u32 - old((bytes[1] as u32))))) + (old((bytes[2] as u32)) * 4u32 + ((65521u32 - old((bytes[2] as u32))) * 2u32))) + (old((bytes[3] as u32)) * 4u32 + ((65521u32 - old((bytes[3] as u32))) * 3u32)))) % 65521u32)
     );
     deduce(bytes[0] == old(bytes[0]));
     deduce(bytes[1] == old(bytes[1]));
     deduce(bytes[2] == old(bytes[2]));
     deduce(bytes[3] == old(bytes[3]));
     deduce(
      to_integer(self.a) == old(adler_spec_a(bytes.as_ptr(), 4, 1))
     );
     deduce(
      to_integer(self.b) == old(adler_spec_b(bytes.as_ptr(), 4, 1, 0))
     );
    }
}
