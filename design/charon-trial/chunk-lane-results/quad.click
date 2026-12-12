import click::integer;

verifying "quad.rs";

theorem quad_byte_observation(value: uint8) {
 ensures to_integer(value as uint32) == to_integer(value as int32) by {
  have 0 <= value as int32;
  have value as int32 <= 255;
  apply(integer::int32_to_integer_le(0, value as int32));
  apply(integer::int32_to_integer_le(value as int32, 255));
  deduce(0 <= to_integer(value as int32), to_integer(value as int32) <= 255);
 }
}
fn quad::load(bytes: &[u8]) -> quad::Quad {
 requires bytes.len() == 4u64; views bytes[0..4];
 ensures result.lanes[0] == bytes[0];
 ensures result.lanes[1] == bytes[1];
 ensures result.lanes[2] == bytes[2];
 ensures result.lanes[3] == bytes[3];
 ensures to_integer(result.lanes[0]) == old(to_integer(bytes[0] as int32));
 ensures to_integer(result.lanes[1]) == old(to_integer(bytes[1] as int32));
 ensures to_integer(result.lanes[2]) == old(to_integer(bytes[2] as int32));
 ensures to_integer(result.lanes[3]) == old(to_integer(bytes[3] as int32));
} by {
 apply(quad_byte_observation(bytes[0]));
 apply(quad_byte_observation(bytes[1]));
 apply(quad_byte_observation(bytes[2]));
 apply(quad_byte_observation(bytes[3]));
 // The aggregate stores use fresh storage. Read the bound result at return.
 step_until(function.exit);
 have result.lanes[0] == old(bytes[0] as uint32);
 have to_integer(result.lanes[0]) == old(to_integer(bytes[0] as int32)) by { rewrite(result.lanes[0], old(bytes[0] as uint32)); close(); }
 have result.lanes[1] == old(bytes[1] as uint32);
 have to_integer(result.lanes[1]) == old(to_integer(bytes[1] as int32)) by { rewrite(result.lanes[1], old(bytes[1] as uint32)); close(); }
 have result.lanes[2] == old(bytes[2] as uint32);
 have to_integer(result.lanes[2]) == old(to_integer(bytes[2] as int32)) by { rewrite(result.lanes[2], old(bytes[2] as uint32)); close(); }
 have result.lanes[3] == old(bytes[3] as uint32);
 have to_integer(result.lanes[3]) == old(to_integer(bytes[3] as int32)) by { rewrite(result.lanes[3], old(bytes[3] as uint32)); close(); }
 close();
}
fn quad::walk(bytes: &[u8]) -> u32 {
    requires bytes.len() == 16u64;
    views bytes[0..16];
    ensures result == 0u32;
} by {
    step_until(loop(0).entry);
    loop {
        decreases iter.v.len();
        views bytes[0..16];
        invariant bytes.len() == 16u64;
        invariant iter.chunk_size == 4u64;
        invariant iter.v.len() <= 16u64;
        invariant iter.v.as_ptr() == bytes.as_ptr() + (16u64 - iter.v.len());
        maintain by {
            if 4u64 <= iter.v.len() {
                have to_integer(16u64 - iter.v.len()) + 4 <= 16;
                have to_integer((16u64 - iter.v.len()) + 4u64) <= 16;
                have to_integer(16u64 - iter.v.len()) < 16;
                have to_integer(16u64 - iter.v.len()) + 4 <= 18446744073709551615;
                have (bytes.as_ptr() + (16u64 - iter.v.len())) + 4u64 == bytes.as_ptr() + ((16u64 - iter.v.len()) + 4u64);
                let taken = loop(0).head;
                step_until(assignment(chunk, 0).entry); step(); step();
                have chunk.as_ptr() == bytes.as_ptr() + (16u64 - at(taken, iter.v.len()));
                have chunk.len() == 4u64;
                let before = loop(0).statement(0).entry;
                step_until(statement(1).statement(0).region(7).entry);
                step();
                step_until(assignment(_byte, 0).entry);
                have lanes.lanes[0] == at(before, chunk[0]);
                have separate(statement(1).statement(0).region(7).footprint, memory(chunk[0])) by close();
                have at(statement(1).statement(0).region(7).exit, chunk[0]) == at(statement(1).statement(0).region(7).entry, chunk[0]) by {
                    preserve(memory(chunk[0]), statement(1).statement(0).region(7));
                }
                have lanes.lanes[0] == chunk[0] by {
                    have chunk[0] == at(before, chunk[0]) by close();
                    rewrite(chunk[0], at(before, chunk[0]));
                    close();
                }
                have lanes.lanes[1] == at(before, chunk[1]);
                have separate(statement(1).statement(0).region(7).footprint, memory(chunk[1])) by close();
                have at(statement(1).statement(0).region(7).exit, chunk[1]) == at(statement(1).statement(0).region(7).entry, chunk[1]) by {
                    preserve(memory(chunk[1]), statement(1).statement(0).region(7));
                }
                have lanes.lanes[1] == chunk[1] by {
                    have chunk[1] == at(before, chunk[1]) by close();
                    rewrite(chunk[1], at(before, chunk[1]));
                    close();
                }
                have lanes.lanes[2] == at(before, chunk[2]);
                have separate(statement(1).statement(0).region(7).footprint, memory(chunk[2])) by close();
                have at(statement(1).statement(0).region(7).exit, chunk[2]) == at(statement(1).statement(0).region(7).entry, chunk[2]) by {
                    preserve(memory(chunk[2]), statement(1).statement(0).region(7));
                }
                have lanes.lanes[2] == chunk[2] by {
                    have chunk[2] == at(before, chunk[2]) by close();
                    rewrite(chunk[2], at(before, chunk[2]));
                    close();
                }
                have lanes.lanes[3] == at(before, chunk[3]);
                have separate(statement(1).statement(0).region(7).footprint, memory(chunk[3])) by close();
                have at(statement(1).statement(0).region(7).exit, chunk[3]) == at(statement(1).statement(0).region(7).entry, chunk[3]) by {
                    preserve(memory(chunk[3]), statement(1).statement(0).region(7));
                }
                have lanes.lanes[3] == chunk[3] by {
                    have chunk[3] == at(before, chunk[3]) by close();
                    rewrite(chunk[3], at(before, chunk[3]));
                    close();
                }

                have lanes.lanes[0] == chunk[0] as uint32;
                have to_integer(lanes.lanes[0]) == to_integer(chunk[0] as int32) by { rewrite(lanes.lanes[0], chunk[0] as uint32); apply(quad_byte_observation(chunk[0])); close(); }
                have lanes.lanes[1] == chunk[1] as uint32;
                have to_integer(lanes.lanes[1]) == to_integer(chunk[1] as int32) by { rewrite(lanes.lanes[1], chunk[1] as uint32); apply(quad_byte_observation(chunk[1])); close(); }
                have lanes.lanes[2] == chunk[2] as uint32;
                have to_integer(lanes.lanes[2]) == to_integer(chunk[2] as int32) by { rewrite(lanes.lanes[2], chunk[2] as uint32); apply(quad_byte_observation(chunk[2])); close(); }
                have lanes.lanes[3] == chunk[3] as uint32;
                have to_integer(lanes.lanes[3]) == to_integer(chunk[3] as int32) by { rewrite(lanes.lanes[3], chunk[3] as uint32); apply(quad_byte_observation(chunk[3])); close(); }
                step_until(loop(0).back_edge);
                have 4u64 <= at(taken, iter.v.len());
                have to_integer(iter.v.len()) == to_integer(at(taken, iter.v.len())) - 4;
                have (16u64 - at(taken, iter.v.len())) + 4u64 == 16u64 - iter.v.len();
                have iter.v.as_ptr() == bytes.as_ptr() + (16u64 - iter.v.len());
            } else {
                step(); step(); step();
            }
        }
    }
    step_until(function.exit);
    close();
}
