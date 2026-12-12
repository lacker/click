verifying "chunks.rs";

fn cover(bytes: &[u8]) -> usize {
    requires bytes.len() <= 1000u64;
    views bytes[0..((bytes.len() as uint32) as int32)];
    ensures result == bytes.len() % 4u64;
    ensures forall (k: int32) {
        0 <= k and k < ((bytes.len() as uint32) as int32) implies bytes[k] == old(bytes[k])
    };
} by {
    have bytes.len() % 4u64 <= bytes.len() by { close(); }
    have bytes.len() - bytes.len() % 4u64 <= bytes.len() by { deduce(bytes.len() % 4u64 <= bytes.len()); }
    have bytes.len() - bytes.len() % 4u64 <= 1000u64 by { deduce(bytes.len() - bytes.len() % 4u64 <= bytes.len(), bytes.len() <= 1000u64); }
    have bytes.len() - bytes.len() % 4u64 <= 2147483647u64 by { deduce(bytes.len() - bytes.len() % 4u64 <= 1000u64); }
    have 0 <= (((bytes.len() - bytes.len() % 4u64) as uint32) as int32) by { deduce(bytes.len() - bytes.len() % 4u64 <= 2147483647u64); }
    have ((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)) <= 1000 by { close(); }
    have bytes.len() <= 2147483647u64 by { deduce(bytes.len() <= 1000u64); }
    have ((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)) <= ((bytes.len() as uint32) as int32) by { deduce(bytes.len() - bytes.len() % 4u64 <= bytes.len(), bytes.len() <= 2147483647u64); }
    step_until(region(22).entry);
    have viewable(bytes[0..((bytes.len() as uint32) as int32)]) by {
        deduce(at(function.entry, viewable(bytes[0..((bytes.len() as uint32) as int32)])));
    }
    have bytes.len() <= 2147483647u64 by { deduce(bytes.len() <= 1000u64); }
    have (((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)) % 4) == 0 by { deduce(bytes.len() <= 2147483647u64); }
    have chunks_remaining == (((bytes.len() - bytes.len() % 4u64) as uint32) as int32) by { close(); }
    have chunks_remaining % 4 == 0 by {
        rewrite(chunks_remaining, (((bytes.len() - bytes.len() % 4u64) as uint32) as int32)); close();
    }
    loop {
        decreases chunks_remaining;
        views bytes[0..((bytes.len() as uint32) as int32)];
        invariant viewable(bytes[0..((bytes.len() as uint32) as int32)]);
        invariant bytes.len() <= 1000u64;
        invariant 0 <= ((bytes.len() as uint32) as int32) and (((bytes.len() as uint32) as int32)) <= 1000;
        invariant 0 <= (((bytes.len() - bytes.len() % 4u64) as uint32) as int32) and ((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)) <= ((bytes.len() as uint32) as int32);
        invariant ((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)) <= 1000;
        invariant chunks_size == 4u64;
        invariant chunks_tail_len == bytes.len() % 4u64;
        invariant tail_len == chunks_tail_len;
        invariant chunks_tail == bytes.as_ptr() + (((bytes.len() - bytes.len() % 4u64) as uint32) as int32);
        invariant tail == chunks_tail;
        invariant 0 <= chunks_remaining and chunks_remaining <= (((bytes.len() - bytes.len() % 4u64) as uint32) as int32);
        invariant chunks_remaining % 4 == 0;
        invariant chunks_cursor == bytes.as_ptr() + ((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - chunks_remaining);
        invariant 0 <= ((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - chunks_remaining) and ((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - chunks_remaining) <= 1000;
        maintain by {
            have 4 <= chunks_remaining by { close(); }
            let iteration = loop(0).head;
            have ((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - chunks_remaining) + 4 <= ((bytes.len() as uint32) as int32) by {
                deduce(
                    4 <= chunks_remaining,
                    chunks_remaining <= (((bytes.len() - bytes.len() % 4u64) as uint32) as int32),
                    ((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)) <= ((bytes.len() as uint32) as int32),
                    0 <= ((bytes.len() as uint32) as int32), (((bytes.len() as uint32) as int32)) <= 1000,
                    0 <= (((bytes.len() - bytes.len() % 4u64) as uint32) as int32)
                );
            }
            step_until(region(42).entry); step();
            have viewable(bytes[0..((bytes.len() as uint32) as int32)]) by {
                deduce(at(iteration, viewable(bytes[0..((bytes.len() as uint32) as int32)])));
            }
            have chunks_remaining == at(iteration, chunks_remaining) - 4 by { close(); }
            have (at(iteration, chunks_remaining) - 4) % 4 == at(iteration, chunks_remaining % 4) by {
                deduce(at(iteration, 4 <= chunks_remaining));
            }
            have chunks_remaining % 4 == 0 by {
                rewrite(chunks_remaining, at(iteration, chunks_remaining) - 4);
                rewrite((at(iteration, chunks_remaining) - 4) % 4, at(iteration, chunks_remaining % 4)); close();
            }
            have 0 <= chunks_remaining by {
                deduce(chunks_remaining == at(iteration, chunks_remaining) - 4, at(iteration, 4 <= chunks_remaining));
            }
            have chunks_remaining <= (((bytes.len() - bytes.len() % 4u64) as uint32) as int32) by {
                deduce(
                    chunks_remaining == at(iteration, chunks_remaining) - 4,
                    at(iteration, 4 <= chunks_remaining),
                    at(iteration, chunks_remaining <= (((bytes.len() - bytes.len() % 4u64) as uint32) as int32)),
                    0 <= (((bytes.len() - bytes.len() % 4u64) as uint32) as int32),
                    ((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)) <= 1000
                );
            }
            have chunks_cursor == at(iteration, chunks_cursor) + 4 by { close(); }
            have ((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - chunks_remaining) == at(iteration, (((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - chunks_remaining) + 4 by {
                deduce(
                    chunks_remaining == at(iteration, chunks_remaining) - 4,
                    at(iteration, 4 <= chunks_remaining),
                    at(iteration, chunks_remaining <= (((bytes.len() - bytes.len() % 4u64) as uint32) as int32)),
                    0 <= (((bytes.len() - bytes.len() % 4u64) as uint32) as int32),
                    ((((bytes.len() - bytes.len() % 4u64) as uint32) as int32)) <= 1000
                );
            }
            have at(iteration, chunks_cursor) + 4 == bytes.as_ptr() + (at(iteration, (((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - chunks_remaining) + 4) by {
                deduce(
                    at(iteration, chunks_cursor == bytes.as_ptr() + ((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - chunks_remaining)),
                    at(iteration, 0 <= ((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - chunks_remaining)),
                    at(iteration, ((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - chunks_remaining) <= 1000)
                );
            }
            have chunks_cursor == bytes.as_ptr() + ((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - chunks_remaining) by {
                rewrite(((((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - chunks_remaining), at(iteration, (((bytes.len() - bytes.len() % 4u64) as uint32) as int32) - chunks_remaining) + 4); close();
            }
            have ((((bytes.len() as uint32)) as int32)) <= 1000;
            have at(region(23).entry, 0) <= at(region(23).entry, chunks_remaining);
            have at(region(23).entry, chunks_remaining) <= at(region(23).entry, (((((bytes.len() - (bytes.len() % 4u64)) as uint32)) as int32)));
            have at(region(23).entry, 0) <= at(region(23).entry, ((((((bytes.len() - (bytes.len() % 4u64)) as uint32)) as int32)) - chunks_remaining));
            have at(region(23).entry, ((((((bytes.len() - (bytes.len() % 4u64)) as uint32)) as int32)) - chunks_remaining)) <= at(region(23).entry, 1000);
        }
    }
    have chunks_remaining < 4 by {
        cases {
            not (0 < chunks_remaining) => {
                have chunks_remaining <= 0 by { close(); }
                deduce(chunks_remaining <= 0);
            }
            not (4 <= chunks_remaining) => { close(); }
        }
    }
    have chunks_remaining % 4 == chunks_remaining by { deduce(0 <= chunks_remaining, chunks_remaining < 4); }
    have chunks_remaining == 0 by { close(); }
    have chunks_cursor == chunks_tail by { close(); }
    step_until(function.exit);
    have forall (k: int32) {
        0 <= k and k < ((bytes.len() as uint32) as int32) implies bytes[k] == old(bytes[k])
    } by { intro() { intro() { close(); } } }
    close();
}

import click::integer;
