# A callee reads past a chunk a loop holds

The loop of `a_callee_reads_inside_a_chunk_a_loop_holds.md` with the call
moved one byte on: `first_of_four(chunk + done + 1)`. At `done == 12` the
callee's four bytes end at element 17 of the chunk, past the
`views chunk[0..16]` the loop holds. The lent range `bytes[0..length]` may
well contain them, but the loop holds only its chunk, so the call is
refused.

```c filename=a_callee_reads_past_a_chunk_a_loop_holds.c
unsigned char first_of_four(const unsigned char *p) { return p[0]; }
unsigned int sum(const unsigned char *bytes, unsigned long length, unsigned long start) {
    const unsigned char *chunk = bytes + start;
    unsigned int total = 0;
    unsigned long done = 0;
    while (done <= 12) {
        total = total + first_of_four(chunk + done + 1);
        done = done + 4;
    }
    return total;
}
```

```click
verifying "a_callee_reads_past_a_chunk_a_loop_holds.c";
uint8 first_of_four(const uint8* p) {
    views p[0..4];
    ensures result == p[0];
}
uint32 sum(const uint8* bytes, uint64 length, uint64 start) {
    requires start <= length;
    requires to_integer(16u64) <= to_integer(length - start);
    views bytes[0..length];
    ensures result == result;
} by {
    step_until(loop(0).entry);
    loop {
        decreases 16u64 - done;
        views chunk[0..16];
        invariant done <= 16u64;
        maintain by {
            have done <= 12u64;
            have to_integer(done + 4u64) <= to_integer(16u64) by { deduce(done <= 12u64); }
            let head = region(7).entry;
            step_until(loop.back_edge);
            have to_integer(done) == to_integer(at(head, done) + 4u64);
            have at(head, done) <= 12u64;
            have done <= 16u64 by { deduce(to_integer(done) == to_integer(at(head, done) + 4u64), at(head, done) <= 12u64); }
            have to_integer(16u64 - done) < to_integer(16u64 - at(head, done)) by { deduce(to_integer(done) == to_integer(at(head, done) + 4u64), at(head, done) <= 12u64); }
        }
    }
}
```

```expect
fail: The caller needs an owner or a live view that covers it.
```
