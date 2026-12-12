verifying "arrays.rs";

fn literal() -> u32 { ensures result == 5u32; }
fn repeated(value: u8) -> u8 { ensures result == value; }
fn independent() -> i32 { ensures result == 8; }
fn replace() -> u32 { ensures result == 8u32; }
fn copy_reference(words: &[u32; 2]) -> u32 {
    views words[0..2];
    ensures result == words[0];
}
fn copy_into(target: &mut [u32; 2], source: &[u32; 2]) {
    owns target[0..2];
    views source[0..2];
    ensures target[0] == old(source[0]);
    ensures target[1] == old(source[1]);
}
fn zero() -> usize { ensures result == 0u64; }

fn next(value: &mut u32) -> u32 {
    requires *value < 255u32;
    owns value[0..1];
    ensures result == old(*value);
    ensures *value == old(*value) + 1u32;
} by {
    step_until(function.exit);
    have 0 <= old(to_integer(*value)) + 1;
    have old(to_integer(*value)) < 255;
    have old(to_integer(*value)) + 1 <= 255 by {
        apply(click::integer::add_one_le_of_lt(old(to_integer(*value)), 255));
    }
    have to_integer(*value) == old(to_integer(*value)) + 1 by {
        have old(to_integer(*value)) + 1 <= 4294967295;
        apply(click::integer::uint32_add_to_integer(old(*value), 1u32));
        have *value == old(*value) + 1u32 by close();
        rewrite(*value, old(*value) + 1u32);
        close();
    }
    close();
}
fn repeat_call(value: &mut u32) -> u32 {
    requires *value == 4u32;
    owns value[0..1];
    ensures result == 4u32;
    ensures *value == 5u32;
} by {
    // next has incremented *value. The array initializer writes only words.
    step_until(statement(0).region(7).entry);
    have *value == 5u32;
    step();
    have separate(statement(0).region(7).footprint, memory(*value));
    have *value == at(statement(0).region(7).entry, *value) by {
        preserve(memory(*value), statement(0).region(7));
    }
}
fn zero_repeat_call(value: &mut u32) -> usize {
    requires *value == 4u32;
    owns value[0..1];
    ensures result == 0u64;
    ensures *value == 5u32;
}
fn ordered_calls(value: &mut u32) -> u32 {
    requires *value == 4u32;
    owns value[0..1];
    ensures result == 5u32;
    ensures *value == 6u32;
}
fn borrow_local() -> u32 { ensures result == 10u32; }
fn first_arg(first: u32, _second: u32) -> u32 { ensures result == first; }
fn argument_order(value: &mut u32) -> u32 {
    requires *value == 4u32;
    owns value[0..1];
    ensures result == 4u32;
    ensures *value == 5u32;
} by {
    // next has incremented *value. The array initializer writes only words.
    step_until(statement(0).region(17).entry);
    have *value == 5u32;
    step();
    have separate(statement(0).region(17).footprint, memory(*value));
    have *value == at(statement(0).region(17).entry, *value) by {
        preserve(memory(*value), statement(0).region(17));
    }
}
fn self_copy() -> u8 { ensures result == 2; }
fn assignment_order(value: &mut u32) -> u32 {
    requires *value == 4u32;
    owns value[0..1];
    ensures result == 4u32;
    ensures *value == 5u32;
}
