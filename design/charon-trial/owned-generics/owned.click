verifying "owned.rs";
import click::separation;

// A value of an unbounded type parameter owns what its type owns, `T(x)`:
// `boxed` moves `x` in, consuming `T(x)` from its caller, and the box it
// returns owns it, `Box<T>(result)` holding `T(*result)`. At `u32`, which
// owns nothing, `T(x)` is not written.

fn owned_generics::boxed<T>(x: T) -> Box<T> {
    produces Box<T>(result);
    ensures result != 0;
    ensures *result == x;
}

fn owned_generics::boxed_word(x: u32) -> u32 {
    ensures result == x;
}

// `unboxed` moves the value out of a box it is given: it consumes the
// caller's `Box<T>(b)`, which owns `*b` and `T(*b)`, frees the box, and
// returns `*b` with what it owns. `unboxed_word` gets back the word it boxed.

fn owned_generics::unboxed<T>(b: Box<T>) -> T {
    consumes Box<T>(b);
    ensures result == old(*b);
}

fn owned_generics::unboxed_word(x: u32) -> u32 {
    ensures result == x;
}

// `drop_nested` boxes a box by the generic `boxed` and reads the word back
// out. Dropping the outer box is Rust's box drop: the box in it is dropped
// first, by the same rule, `Box::drop<u32>(*b)`, and then the outer one,
// `Box::drop<Box<u32>>(b)`, so nothing leaks. Each frees its allocation and
// cell, unfolded from the whole `Box<Box<u32>>` that `boxed` returns.

fn owned_generics::drop_nested(x: u32) -> u32 {
    ensures result == x;
} by {
    // `Box::new` gives its box's parts; `boxed` takes a whole `Box<u32>`.
    step_until(statement(0).call(1).entry);
    fold(Box<u32>(statement(0).call(Box::new<u32>, 0).result));
    // `boxed` returns a whole `Box<Box<u32>>`; dropping it frees each box.
    step_until(call(Box::drop<u32>, 0).entry);
    unfold(Box<Box<u32>>(b));
    unfold(Box<u32>(*b));
    step_until(function.exit);
}

// `unwrap_nested` moves the inner box out of the outer one and frees the
// outer one. A box's value is its address and the value in it, so
// `result == old(*b)` says the inner box comes out with its `u32`:
// `**b` read at entry. The freed 8 bytes and the outer allocation token are
// separate from the inner box, so the drop's footprint is too; restricted to
// the inner box's cell, that footprint leaves `**b` unchanged.

fn owned_generics::unwrap_nested(b: Box<Box<u32>>) -> Box<u32> {
    consumes Box<Box<u32>>(b);
    produces Box<u32>(result);
    ensures result == old(*b);
} by {
    step_until(call(Box::drop<Box<u32>>, 0).entry);
    have separate(memory((b as (uint8*))[0..8]), Box<u32>(old(*b)));
    unfold(Box<Box<u32>>(b));
    have separate(allocation(b, 8), Box<u32>(old(*b)));
    // Unfolding the inner box publishes the cell it contains.
    unfold(Box<u32>(old(*b)));
    fold(Box<u32>(old(*b)));
    step();
    have separate(call(Box::drop<Box<u32>>, 0).footprint, Box<u32>(old(*b))) by {
        deduce(
            separate(memory((b as (uint8*))[0..8]), Box<u32>(old(*b))),
            separate(allocation(b, 8), Box<u32>(old(*b)))
        );
    }
    have contains(call(Box::drop<Box<u32>>, 0).footprint, call(Box::drop<Box<u32>>, 0).footprint) by {
        apply(separation::contains_refl(call(Box::drop<Box<u32>>, 0).footprint));
    }
    have contains(Box<u32>(old(*b)), memory(old(*b)[0]));
    have separate(call(Box::drop<Box<u32>>, 0).footprint, memory(old(*b)[0])) by {
        apply(separation::separate_restrict(
            call(Box::drop<Box<u32>>, 0).footprint,
            Box<u32>(old(*b)),
            call(Box::drop<Box<u32>>, 0).footprint,
            memory(old(*b)[0])
        ));
    }
    have at(call(Box::drop<Box<u32>>, 0).exit, statement(0).result[0])
        == at(call(Box::drop<Box<u32>>, 0).entry, statement(0).result[0]) by {
        preserve(memory(old(*b)[0]), call(Box::drop<Box<u32>>, 0));
    }
    step_until(function.exit);
}

// `wrap` boxes a box by the generic `boxed`. At `T = Box<u32>`, `boxed`'s
// `*result == x` compares box values, so the inner box keeps the `u32` it
// held: `**result == old(*b)`.

fn owned_generics::wrap(b: Box<u32>) -> Box<Box<u32>> {
    consumes Box<u32>(b);
    produces Box<Box<u32>>(result);
    ensures *result == b;
}

// Dropping a value drops what it owns. `discard` drops a value of a type
// parameter by the abstract drop, `mem::drop<T>`, which consumes `T(x)`;
// `discard_box` drops the value in its box the same way before `Box::drop`
// frees the box. At `Box<u32>`, `discard_nested`'s drop frees both boxes.

fn owned_generics::discard<T>(x: T) {
}

fn owned_generics::discard_box<T>(b: Box<T>) {
    consumes Box<T>(b);
}

fn owned_generics::discard_nested(x: u32) -> u32 {
    ensures result == x;
} by {
    step_until(statement(0).call(1).entry);
    fold(Box<u32>(statement(0).call(Box::new<u32>, 0).result));
    step_until(function.exit);
}

// A generic struct owns what its fields' values own: `Wrap<T>(w)` is
// `T(w.value)`, and a `u32` field owns nothing. A by-value `w: Wrap<T>` and
// a result `-> Wrap<T>` move it with no clause written, as `x: T` moves
// `T(x)`. Dropping `w` is the abstract drop, `mem::drop<Wrap<T>>`, which
// consumes `Wrap<T>(w)`. At `Wrap<Box<u32>>` it is the box's resource:
// `wrap_nested` moves its box into a `Wrap` and frees it by dropping that.

fn owned_generics::wrap_value<T>(value: T) -> owned_generics::Wrap<T> {
    ensures result.value == value;
    ensures result.count == 1u32;
}

fn owned_generics::discard_wrap<T>(w: owned_generics::Wrap<T>) {
}

fn owned_generics::wrap_nested(x: u32) -> u32 {
    ensures result == x;
} by {
    step_until(statement(0).call(1).entry);
    fold(Box<u32>(statement(0).call(Box::new<u32>, 0).result));
    step_until(function.exit);
}

// A box of a generic struct owns the struct's resource: `Box<Wrap<T>>(b)` is
// the library's `Box<T>` clauses at `Wrap<T>`, so it holds `T((*b).value)`.
// Dropping it drops the struct by `mem::drop<Wrap<T>>` before `Box::drop`
// frees the box. At `Wrap<Box<u32>>`, `boxed_wrap_nested` frees both boxes.

fn owned_generics::discard_boxed_wrap<T>(w: owned_generics::Wrap<T>) {
}

fn owned_generics::boxed_wrap_nested(x: u32) -> u32 {
    ensures result == x;
} by {
    step_until(statement(0).call(1).entry);
    fold(Box<u32>(statement(0).call(Box::new<u32>, 0).result));
    step_until(function.exit);
}
