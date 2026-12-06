verifying "held.rs";

function size(o: Option<u32>) -> u32 {
    match o { Option::Some(v) => v, Option::None => 0u32 }
}

fn held_values::shrink(o: &mut Option<u32>) {
    owns *o;
    requires size(*o) >= 1u32;
    ensures size(*o) + 1 <= size(old(*o));
} by {
    step_until(function.exit);
    unfold(size(*o));
    close();
}

fn held_values::peek(o: &Option<u32>) -> u32 {
    views *o;
    ensures result == size(*o);
} by {
    // The implicit tail does not close this claim: at the return it holds
    // `old(*o) == Option::None` (or `Some`) but leaves the claim's `match`
    // unreduced, so each arm rewrites `old(*o)` to its variant.
    step(); step(); step(); step(); step(); step(); step(); step();
    match statement(0).region(1).result {
        Option::None => {
            step_until(function.exit);
            rewrite(old(*o), Option<u32>::None);
            close();
        },
        Option::Some(field_some_0) => {
            step_until(function.exit);
            rewrite(old(*o), Option<u32>::Some(field_some_0));
            close();
        },
    }
}

fn held_values::make(x: u32) -> Option<u32> {
    ensures size(result) == x;
} by {
    step_until(function.exit);
    unfold(size(result));
    close();
}

// The arithmetic closing each claim cites `shrink`'s fact about `o`'s new
// value, which a proof writes `o`, read where `shrink` left it.
fn held_values::constructed(x: u32) -> u32 {
    requires x >= 1u32;
    ensures result < x;
} by {
    have size(Option<u32>::Some(x)) == x by { unfold(size(Option<u32>::Some(x))); close(); }
}

// The value `make` returned, which `o` held before `shrink`, is spelled by
// its call, `<region>.result`.
fn held_values::returned(x: u32) -> u32 {
    requires x >= 1u32;
    ensures result < x;
}
