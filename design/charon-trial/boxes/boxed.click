verifying "boxed.rs";

fn boxed::boxed(x: u32) -> u32 {
    requires x < 100;
    ensures result == x + 1;
}

// A box moves out of `make` and into `read` with its allocation and cell:
// `read` frees them when its box is dropped, and `through` holds them only
// between the two calls.
fn boxed::make(x: u32) -> Box<boxed::Cell> {
    produces allocation(result, sizeof(boxed::Cell));
    produces *result;
    ensures aligned(result, 4);
    ensures result.value == x;
}

fn boxed::read(b: Box<boxed::Cell>) -> u32 {
    consumes allocation(b, sizeof(boxed::Cell));
    consumes *b;
    ensures result == old(b.value);
}

fn boxed::through(x: u32) -> u32 {
    ensures result == x;
}

// A `Some` box owns its cell, holding `Some` of its value; `None` is null.
resource cell_box(p: *mut boxed::Cell) {
    field value: Option<u32>;
    match value {
        Option::None => { fact p == 0; },
        Option::Some(v) => {
            owns allocation(p, sizeof(boxed::Cell));
            owns *p;
            fact p != 0;
            fact aligned(p, 4);
            fact p.value == v;
        },
    }
}

fn boxed::maybe(x: u32, make: bool) -> Option<Box<boxed::Cell>> {
    produces cell: cell_box(result);
    ensures make implies cell.value == Option<u32>::Some(x);
    ensures make == false implies cell.value == Option<u32>::None;
} by {
    cases {
        make => {
            step_until(function.exit);
            let cell = fold(cell_box(result), { value: Option<u32>::Some(x) });
            close();
        }
        not make => {
            step_until(function.exit);
            let cell = fold(cell_box(result), { value: Option<u32>::None });
            close();
        }
    }
}

fn boxed::value_or(o: Option<Box<boxed::Cell>>, d: u32) -> u32 {
    consumes cell: cell_box(o);
    ensures result == (match old(cell.value) { Option::Some(v) => v, Option::None => d });
} by {
    match cell.value {
        Option::Some(v) => { unfold(cell); step_until(function.exit); close(); },
        Option::None => { unfold(cell); step_until(function.exit); close(); },
    }
}

fn boxed::maybe_through(x: u32, make: bool) -> u32 {
    ensures make implies result == x;
    ensures make == false implies result == 0;
} by {
    cases {
        make => { step_until(function.exit); close(); }
        not make => { step_until(function.exit); close(); }
    }
}

// A box's drop drops the value in it as a local of its type is dropped:
// `latched`'s box runs `Latch`'s own `Drop::drop` on the latch in it, then
// `Box::drop` frees the box.
impl Drop for boxed::Latch {
    fn drop(&mut self) {
        owns *self;
        ensures self.count == 0;
    }
}

fn boxed::latched(x: u32) -> u32 {
    ensures result == x;
}
