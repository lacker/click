// The contracts of the Rust core and alloc methods an import calls, as
// generic `extern fn` blocks over their type parameters. This file is not
// a module: the Rust importer appends it to a sidecar when an import calls
// one of its methods, and each block is written out at each type a
// call names, `Vec::push<u32>`, as a sidecar's generic function is. A block
// no call names is dropped. An instance takes its declaration's parameter
// names by position.
//
// The `Vec` contracts state each call's effect on the library's `Vec<T>`
// value (`library/rust/vec.click`). A vector holds at most `u64::MAX`
// elements, the length `vec::len` can state, and `push` requires room below
// it; Rust's own bound is smaller (a vector of `u8` holds at most
// `isize::MAX` elements), so a proof that meets this requirement is sound
// only up to Rust's allocation limit, which aborts rather than returns.

fn Vec::new<T>() -> Vec<T> {
    ensures click::rust::vec::len(result) == 0u64;
}

// The capacity is outside the model: the vector is empty.
fn Vec::with_capacity<T>(capacity: usize) -> Vec<T> {
    ensures click::rust::vec::len(result) == 0u64;
}

// The new value, and what the library's axioms say of it, so a caller
// reads the length and elements without citing them.
fn Vec::push<T>(v: &mut Vec<T>, x: T) {
    owns *v;
    requires click::rust::vec::len(*v) < 18446744073709551615u64;
    ensures *v == click::rust::vec::push(old(*v), x);
    ensures click::rust::vec::len(*v) == click::rust::vec::len(old(*v)) + 1;
    ensures click::rust::vec::get(*v, click::rust::vec::len(old(*v))) == x;
    ensures forall (k: usize) { k < click::rust::vec::len(old(*v)) implies click::rust::vec::get(*v, k) == click::rust::vec::get(old(*v), k) };
}

fn Vec::len<T>(v: &Vec<T>) -> usize {
    views *v;
    ensures result == click::rust::vec::len(old(*v));
}

// Rust panics unless the index is in bounds.
fn Vec::index<T>(v: &Vec<T>, i: usize) -> T {
    views *v;
    requires i < click::rust::vec::len(*v);
    ensures result == click::rust::vec::get(old(*v), i);
}

// `<[T]>::swap(s, a, b)`: it owns the slice, Rust panics unless both
// indices are in bounds, and the two elements are exchanged while every
// other element is unchanged.
fn slice::swap<T>(s: &mut [T], a: usize, b: usize) {
    owns *s;
    requires a < s.len();
    requires b < s.len();
    ensures s[a] == old(s[b]);
    ensures s[b] == old(s[a]);
    ensures forall (k: usize) { k < s.len() and k != a and k != b implies s[k] == old(s[k]) };
}

// `<[T]>::split_at(s, mid)`: Rust panics unless `mid <= s.len()`, and the
// result is the pair of subslices `s[..mid]` and `s[mid..]`. A shared slice
// owns nothing, so the call reads no memory and lends none.
fn slice::split_at<T>(s: &[T], mid: usize) -> (&[T], &[T]) {
    requires mid <= s.len();
    ensures result == (s[..mid], s[mid..]);
}

// `<[T]>::split_at_mut(s, mid)`: as `split_at`, on a mutable slice. A
// reference is the address of the place it borrows, and rustc has checked
// the borrows, so the caller's `owns *s` covers writes through either half
// (`left[i]` is `s[i]`, `right[j]` is `s[mid + j]`) and passing a half on
// lends a sub-range of what the caller holds; the call itself reads and
// writes no memory.
fn slice::split_at_mut<T>(s: &mut [T], mid: usize) -> (&mut [T], &mut [T]) {
    requires mid <= s.len();
    ensures result == (s[..mid], s[mid..]);
}

// `Option::unwrap(o)` and `Option::expect(o, message)`: Rust panics unless
// `o` is `Some`, whose payload is the result. `expect`'s message serves the
// panic alone and is not passed.
fn Option::unwrap<T>(o: Option<T>) -> T {
    requires o != Option<T>::None;
    ensures o == Option<T>::Some(result);
}

fn Option::expect<T>(o: Option<T>) -> T {
    requires o != Option<T>::None;
    ensures o == Option<T>::Some(result);
}

// `Option::take(o)` is `mem::replace(o, None)`: the option moves out and
// `None` is left in its place.
fn Option::take<T>(o: &mut Option<T>) -> Option<T> {
    owns *o;
    ensures result == old(*o);
    ensures *o == Option<T>::None;
}

// `Option::unwrap_or(o, d)` is the library's `option::unwrap_or`.
fn Option::unwrap_or<T>(o: Option<T>, d: T) -> T {
    ensures result == click::rust::option::unwrap_or(o, d);
}

// `Result::unwrap(r)` and `Result::expect(r, message)`: Rust panics unless
// `r` is `Ok`, whose payload is the result.
fn Result::unwrap<T, E>(r: Result<T, E>) -> T {
    requires exists (value: T) { r == Result<T, E>::Ok(value) };
    ensures r == Result<T, E>::Ok(result);
}

fn Result::expect<T, E>(r: Result<T, E>) -> T {
    requires exists (value: T) { r == Result<T, E>::Ok(value) };
    ensures r == Result<T, E>::Ok(result);
}

// `Result::unwrap_or(r, d)` is the library's `result::unwrap_or`.
fn Result::unwrap_or<T, E>(r: Result<T, E>, d: T) -> T {
    ensures result == click::rust::result::unwrap_or(r, d);
}

// What holding a `Box<T>` holds: its allocation, `sizeof(T)` bytes, the `T`
// in it, and what that `T` owns, `T(*self)`: nothing for a scalar or a `Copy`
// type, the inner box's resource for a box of a box. `self` is the box, its
// address. A box moved into a function is consumed from the caller, and one
// moved out is produced for it. A box of a
// zero-sized `T` owns a zero-byte allocation, and its `*self` is the empty
// range.
type Box<T> {
    owns allocation(self, sizeof(T));
    owns *self;
    owns T(*self);
}

// A `Box<T>` owns its allocation, `sizeof(T)` bytes, and the value in it,
// and it is never null. `Box::new(x)` moves `x` into a new allocation the
// box owns. Allocation failure aborts the program rather than returning.
// For a zero-sized `T` Rust calls no allocator and returns a dangling,
// aligned, non-null pointer; the box's allocation is then zero bytes, which
// owns nothing and whose address may be another zero-sized box's.
fn Box::new<T>(x: T) -> Box<T> {
    allocates(result, sizeof(T));
    consumes T(x);
    produces *result;
    produces T(*result);
    ensures result != 0;
    ensures aligned(result, alignof(T));
    ensures *result == x;
}

// `core::mem::drop(x)` drops `x`, consuming what it owns, `T(x)`: nothing
// for a scalar or a `Copy` type, the box's resource for a box, what its
// fields own for a generic struct with no box field. It is the abstract
// drop: dropping a value of a type parameter or of such a struct is this
// call, whether the value is a local or the value in a box, which a box's
// drop drops before `Box::drop` frees the box.
// Where `T(x)` is nothing, a scalar or a `Copy` type, it states nothing else.
fn mem::drop<T>(x: T) {
    consumes T(x);
    ensures true;
}

// `<Box<T> as Drop>::drop(b)` frees the box's allocation, after its value
// was dropped or moved out: it needs the storage, initialized or not, and
// no alignment, which a free does not read.
fn Box::drop<T>(b: Box<T>) {
    consumes allocation(b, sizeof(T));
    consumes uninitialized(*b);
}
