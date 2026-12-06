pub fn boxed<T>(x: T) -> Box<T> {
    Box::new(x)
}

pub fn boxed_word(x: u32) -> u32 {
    let b = boxed(x);
    *b
}

pub fn unboxed<T>(b: Box<T>) -> T {
    *b
}

pub fn unboxed_word(x: u32) -> u32 {
    unboxed(boxed(x))
}

pub fn drop_nested(x: u32) -> u32 {
    let b = boxed(Box::new(x));
    **b
}

pub fn unwrap_nested(b: Box<Box<u32>>) -> Box<u32> {
    *b
}

pub fn wrap(b: Box<u32>) -> Box<Box<u32>> {
    boxed(b)
}

pub fn discard<T>(x: T) {
    let _ = x;
}

pub fn discard_box<T>(b: Box<T>) {
    let _ = b;
}

pub fn discard_nested(x: u32) -> u32 {
    discard_box(boxed(Box::new(x)));
    x
}

pub struct Wrap<T> {
    value: T,
    count: u32,
}

pub fn wrap_value<T>(value: T) -> Wrap<T> {
    Wrap { value, count: 1 }
}

pub fn discard_wrap<T>(w: Wrap<T>) {
    let _ = w;
}

pub fn wrap_nested(x: u32) -> u32 {
    let w = wrap_value(Box::new(x));
    discard_wrap(w);
    x
}

pub fn discard_boxed_wrap<T>(w: Wrap<T>) {
    let b = Box::new(w);
    let _ = b;
}

pub fn boxed_wrap_nested(x: u32) -> u32 {
    let w = wrap_value(Box::new(x));
    let b = Box::new(w);
    let _ = b;
    x
}
