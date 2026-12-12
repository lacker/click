# Reveal widens a typed let before building a constructor

The local `y` holds the exact `int64` value of `x`. The constructor sees
an `int64` field, so the binding must perform the widening before the
constructor uses it. The right side widens `x` directly at the field.

```click quick-solve
spec enum Seq<T> {
    Nil,
    Cons(T, Seq<T>),
}

function wrap_i(x: int32) -> Seq<int64> {
    let y: int64 = x;
    Seq::Cons(y, Seq::Nil)
}

theorem wrapped2(x: int32) {
    ensures wrap_i(x) == Seq<int64>::Cons(x, Seq<int64>::Nil) by {
        reveal(wrap_i(x));
        close();
    }
}
```

```expect
pass
```
