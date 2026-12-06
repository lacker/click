# A parenthesized comparison compared with `true` names why it is refused

A C sidecar reads a comparison as a proposition, so `(c <= 57) == true` is not
a `Bool` value compared with `true`. The refusal says so and gives the direct
spelling, instead of reporting a missing `)` at the inner `<=`.

```click
theorem digit(c: uint8) {
    requires 48 <= c and c <= 57;
    ensures true by {
        have (c <= 57) == true by { close(); }
    }
}
```

```expect
fail: a comparison is a proposition, so state it directly, `P` for `(P) == true`
```
