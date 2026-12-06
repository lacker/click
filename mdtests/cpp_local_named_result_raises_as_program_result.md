# A C++ local named `result` raises as `program::result`

`probe` keeps `change`'s return value in a local named `result`. The proof is incomplete (it lacks the `to_integer` sum steps). The refusal's context cites that local's value as `at(region(4).exit, program::result)`, which lowers to the local. Bare `result` would be `probe`'s own result.

```cpp filename=copy.cpp function=probe profile=normal_only
struct View { int* data; int size; }; int change(View value) noexcept { value.size = 7; *value.data = 9; return value.size; } int probe(View& input) noexcept { int result = change(input); return input.size + result + *input.data; }
```

```click
verifying "copy.cpp";
int32 change(struct View value) {
 owns value.data[0..1];
 ensures result == 7;
 ensures load<int32>(old(value.data)) == 9;
}
int32 probe(struct View& input) {
 views input.data; views input.size;
 owns input.data[0..1];
 requires input.size <= 2147483631;
 ensures result == old(input.size) + 16;
 ensures input.size == old(input.size);
 ensures input.data == old(input.data);
 ensures input.data[0] == 9;
} by {
    step_until(call(change, 0).entry);
    step();
    have input.size == old(input.size) by { close(); }
    have input.data == old(input.data) by { close(); }
    have input.data[0] == 9 by { close(); }
    step();
    step();
    have separate(region(5).footprint, memory(input.data[0])) by close();
    have input.data[0] == at(region(5).entry, input.data[0]) by {
        preserve(memory(input.data[0]), region(5));
    }
    have input.data[0] == 9 by {
        rewrite(input.data[0], at(region(5).entry, input.data[0]));
        close();
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: at(region(4).exit, program::result) == 7
```
