# A reference's lifetime end keeps a parameter field's read version

`back`'s reference slot goes out of scope after `back = 19`. Its lifetime end changes no byte of `view`, so `view.data` read after the slot ends is the read at the region's exit.

```cpp filename=lifetime.cpp function=probe profile=normal_only
struct View {
 int* data;
 unsigned long size;
};
unsigned long probe(View& view, unsigned long n) noexcept {
 View copy{view.data, n};
 view = copy;
 int& back = *view.data;
 back = 19;
 return view.size;
}
```

```click
verifying "lifetime.cpp";
uint64 probe(struct View& view, uint64 n) {
 owns view.data;
 owns view.size;
 owns view.data[0..1];
 ensures view.data == old(view.data);
} by {
    step_until(region(6).entry);
    have separate(memory(back), memory(view.data)) by close();
    step();
    have separate(region(6).footprint, memory(view.data)) by {
        deduce(at(region(6).entry, separate(memory(back), memory(view.data))));
    }
    have view.data == at(region(6).entry, view.data) by {
        preserve(memory(view.data), region(6));
    }
    step();
    have view.data == at(region(6).exit, view.data) by close();
}
```

```expect
pass
```
