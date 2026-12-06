# Preserve names an ambiguous read at the footprint entry

The goal reads `view.size` as well as the separated cell, so both endpoints of
the footprint read two `int32` addresses. `preserve` requires one, and its
refusal says which endpoint reads more than one.

```cpp filename=construct-assignment.cpp function=probe profile=normal_only
int* identity(int* p) noexcept { return p; }
struct View {
 int* data;
 int size;
 View(int* p, int n) noexcept : data(identity(p)), size(n) {}
 View& operator=(const View&) noexcept = default;
};
View resize(const View& view, int n) noexcept { return View(view.data, n); }
int& last(const View& view) noexcept { return *(view.data + (view.size - 1)); }
int& probe(View& view, int n) noexcept {
 int size = view.size;
 int& back = last(view);
 view = resize(view, size - 1);
 return back;
}
```

```click
verifying "construct-assignment.cpp";
int32* identity(int32* p) { ensures result == p; }
View::View(int32* p, int32 n) {
 owns this->data;
 owns this->size;
 ensures this->data == p;
 ensures this->size == n;
}
struct View resize(const struct View& view, int32 n) {
 views view.data;
 ensures result.data == old(view.data);
 ensures result.size == n;
 ensures view.data == old(view.data);
}
int32& last(const struct View& view) {
 views view.data;
 views view.size;
 views view.data[0..view.size];
 requires 1 <= view.size;
 requires view.size <= 1073741823;
 ensures &result == old(view.data) + (old(view.size) - 1);
 ensures result == old(view.data[view.size - 1]);
} by { have 0 <= view.size - 1 by { deduce(1 <= view.size, view.size <= 1073741823); } have view.size - 1 < view.size by { deduce(1 <= view.size, view.size <= 1073741823); } step_until(function.exit); close(); }
int32& probe(struct View& view, int32 n) {
 owns view.data;
 owns view.size;
 views view.data[0..view.size];
 requires 1 <= view.size;
 requires view.size <= 1073741823;
 ensures &result == old(view.data) + (old(view.size) - 1);
 ensures result == old(view.data[view.size - 1]);
 ensures view.data == old(view.data);
 ensures view.size == old(view.size) - 1;
} by {
 have 0 <= view.size - 1 by deduce(1 <= view.size, view.size <= 1073741823);
 have view.size - 1 < view.size by deduce(1 <= view.size, view.size <= 1073741823);
 step_until(region(3).entry);
 have view.data[view.size - 1] == old(view.data[view.size - 1]);
 step();
 have separate(region(3).footprint, memory(view.data[(view.size - 1)..view.size]));
 have view.data[view.size - 1] == at(region(3).entry, view.data[view.size - 1]) by {
  preserve(memory(view.data[(view.size - 1)..view.size]), region(3));
 }
 step_until(function.exit);
 close();
}
```

```expect
fail: preserve requires the goal to read one int32 address at the footprint entry, but it reads more than one there
```
