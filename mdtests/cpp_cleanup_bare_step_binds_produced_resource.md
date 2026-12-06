# A bare step inside C++ cleanup binds its produced resource

The cleanup wrapper must bind a call's produced resource by the same rule as a
plain call. `set` consumes the instance the caller's `consumes` binder
`before` holds, so a bare `step()` names the produced instance `after`, the
caller's only `cell_value` `produces` binder, as
`let { after: after } = step(set, { before: before })` would. The output is
used immediately, before the guard is destroyed.

```cpp filename=cleanup_bare.cpp function=caller profile=normal_only
struct Cell { int value; };
struct Guard { int value = 0; ~Guard() noexcept { value = 0; } };
void set(Cell* cell) noexcept { cell->value = 1; }
int caller(Cell* cell) noexcept { Guard guard; set(cell); return 1; }
```

```click
verifying "cleanup_bare.cpp";
resource cell_value(p: Cell*) {
    field value: int32;
    owns *p;
    fact p->value == value;
}
void set(Cell* cell) {
    consumes before: cell_value(cell);
    produces after: cell_value(cell);
    ensures after.value == 1;
} by {
    unfold(before);
    step_until(function.exit);
    let after = fold(cell_value(cell), { value: 1 });
}
Guard::~Guard() { owns *this; }
int32 caller(Cell* cell) {
    consumes before: cell_value(cell);
    produces after: cell_value(cell);
    ensures after.value == 1;
} by {
    step();
    step();
    step();
    have after.value == 1 by { close(); }
    step_until(function.exit);
}
```

```expect
pass
```
