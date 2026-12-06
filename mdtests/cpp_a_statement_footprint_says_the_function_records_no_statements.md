# A C++ region footprint named by `statement(i)` says the function records no statements

```cpp filename=footprint.cpp function=probe profile=normal_only
int probe(int* p, int* q) noexcept { *p = 1; *q = 2; return *p; }
```

```click
verifying "footprint.cpp";
int32 probe(int32* p, int32* q) {
    owns p[0..1];
    owns q[0..1];
    ensures result == 1;
} by {
    step();
    step();
    have separate(statement(1).footprint, memory(p[0..1])) by close();
    step_until(function.exit);
    close();
}
```

```expect
fail: this function's source records no statements as written
```
