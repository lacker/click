# A C read region has no result value

`statement(0).read(0)` is the load in `return *p;`. A C read region produces
no call result, so `.result` on it is refused; the loaded value is read as
`p[0]` at a recorded point.

```c filename=read.c
int f(int *p) { return *p; }
```

```click
verifying "read.c";
int32 f(int32* p) {
    views p[0..1];
    ensures result == p[0];
} by {
    step_until(function.exit);
    have statement(0).read(0).result == p[0] by close();
    close();
}
```

```expect
fail: `statement(0).read(0).result` has no recorded non-void result at this region's exit
```
