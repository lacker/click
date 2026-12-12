# An unchained `assignment` region is refused as a point

Unchained `assignment(x, 1)` is an execution target for `step_until` only.
As a point in `at(...)` it is refused with the forms that do name one:
the chained `statement(i).assignment(...)`.

```c filename=assignment.c
int f(int *p) { int x = 1; x = *p; return x; }
```

```click
verifying "assignment.c";
int32 f(int32* p) {
    views p[0..1];
    ensures result == p[0];
} by {
    step_until(function.exit);
    have at(assignment(x, 1).exit, x) == p[0] by close();
    close();
}
```

```expect
fail: assignment and read regions are supported only by `step_until`; use a statement-relative point
```
