# A unary named helper records exact occurrence consumption

The imported global count stays arbitrary. Each owned identity contributes one
checked death; equal arguments and fields do not merge the occurrences.

```c filename=named_retirement.c
void retire(int32* pool) {}
```

```click
authorized resource ticket(pool: int32*) { field serial: int32; fact serial == 7; }
verifying "named_retirement.c";
void retire(int32* pool) {
    owns authority(ticket(pool));
    consumes left: ticket(pool);
    ensures old(left.serial) == 7;
    ensures to_integer(count(ticket(pool))) == to_integer(old(count(ticket(pool))) - 1);
} by { step_until(function.exit); destroy(left); close(); }
```

```expect
pass
```
