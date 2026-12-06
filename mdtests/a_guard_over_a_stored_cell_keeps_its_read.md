# A conditional's guard over a stored cell keeps its read

After `visited[i] = 1`, the read `visited[i]` names the version point the
store made, not the stored value. Lowering keeps it as that read, inside the
guard of an `if` as anywhere else, so `if visited[i] == 0 { 1 } else { 0 }`
stays a conditional. Checking may still use the store to decide the guard, so
`close()` proves the claim. Lowering does not choose the arm from the stored
value (`docs/internals/raise-lower-principle.md`), so the fact raises and
lowers back to itself.

```c filename=mark.c
void mark(int *visited, int i)
{
	visited[i] = 1;
}
```

```click
verifying "mark.c";

void mark(int32* visited, int32 i) {
    requires 0 <= i and i < 4;
    owns visited[0..4];
} by {
    step();
    have to_integer(if visited[i] == 0 { 1 } else { 0 }) == 0 by close();
}
```

```expect
pass
```
