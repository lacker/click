# A goal refuted by its reads names contradictory facts as its only route

`false` is refuted wherever it is read, but contradictory facts still prove
it. The note says the goal holds only through such a contradiction and how to
use one, rather than that no further fact proves it.

```click
theorem impossible(i: uint64) {
    requires i >= 4u64;
    requires i == 0u64;
    ensures false by { close(); }
}
```

```expect
fail: holds only if the available facts contradict each other
```
