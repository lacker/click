# A bare proof `if` after an obtain rejoins before a later `if ensuring`

After return, a bare proof `if` whose arms only state facts rejoins over the
shared returned state. Its condition and arms can read a value named by an
earlier `obtain`, even when a later `if ... ensuring` sends the proof through
deferred outcome checking.

```c filename=obtain_guard.c
int use_obtain(int n) { return n; }
```

```click
verifying "obtain_guard.c";

int32 use_obtain(int32 n) {
    requires (0..n).any(|i| { i != 1 });
    ensures exists (k: int32) { k < result };
} by {
    step_until(function.exit);
    let k = obtain((0..n).any(|i| { i != 1 }));
    if k < n {
        have k < n by close();
    } else {
        have false by close();
    }
    if result == n ensuring {} then {
        have result == n by close();
    } else {
        have false by close();
    }
    witness(k);
    close();
}
```

```expect
pass
```
