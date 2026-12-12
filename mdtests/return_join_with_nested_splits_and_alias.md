# Nested proof splits and local point aliases work in a returned join

```c filename=nested_return_join.c
int same(int x) { return x; }
```

```click
verifying "nested_return_join.c";

predicate good() { true }
predicate other() { true }

int same(int x) {
    ensures good();
} by {
    step();
    if x < 0 ensuring { fact good(); } then {
        have good() by { reveal(good()); close(); }
    } else {
        let returned = region(0).exit;
        if x == 0 {
            have at(returned, x) == x by close();
            have good() by { reveal(good()); close(); }
        } else {
            have good() by { reveal(good()); close(); }
        }
    }
    have good() by close();
    cases ensuring { fact other(); } {
        x < 0 => {
            if x == -1 {
                have other() by { reveal(other()); close(); }
            } else {
                have other() by { reveal(other()); close(); }
            }
        }
        x >= 0 => { have other() by { reveal(other()); close(); } }
    }
    have other() by close();
    close();
}
```

```expect
pass
```
