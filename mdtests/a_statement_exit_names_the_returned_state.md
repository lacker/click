# A statement exit can name the returned state

The named state sees the final write through the caller's pointer.

```c filename=set_value.c
int set_value(int *p) {
    *p = 3;
    *p = 7;
    return 7;
}
```

```click
verifying "set_value.c";

int set_value(int *p) {
    owns p[0..1];
    ensures result == at(statement(2).exit, p[0]);
} by {
    step();
    step();
    step();
    close();
}
```

```expect
pass
```
