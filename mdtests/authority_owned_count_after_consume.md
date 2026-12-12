```c filename=consume.c
void consume(int32* p) {}
```
```click
authorized resource token(p: int32*) {}
verifying "consume.c";
void consume(int32* p) {
    owns authority(token(p));
    consumes token(p);
    ensures 0 <= count(token(p));
} by {
    have 0 < count(token(p)) by { deduce(1 <= count(token(p))); }
    destroy(token(p));
}
```
```expect
pass
```
