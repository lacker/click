# A local numeric batch supports partial consumption

```c filename=local_batch.c
int32 run() { int32 pool = 0; return 0; }
```

```click
authorized resource token(pool: int32*) {}
verifying "local_batch.c";
int32 run() { ensures result == 0; } by {
    step(); step();
    create(authority(token(&pool)));
    create(0 of token(&pool));
    destroy(0 of token(&pool));
    create(3 of token(&pool));
    have count(token(&pool)) == 3;
    destroy(token(&pool));
    have count(token(&pool)) == 2;
    destroy(2 of token(&pool));
    have count(token(&pool)) == 0;
    destroy(authority(token(&pool)));
}
```

```expect
pass
```
