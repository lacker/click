# Scalar allocation supplies separable private-body ownership

Scalar declarations supply owned memory ranges that members can package.
Opening a member grants access to its cell; unfolding returns the permission.

```c filename=wildcard_private_body.c
int32 lifecycle() {
    int32 pool = 0;
    int32 first = 1;
    int32 second = 2;
    first = 7;
    return first + second;
}
```

```click
authorized resource slot(pool: int32*, p: int32*) { owns p[0..1]; }
verifying "wildcard_private_body.c";
int32 lifecycle() { ensures result == 9; } by {
    step(); step(); step(); step(); step(); step();
    create(authority(slot(&pool, _)));
    create(slot(&pool, &first));
    create(slot(&pool, &second));
    have count(slot(&pool, _)) == 2 by close();
    with(slot(&pool, &first)) { step(); }
    have count(slot(&pool, _)) == 2 by close();
    destroy(slot(&pool, &first));
    destroy(slot(&pool, &second));
    destroy(authority(slot(&pool, _)));
}
```

```expect
pass
```
