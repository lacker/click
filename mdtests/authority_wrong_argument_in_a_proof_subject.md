# A proof authority subject takes wildcards after its anchor

A proof names population authority as a contract does: the protected family
applied to its pointer anchor, then only `_`. Naming one member, as
`authority(slot(&pool, p))` does, is refused with the contract's error
(`docs/concepts/resources.md`, Populations and authority).

```c filename=authority_wrong_argument_in_a_proof_subject.c
void issue(int32* pool, int32* p) { }
void update(int32* pool, int32* p) { p[0] = 7; }
void release(int32* pool, int32* p) { }
int32 lifecycle() {
    int32 pool = 0;
    int32* p = malloc(8);
    if (p == 0) return 0;
    p[0] = 1;
    p[1] = 2;
    issue(&pool, p);
    update(&pool, p);
    release(&pool, p);
    int32 result = p[0] + p[1];
    free(p);
    return result;
}
```

```click
authorized resource cell(pool: int32*, p: int32*) { owns p[0..1]; }
authorized resource slot(pool: int32*, p: int32*) { owns cell(pool, p); }
verifying "authority_wrong_argument_in_a_proof_subject.c";
void issue(int32* pool, int32* p) {
    owns authority(slot(pool, _));
    consumes cell(pool, p);
    requires defined(count(slot(pool, _)) + 1);
    produces slot(pool, p);
    ensures to_integer(count(slot(pool, _))) == to_integer(old(count(slot(pool, _))) + 1);
} by { create(slot(pool, p)); step_until(function.exit); close(); }
void update(int32* pool, int32* p) {
    owns slot(pool, p);
    ensures p[0] == 7;
} by { with(slot(pool, p)) { with(cell(pool, p)) { step(); } } step_until(function.exit); close(); }
void release(int32* pool, int32* p) {
    owns authority(slot(pool, _));
    consumes slot(pool, p);
    produces cell(pool, p);
    ensures p[0] == old(p[0]);
    ensures to_integer(count(slot(pool, _))) == to_integer(old(count(slot(pool, _))) - 1);
} by { destroy(slot(pool, p)); step_until(function.exit); close(); }
int32 lifecycle() { ensures result == 0 or result == 9; } by {
    step(); step(); step(); step();
    branch { true => { step_until(function.exit); close(); } false => {} }
    step(); step();
    create(authority(cell(&pool, _)));
    create(cell(&pool, p));
    create(cell(&pool, p + 1));
    create(authority(slot(&pool, _)));
    have separate(authority(slot(&pool, p)), cell(&pool, p));
    create(slot(&pool, p + 1));
    step(); step(); step();
    have to_integer(count(slot(&pool, _))) == 1;
    have to_integer(count(cell(&pool, _))) == 2;
    with(cell(&pool, p)) {
        with(slot(&pool, p + 1)) {
            with(cell(&pool, p + 1)) { step(); step(); }
        }
    }
    destroy(slot(&pool, p + 1));
    destroy(authority(slot(&pool, _)));
    destroy(cell(&pool, p));
    destroy(cell(&pool, p + 1));
    destroy(authority(cell(&pool, _)));
    step_until(function.exit); close();
}
```

```expect
fail: authority requires R(anchor) or R(anchor, _, ...) with a pointer anchor
```
