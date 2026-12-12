# Birth cannot also return the child transferred into its body

```c filename=contained_bad.c
void issue(int32* pool, int32* p) { }
```

```click
resource cell(pool: int32*, p: int32*) { owns p[0..1]; }
authorized resource slot(pool: int32*, p: int32*) { owns cell(pool, p); }
verifying "contained_bad.c";
void issue(int32* pool, int32* p) {
    owns authority(slot(pool, _));
    owns cell(pool, p);
    requires defined(count(slot(pool, _)) + 1);
    produces slot(pool, p);
} by { create(slot(pool, p)); }
```

```expect
fail: missing resource fact `owns cell(pool, p)`
```
