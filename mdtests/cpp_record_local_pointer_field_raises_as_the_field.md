# A C++ record local's pointer field raises as the field

`first.p` points at `value`. The destructor of `first` needs `owns this->p[0..1]`. With no proof, the refusal names that cell through the field, `first.p[0]`, not as `first[0]`. The field's own storage, owned for an earlier requirement, is `first.p`.

```cpp filename=restore_twice.cpp function=restore_twice profile=normal_only
struct Restore {
    int* p;
    int saved;

    explicit Restore(int* slot) noexcept : p(slot), saved(*slot) {
        *p = 7;
    }

    ~Restore() noexcept {
        *p = saved;
    }
};

int restore_twice(bool early, int& value) noexcept {
    Restore first(&value);
    Restore second(&value);
    if (early) {
        return value;
    }
    value = 9;
    return value;
}
```

```click
verifying "restore_twice.cpp";

Restore::Restore(int32* slot) {
    owns this->p;
    owns this->saved;
    owns slot[0..1];
    ensures this->p == slot;
    ensures this->saved == old(slot[0]);
    ensures slot[0] == 7;
}

Restore::~Restore() {
    requires separate(memory(*this), memory(this->p[0..1]));
    owns this->p;
    owns this->saved;
    owns this->p[0..1];
    ensures this->p == old(this->p);
    ensures this->saved == old(this->saved);
    ensures this->p[0] == old(this->saved);
}

int32 restore_twice(bool early, int32& value) {
    owns value;
    ensures early == true implies result == 7;
    ensures early == false implies result == 9;
    ensures value == old(value);
}
```

```expect
fail: missing resource fact `owns first.p[0]`
```
