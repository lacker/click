# A predicate receives the reference count by value

After a retain, the proof establishes the predicate again with the new
memory and the incremented count.

```c filename=resource_count_predicate_state.c
struct object {
    int32 refs;
};

struct object* object_retain(struct object* obj) {
    obj->refs = obj->refs + 1;
    return obj;
}
```

```click
authorized resource object_ref(obj: struct object*) {}
resource control(obj: struct object*) {
    owns obj->refs;
    owns authority(object_ref(obj));
    fact obj->refs == count(object_ref(obj));
}

predicate valid_refcount(obj: struct object*, total: int32) {
    obj->refs == total
}

verifying "resource_count_predicate_state.c";

struct object* object_retain(struct object* obj) {
    requires count(object_ref(obj)) < 2147483647;
    requires valid_refcount(obj, count(object_ref(obj)));
    owns control(obj);
    owns object_ref(obj);
    produces object_ref(obj);

    ensures valid_refcount(obj, count(object_ref(obj)));
    ensures result == obj;
} by {
    with(control(obj)) {
        reveal(valid_refcount(obj, count(object_ref(obj))));
        step();
        create(object_ref(obj));
        have valid_refcount(obj, count(object_ref(obj))) by {
            reveal(valid_refcount(obj, count(object_ref(obj))));
            close();
        }
    }
}
```

```expect
pass
```
