authorized resource reference(obj: struct object*) {}

resource control(obj: struct object*) {
    owns allocation(obj, sizeof(struct object));
    owns *obj;
    owns authority(reference(obj));
    fact obj->refs == count(reference(obj));
}

verifying "object_init.c";
verifying "object_retain.c";
verifying "object_release_nonfinal.c";
verifying "object_release_final.c";

void object_init(struct object* obj) {
    owns uninitialized(*obj);
    ensures obj->refs == 1;
    ensures defined(obj->refs);
}

void object_retain(struct object* obj) {
    owns control(obj);
    requires obj->refs < 2147483647;
    produces reference(obj);
} by {
    with(control(obj)) {
        step();
        create(reference(obj));
    }
}

void object_release_nonfinal(struct object* obj) {
    owns control(obj);
    consumes reference(obj);
    requires obj->refs > 1;
} by {
    with(control(obj)) {
        destroy(reference(obj));
        step();
    }
}

void object_release_final(struct object* obj) {
    requires obj->refs == 1;
    consumes control(obj);
    consumes reference(obj);
} by {
    unfold(control(obj));
    destroy(reference(obj));
    destroy(authority(reference(obj)));
}

verifying "object_retain_many.c";
verifying "object_release_many_nonfinal.c";

void object_retain_many(struct object* obj, int32 amount) {
    requires 0 <= amount;
    requires defined(obj->refs + amount);
    owns control(obj);
    produces amount of reference(obj);
    ensures defined(obj->refs);
} by {
    with(control(obj)) {
        step();
        create(amount of reference(obj));
    }
}

void object_release_many_nonfinal(struct object* obj, int32 amount) {
    requires 0 <= amount;
    requires amount < obj->refs;
    requires defined(1 + amount);
    owns control(obj);
    consumes amount of reference(obj);
    ensures defined(obj->refs);
} by {
    with(control(obj)) {
        destroy(amount of reference(obj));
        step();
    }
}

verifying "refcount_pipeline.c";

int32 refcount_pipeline(int32 amount) {
    requires 0 <= amount;
    requires amount <= 2147483646;
    ensures result == -1 or result == 0;
} by {
    have defined(1 + amount);
    step();
    step();
    branch {
        true => {
            step();
            close();
        }
        false => {}
    }
    step();
    have defined(obj->refs + amount);
    create(authority(reference(obj)));
    create(reference(obj));
    fold(control(obj));
    step();
    with(control(obj)) {
    }
    have amount < obj->refs;
    step();
    with(control(obj)) {
    }
    step();
    step();
    close();
}
