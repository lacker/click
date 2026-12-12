target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "shared_refcount.c";
authorized resource reference(obj: struct object*) {}
authorized resource permit(obj: struct object*) {}
resource control(obj: struct object*) {
    field refs: int32;
    field slack: int32;
    owns obj->refs;
    owns authority(reference(obj));
    owns authority(permit(obj));
    fact 0 <= refs;
    fact 0 <= slack;
    fact obj->refs == refs;
    fact refs == count(reference(obj));
    fact slack == count(permit(obj));
    fact to_integer(refs) + to_integer(slack) == 3;
}
void object_retain(struct object *obj) {
    owns access: mutex_use(&obj->mu, control(obj));
    consumes permit(obj);
    produces reference(obj);
} by {
    let { guard: guard, state: state } = step(pthread_mutex_lock, { access: access });
    let { refs: refs, slack: slack } = unfold(state);
    have count(permit(obj)) >= 1;
    have slack == count(permit(obj));
    have to_integer(1) <= to_integer(slack);
    have to_integer(refs) <= to_integer(2) by deduce(
        to_integer(refs) + to_integer(slack) == 3,
        to_integer(1) <= to_integer(slack)
    );
    have refs <= 2;
    have to_integer(refs + 1) == to_integer(refs) + to_integer(1);
    have to_integer(slack - 1) == to_integer(slack) - to_integer(1);
    have to_integer(refs + 1) + to_integer(slack - 1) == 3 by deduce(
        to_integer(refs + 1) == to_integer(refs) + to_integer(1),
        to_integer(slack - 1) == to_integer(slack) - to_integer(1),
        to_integer(refs) + to_integer(slack) == 3
    );
    destroy(permit(obj));
    create(reference(obj));
    step();
    let restored = fold(control(obj), { refs: refs + 1, slack: slack - 1 });
    step(pthread_mutex_unlock, { access: access, guard: guard, state: restored });
    step();
    close();
}
void object_release(struct object *obj) {
    owns access: mutex_use(&obj->mu, control(obj));
    consumes reference(obj);
    produces permit(obj);
} by {
    let { guard: guard, state: state } = step(pthread_mutex_lock, { access: access });
    let { refs: refs, slack: slack } = unfold(state);
    have count(reference(obj)) >= 1;
    have refs == count(reference(obj));
    have to_integer(1) <= to_integer(refs);
    have to_integer(slack) <= to_integer(2) by deduce(
        to_integer(refs) + to_integer(slack) == 3,
        to_integer(1) <= to_integer(refs)
    );
    have slack <= 2;
    have to_integer(refs - 1) == to_integer(refs) - to_integer(1);
    have to_integer(slack + 1) == to_integer(slack) + to_integer(1);
    have to_integer(refs - 1) + to_integer(slack + 1) == 3 by deduce(
        to_integer(refs - 1) == to_integer(refs) - to_integer(1),
        to_integer(slack + 1) == to_integer(slack) + to_integer(1),
        to_integer(refs) + to_integer(slack) == 3
    );
    destroy(reference(obj));
    create(permit(obj));
    step();
    let restored = fold(control(obj), { refs: refs - 1, slack: slack + 1 });
    step(pthread_mutex_unlock, { access: access, guard: guard, state: restored });
    step();
    close();
}
void* user(void* argument) {
    owns access: mutex_use(&(argument as (struct object *))->mu, control(argument as (struct object *)));
    consumes reference(argument as (struct object *));
    produces permit(argument as (struct object *));
} by {
    step();
    step();
    step(object_release, { access: access });
    step();
    close();
}
int32 run() {
    ensures result == -1 or result == 0 or result == 1;
} by {
    step();
    step();
    step();
    step();
    branch { true => { step(); close(); } false => {} }
    step();
    create(authority(reference(obj)));
    create(authority(permit(obj)));
    create(reference(obj));
    create(permit(obj));
    create(permit(obj));
    let control = fold(control(obj), { refs: 1, slack: 2 });
    let { lifetime: lifetime } = step(pthread_mutex_init, { state: control });
    step(object_retain, { access: lifetime });
    step();
    branch {
        true => {
            step(object_release, { access: lifetime });
            step(object_release, { access: lifetime });
            step(pthread_mutex_destroy, { lifetime: lifetime });
            unfold(control);
            destroy(permit(obj));
            destroy(permit(obj));
            destroy(permit(obj));
            destroy(authority(reference(obj)));
            destroy(authority(permit(obj)));
            step();
            step();
            close();
        }
        false => {}
    }
    step(object_retain, { access: lifetime });
    step();
    branch {
        true => {
            step(object_release, { access: lifetime });
            step();
            step(object_release, { access: lifetime });
            step(pthread_mutex_destroy, { lifetime: lifetime });
            unfold(control);
            destroy(permit(obj));
            destroy(permit(obj));
            destroy(permit(obj));
            destroy(authority(reference(obj)));
            destroy(authority(permit(obj)));
            step();
            step();
            close();
        }
        false => {}
    }
    step();
    step();
    step(object_release, { access: lifetime });
    step(pthread_mutex_destroy, { lifetime: lifetime });
    unfold(control);
    destroy(permit(obj));
    destroy(permit(obj));
    destroy(permit(obj));
    destroy(authority(reference(obj)));
    destroy(authority(permit(obj)));
    step();
    step();
    close();
}

int32 run_reverse_join() {
    ensures result == -1 or result == 0 or result == 1;
} by {
    step();
    step();
    step();
    step();
    branch { true => { step(); close(); } false => {} }
    step();
    create(authority(reference(obj)));
    create(authority(permit(obj)));
    create(reference(obj));
    create(permit(obj));
    create(permit(obj));
    let control = fold(control(obj), { refs: 1, slack: 2 });
    let { lifetime: lifetime } = step(pthread_mutex_init, { state: control });
    step(object_retain, { access: lifetime });
    step();
    branch {
        true => {
            step(object_release, { access: lifetime });
            step(object_release, { access: lifetime });
            step(pthread_mutex_destroy, { lifetime: lifetime });
            unfold(control);
            destroy(permit(obj));
            destroy(permit(obj));
            destroy(permit(obj));
            destroy(authority(reference(obj)));
            destroy(authority(permit(obj)));
            step();
            step();
            close();
        }
        false => {}
    }
    step(object_retain, { access: lifetime });
    step();
    branch {
        true => {
            step(object_release, { access: lifetime });
            step();
            step(object_release, { access: lifetime });
            step(pthread_mutex_destroy, { lifetime: lifetime });
            unfold(control);
            destroy(permit(obj));
            destroy(permit(obj));
            destroy(permit(obj));
            destroy(authority(reference(obj)));
            destroy(authority(permit(obj)));
            step();
            step();
            close();
        }
        false => {}
    }
    step();
    step();
    step(object_release, { access: lifetime });
    step(pthread_mutex_destroy, { lifetime: lifetime });
    unfold(control);
    destroy(permit(obj));
    destroy(permit(obj));
    destroy(permit(obj));
    destroy(authority(reference(obj)));
    destroy(authority(permit(obj)));
    step();
    step();
    close();
}
