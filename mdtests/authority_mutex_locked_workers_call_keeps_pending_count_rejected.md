# A call between create and join keeps the locked workers pending

The creator calls an unrelated verified function after creating both locked
workers, then opens the control. The call cannot end the workers' pending
changes, so the count observation is still refused.

```c filename=authority_mutex_locked_workers_call_keeps_pending_count_rejected.c
#include <pthread.h>
#include <stddef.h>
struct object { pthread_mutex_t mu; int refs; };
void nothing(void) {}
void *release(void *argument) {
    struct object *obj = argument;
    pthread_mutex_lock(&obj->mu);
    obj->refs = obj->refs - 1;
    pthread_mutex_unlock(&obj->mu);
    return NULL;
}
int run(void) {
    pthread_t a;
    pthread_t b;
    struct object *obj = malloc(sizeof(struct object));
    if (obj == 0) return -1;
    obj->refs = 2;
    pthread_mutex_init(&obj->mu, 0);
    if (pthread_create(&a, NULL, release, obj) != 0) {
        pthread_mutex_destroy(&obj->mu);
        free(obj);
        return 0;
    }
    if (pthread_create(&b, NULL, release, obj) != 0) {
        pthread_join(a, NULL);
        pthread_mutex_destroy(&obj->mu);
        free(obj);
        return 0;
    }
    nothing();
    pthread_mutex_lock(&obj->mu);
    pthread_mutex_unlock(&obj->mu);
    pthread_join(a, NULL);
    pthread_join(b, NULL);
    pthread_mutex_destroy(&obj->mu);
    free(obj);
    return 1;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "authority_mutex_locked_workers_call_keeps_pending_count_rejected.c";
authorized resource reference(obj: struct object*) {}
resource control(obj: struct object*) {
    field refs: int32;
    owns obj->refs;
    owns authority(reference(obj));
    fact obj->refs == refs;
    fact refs == count(reference(obj));
}
void* release(void* argument) {
    owns access: mutex_use(&(argument as (struct object *))->mu, control(argument as (struct object *)));
    consumes reference(argument as (struct object *));
} by {
    step();
    step();
    let { guard: guard, state: state } = step(pthread_mutex_lock, { access: access });
    unfold(state);
    destroy(reference(obj));
    step();
    let restored = fold(control(obj), { refs: obj->refs });
    step(pthread_mutex_unlock, { access: access, guard: guard, state: restored });
    step();
    close();
}
void nothing() {
    ensures 1 == 1;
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
    create(reference(obj));
    create(reference(obj));
    let control = fold(control(obj), { refs: 2 });
    let { lifetime: lifetime } = step(pthread_mutex_init, { state: control });
    step();
    branch {
        true => {
            step(pthread_mutex_destroy, { lifetime: lifetime });
            unfold(control);
            destroy(reference(obj));
            destroy(reference(obj));
            have count(reference(obj)) == 0 by close();
            destroy(authority(reference(obj)));
            step();
            step();
            close();
        }
        false => {}
    }
    step();
    branch {
        true => {
            step();
            step(pthread_mutex_destroy, { lifetime: lifetime });
            unfold(control);
            destroy(reference(obj));
            have count(reference(obj)) == 0 by close();
            destroy(authority(reference(obj)));
            step();
            step();
            close();
        }
        false => {}
    }
    step();
    step();
    unfold(control);
    let control = fold(control(obj), { refs: obj->refs });
    step();
    step();
    step();
    step(pthread_mutex_destroy, { lifetime: lifetime });
    unfold(control);
    have count(reference(obj)) == 0 by close();
    destroy(authority(reference(obj)));
    step();
    step();
    close();
}
```

```expect
fail: count(...) is unknown until pthread_join returns the workers that change this population under its mutex
```
