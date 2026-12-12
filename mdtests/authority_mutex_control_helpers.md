# Acquiring and releasing helpers transfer an authority-bearing control

Independently verified helpers lock and unlock the mutex through ordinary
`owns`/`produces`/`consumes` clauses. The acquiring helper hands its caller
the guard and the protected control; the releasing helper takes back the
guard and a restored replacement control. The creator opens each returned
control: the first critical section creates a member, and the second
observes the current count of one, spends that member, and restores the
control at zero. Neither helper can open the control itself.

```c filename=authority_mutex_control_helpers.c
#include <pthread.h>
struct object { pthread_mutex_t mu; int refs; };
void acquire(struct object *obj) { pthread_mutex_lock(&obj->mu); }
void release(struct object *obj) { pthread_mutex_unlock(&obj->mu); }
int run(void) {
    struct object *obj = malloc(sizeof(struct object));
    if (obj == 0) return -1;
    obj->refs = 0;
    pthread_mutex_init(&obj->mu, 0);
    acquire(obj);
    obj->refs = obj->refs + 1;
    release(obj);
    acquire(obj);
    obj->refs = obj->refs - 1;
    release(obj);
    pthread_mutex_destroy(&obj->mu);
    free(obj);
    return 0;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "authority_mutex_control_helpers.c";
authorized resource reference(obj: struct object*) {}

resource control(obj: struct object*) {
    field refs: int32;
    owns obj->refs;
    owns authority(reference(obj));
    fact obj->refs == refs;
    fact refs == count(reference(obj));
}

void acquire(struct object *obj) {
    owns access: mutex_use(&obj->mu, control(obj));
    produces guard: mutex_guard(&obj->mu);
    produces state: control(obj);
} by {
    let { guard: acquired, state: state } = step(pthread_mutex_lock, { access: access });
    step();
    close();
}

void release(struct object *obj) {
    owns access: mutex_use(&obj->mu, control(obj));
    consumes guard: mutex_guard(&obj->mu);
    consumes state: control(obj);
} by {
    step(pthread_mutex_unlock, { access: access, guard: guard, state: state });
    step();
    close();
}

int32 run() {
    ensures result == -1 or result == 0;
} by {
    step();
    step();
    branch { true => { step(); close(); } false => {} }
    step();
    create(authority(reference(obj)));
    let control = fold(control(obj), { refs: 0 });
    let { lifetime: lifetime } = step(pthread_mutex_init, { state: control });
    let { guard: first, state: entered } = step(acquire, { access: lifetime });
    unfold(entered);
    step();
    create(reference(obj));
    let retained = fold(control(obj), { refs: 1 });
    step(release, { access: lifetime, guard: first, state: retained });
    let { guard: second, state: reentered } = step(acquire, { access: lifetime });
    unfold(reentered);
    have count(reference(obj)) == 1;
    destroy(reference(obj));
    step();
    let released = fold(control(obj), { refs: 0 });
    step(release, { access: lifetime, guard: second, state: released });
    step(pthread_mutex_destroy, { lifetime: lifetime });
    unfold(released);
    destroy(authority(reference(obj)));
    step();
    step();
    close();
}
```

```expect
pass
```
