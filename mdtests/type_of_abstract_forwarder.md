# A lock wrapper forwards a type it cannot inspect

The two helpers need only a mutex pointer. The caller's deposit gives the
projected assertion its family and arguments.

```c filename=type_of_abstract_forwarder.c
#include <pthread.h>
void take(pthread_mutex_t *m) { pthread_mutex_lock(m); }
void give(pthread_mutex_t *m) { pthread_mutex_unlock(m); }
struct counter { pthread_mutex_t mu; unsigned n; };
void inc(struct counter *c) {
    pthread_mutex_init(&c->mu, 0);
    take(&c->mu);
    c->n++;
    give(&c->mu);
    pthread_mutex_destroy(&c->mu);
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "type_of_abstract_forwarder.c";

resource count(c: struct counter*) {
    field n: uint32;
    owns c->n;
    fact c->n == n;
}

void take(pthread_mutex_t *m) {
    owns u: mutex_use(m);
    produces held: mutex_guard(m);
    produces data: type_of(u.payload);
} by {
    step();
    step();
    close();
}
void give(pthread_mutex_t *m) {
    owns permission: mutex_use(m);
    consumes token: mutex_guard(m);
    consumes deposit: type_of(permission.payload);
} by {
    step();
    step();
    close();
}
void inc(struct counter *c) {
    requires aligned(&c->mu, 8);
    owns c->mu;
    consumes initial: count(c);
    produces final_state: type_of(initial);
} by {
    let { lifetime: l } = step(pthread_mutex_init, { state: initial });
    let { held: g, data: current } = step(take, { u: l });
    unfold(current);
    step();
    let next = fold(count(c), { n: c->n });
    step(give, { permission: l, token: g, deposit: next });
    let { state: final_state } = step(pthread_mutex_destroy, { lifetime: l });
    step();
    close();
}
```

```expect
pass
```
