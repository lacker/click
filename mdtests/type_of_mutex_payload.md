# The input permission determines the protected resource type

Both wrappers project the same payload. Their proof names differ from the
library contract's names. Release returns a replacement instance.

```c filename=type_of_mutex_payload.c
#include <pthread.h>
struct pair { pthread_mutex_t mu; unsigned value; };
void take(struct pair *p) { pthread_mutex_lock(&p->mu); }
void give(struct pair *p) { pthread_mutex_unlock(&p->mu); }
void reset(struct pair *p) {
    take(p);
    p->value = 0;
    give(p);
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "type_of_mutex_payload.c";
resource protected_value(p: struct pair*) {
    field value: uint32;
    owns p->value;
    fact p->value == value;
}
void take(struct pair *p) {
    owns permission: mutex_use(&p->mu, protected_value(p));
    produces hold: mutex_guard(&p->mu);
    produces contents: type_of(permission.payload);
} by {
    let { guard: g, state: contents } = step(pthread_mutex_lock, { access: permission });
    step();
    close();
}
void give(struct pair *p) {
    owns permission: mutex_use(&p->mu, protected_value(p));
    consumes hold: mutex_guard(&p->mu);
    consumes contents: type_of(permission.payload);
} by {
    step(pthread_mutex_unlock, { access: permission, guard: hold, state: contents });
    step();
    close();
}
void reset(struct pair *p) {
    owns u: mutex_use(&p->mu, protected_value(p));
} by {
    let { hold: g, contents: previous } = step(take, { permission: u });
    unfold(previous);
    step();
    let fresh = fold(protected_value(p), { value: p->value });
    step(give, { permission: u, hold: g, contents: fresh });
    step();
    close();
}
```

```expect
pass
```
