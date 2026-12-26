# Direct mutex calls move the protected instance under ordinary output names

A lifetime carries the protected type through a release with a replacement.
The second initialization uses the same storage with an empty assertion.

```c filename=type_of_lifecycle.c
#include <pthread.h>
struct slot { pthread_mutex_t lock; int contents; };
void reset(struct slot *p) {
    pthread_mutex_init(&p->lock, 0);
    pthread_mutex_lock(&p->lock);
    p->contents = 0;
    pthread_mutex_unlock(&p->lock);
    pthread_mutex_destroy(&p->lock);
    pthread_mutex_init(&p->lock, 0);
    pthread_mutex_lock(&p->lock);
    pthread_mutex_unlock(&p->lock);
    pthread_mutex_destroy(&p->lock);
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "type_of_lifecycle.c";

resource cell(p: struct slot*) {
    field value: int32;
    owns p->contents;
    fact p->contents == value;
}

void reset(struct slot *p) {
    requires aligned(&p->lock, 8);
    owns bytes: p->lock;
    consumes before: cell(p);
    produces after: type_of(before);
    ensures after.value == 0;
} by {
    let { lifetime: live } = step(pthread_mutex_init, { storage: bytes, state: before });
    let { guard: g, state: prior } = step(pthread_mutex_lock, { access: live });
    unfold(prior);
    step();
    let replacement = fold(cell(p), { value: 0 });
    step(pthread_mutex_unlock, { access: live, guard: g, state: replacement });
    let { storage: raw, state: after } = step(pthread_mutex_destroy, { lifetime: live });
    let { lifetime: live2 } = step(pthread_mutex_init, { storage: raw });
    let { guard: g2 } = step(pthread_mutex_lock, { access: live2 });
    step(pthread_mutex_unlock, { access: live2, guard: g2 });
    step(pthread_mutex_destroy, { lifetime: live2 });
    step();
    close();
}
```

```expect
pass
```
