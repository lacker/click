# A replacement must satisfy the selected payload's captured arguments

Both instances have the same resource declaration. Even a fresh acquisition
cannot exchange cells at distinct addresses.

```c filename=wrong_argument.c
#include <pthread.h>
void restore(pthread_mutex_t *m, int *p, int *q) {
    pthread_mutex_init(m, 0);
    pthread_mutex_lock(m);
    pthread_mutex_unlock(m);
    pthread_mutex_destroy(m);
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "wrong_argument.c";

resource cell(p: int32*) {
    field n: int32;
    owns *p;
    fact *p == n;
}

void restore(pthread_mutex_t *m, int32* p, int32* q) {
    requires aligned(m, 8);
    requires p != q;
    owns *m;
    consumes first: cell(p);
    consumes second: cell(q);
} by {
    let { lifetime: live } = step(pthread_mutex_init, { state: first });
    let { guard: g, state: held } = step(pthread_mutex_lock, { access: live });
    step(pthread_mutex_unlock, { access: live, guard: g, state: second });
}
```

```expect
fail: Requires owns cell(p); the selected state is owns cell(q)
```
