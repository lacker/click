# A later acquisition of the same initialized mutex requires its own guard

```c filename=type_of_stale_direct_guard.c
#include <pthread.h>
void f(pthread_mutex_t *p) {
    pthread_mutex_init(p, 0);
    pthread_mutex_lock(p);
    pthread_mutex_unlock(p);
    pthread_mutex_lock(p);
    pthread_mutex_unlock(p);
    pthread_mutex_destroy(p);
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "type_of_stale_direct_guard.c";
void f(pthread_mutex_t *p) {
    requires aligned(p, 8);
    owns *p;
} by {
    let { lifetime: live } = step(pthread_mutex_init);
    let { guard: first } = step(pthread_mutex_lock, { access: live });
    step(pthread_mutex_unlock, { access: live, guard: first });
    let { guard: second } = step(pthread_mutex_lock, { access: live });
    step(pthread_mutex_unlock, { access: live, guard: first });
    step(pthread_mutex_destroy, { lifetime: live });
    step();
    close();
}
```

```expect
fail: Requires owns mutex_guard(p)
```
