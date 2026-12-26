# A selected storage name must own the initialized object

Owning both ranges cannot make the wrong selection valid.

```c filename=named_storage_wrong.c
#include <pthread.h>
void use(pthread_mutex_t *p, pthread_mutex_t *q) {
    pthread_mutex_init(p, 0);
    pthread_mutex_destroy(p);
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "named_storage_wrong.c";

void use(pthread_mutex_t *p, pthread_mutex_t *q) {
    requires aligned(p, 8);
    owns left: *p;
    owns right: *q;
} by {
    let { lifetime: live } = step(pthread_mutex_init, { storage: right });
    step(pthread_mutex_destroy, { lifetime: live });
    step();
    close();
}
```

```expect
fail: selected storage does not own the mutex object
```
