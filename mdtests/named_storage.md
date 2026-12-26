# A named memory segment supplies storage at initialization and returns at destruction

A second initialization can consume the storage that destruction returned.

```c filename=named_storage.c
#include <pthread.h>
void cycle(pthread_mutex_t *p) {
    pthread_mutex_init(p, 0);
    pthread_mutex_destroy(p);
    pthread_mutex_init(p, 0);
    pthread_mutex_destroy(p);
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "named_storage.c";

void cycle(pthread_mutex_t *p) {
    requires aligned(p, 8);
    owns bytes: *p;
} by {
    let { lifetime: live } = step(pthread_mutex_init, { storage: bytes });
    let { storage: released } = step(pthread_mutex_destroy, { lifetime: live });
    let { lifetime: second } = step(pthread_mutex_init, { storage: released });
    step(pthread_mutex_destroy, { lifetime: second });
    step();
    close();
}
```

```expect
pass
```
