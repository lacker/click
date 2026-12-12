# Join cannot retain the count from before worker consumption

```c filename=modeled_pthread_counted_join_stale.c
#include <pthread.h>
#include <stddef.h>
void *worker(void *argument) { return NULL; }
int run(void *p) {
    pthread_t handle;
    if (pthread_create(&handle, NULL, worker, p) != 0) return 0;
    (void)pthread_join(handle, NULL);
    return 1;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "modeled_pthread_counted_join_stale.c";
authorized resource ticket(p: void*) {}
void* worker(void* argument) {
    owns authority(ticket(argument));
    consumes ticket(argument);
} by { destroy(ticket(argument)); }
int32 run(void* p) {
    owns authority(ticket(p));
    consumes ticket(p);
    requires count(ticket(p)) == 1;
    ensures result == 0 or result == 1;
} by {
    step();
    step();
    branch { true => { destroy(ticket(p)); step(); close(); } false => {} }
    step();
    have count(ticket(p)) == 1;
    step();
    close();
}
```

```expect
fail: could not establish `to_integer(count(ticket(p))) == 1`
```
