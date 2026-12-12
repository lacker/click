# Independent populations can join in reverse order

```c filename=modeled_pthread_counted_reverse_join.c
#include <pthread.h>
#include <stddef.h>
void *worker(void *argument) { return NULL; }
int run(void *p, void *q) {
    pthread_t first;
    pthread_t second;
    if (pthread_create(&first, NULL, worker, p) != 0) return 0;
    if (pthread_create(&second, NULL, worker, q) != 0) {
        (void)pthread_join(first, NULL);
        return 0;
    }
    (void)pthread_join(second, NULL);
    (void)pthread_join(first, NULL);
    return 1;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "modeled_pthread_counted_reverse_join.c";
authorized resource ticket(p: void*) {}
void* worker(void* argument) {
    owns authority(ticket(argument));
    consumes ticket(argument);
} by { destroy(ticket(argument)); }
int32 run(void* p, void* q) {
    owns authority(ticket(p));
    owns authority(ticket(q));
    consumes ticket(p);
    consumes ticket(q);
    requires p != q;
    requires count(ticket(p)) == 1;
    requires count(ticket(q)) == 1;
    ensures result == 0 or result == 1;
} by {
    step();
    step();
    step();
    branch {
        true => {
            have count(ticket(p)) == 1;
            destroy(ticket(p));
            destroy(ticket(q));
            step(); close();
        }
        false => {}
    }
    step();
    branch {
        true => {
            step();
            have count(ticket(p)) == 0;
            have count(ticket(q)) == 1;
            destroy(ticket(q));
            step(); close();
        }
        false => {}
    }
    step();
    have count(ticket(q)) == 0;
    step();
    have count(ticket(p)) == 0;
    have count(ticket(q)) == 0;
    step(); close();
}
```

```expect
pass
```
