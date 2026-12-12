# A saved mutex guard does not name a later acquisition

Reflexive containment of the saved guard cannot prove containment of the
new acquisition at the same address.

```c filename=relock.c
#include <pthread.h>
struct mutex_cell { pthread_mutex_t mu; };

void relock(struct mutex_cell *cell) {
    pthread_mutex_init(&cell->mu, 0);
    pthread_mutex_lock(&cell->mu);
    pthread_mutex_unlock(&cell->mu);
    pthread_mutex_lock(&cell->mu);
    pthread_mutex_unlock(&cell->mu);
    pthread_mutex_destroy(&cell->mu);
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
import click::separation;
verifying "relock.c";

void relock(struct mutex_cell *cell) {
    owns cell->mu;
    requires aligned(&cell->mu, 8);
} by {
    let { lifetime: mutex_lifetime } = step(pthread_mutex_init);
    step();
    let first_acquisition = region(2).entry;
    step();
    step();
    have contains(at(first_acquisition, mutex_guard(&cell->mu)),
                  mutex_guard(&cell->mu)) by {
        apply(separation::contains_refl(at(first_acquisition, mutex_guard(&cell->mu))));
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: could not establish `contains(at(statement(2).entry, mutex_guard
```
