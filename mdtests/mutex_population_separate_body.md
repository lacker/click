# Mutex protects memory; workers own separate contribution units

The C is copied unchanged from `design/concurrency-probes/mutex_counter.c`.
The ordinary protected resource owns memory directly. Each worker borrows one
contribution, which grants no protected memory, and reaches the counter only
through the mutex. Workers hold no population authority, so neither changes
the contribution total: the parent keeps the authority and spends each
returned contribution after the join that returns it, as the
[worker authority protocol](../docs/internals/worker-authority-protocol.md)
requires for lock-free shared populations. The proof checks totals on each
failure and success path.

This is a composition control, not the exact-two proof. There is no invariant
linking contribution consumption to the counter value.

```c filename=mutex_counter.c
#include <pthread.h>
#include <stddef.h>

struct mutex_counter {
    pthread_mutex_t mutex;
    unsigned int value;
};

void *increment_counter(void *argument) {
    struct mutex_counter *counter = argument;
    (void)pthread_mutex_lock(&counter->mutex);
    counter->value = counter->value + 1u;
    (void)pthread_mutex_unlock(&counter->mutex);
    return NULL;
}

int increment_twice(struct mutex_counter *counter) {
    pthread_t first;
    pthread_t second;

    counter->value = 0u;
    if (pthread_mutex_init(&counter->mutex, NULL) != 0) return 0;
    if (pthread_create(&first, NULL, increment_counter, counter) != 0) {
        (void)pthread_mutex_destroy(&counter->mutex);
        return 0;
    }
    if (pthread_create(&second, NULL, increment_counter, counter) != 0) {
        (void)pthread_join(first, NULL);
        (void)pthread_mutex_destroy(&counter->mutex);
        return 0;
    }

    (void)pthread_join(first, NULL);
    (void)pthread_join(second, NULL);
    (void)pthread_mutex_destroy(&counter->mutex);
    return 1;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "mutex_counter.c";

authorized resource contribution(counter: struct mutex_counter*) {}

resource counter_state(counter: struct mutex_counter*) {
    field value: uint32;
    owns counter->value;
    fact counter->value == value;
}

void* increment_counter(void* argument) {
    owns contribution(argument as (struct mutex_counter *));
    owns access: mutex_use(
        &(argument as (struct mutex_counter *))->mutex,
        counter_state(argument as (struct mutex_counter *))
    );
    ensures result == 0;
} by {
    step();
    step();
    let { guard: guard, state: state } = step(pthread_mutex_lock, { access: access });
    unfold(state);
    step();
    let restored = fold(counter_state(counter), { value: counter->value });
    step(pthread_mutex_unlock, {
        access: access, guard: guard, state: restored
    });
    step();
    close();
}

int32 increment_twice(struct mutex_counter* counter) {
    owns authority(contribution(counter));
    consumes 2 of contribution(counter);
    requires to_integer(count(contribution(counter))) == 2;
    owns counter->mutex;
    requires aligned(&counter->mutex, 8);
    owns counter->value;
    ensures result == 0 or result == 1;
} by {
    step();
    step();
    step();
    let state = fold(counter_state(counter), { value: counter->value });
    let { lifetime: lifetime } = step(pthread_mutex_init, { state: state });
    branch {
        true => {
            have to_integer(count(contribution(counter))) == 2;
            destroy(contribution(counter));
            destroy(contribution(counter));
            unfold(state);
            step();
            close();
        }
        false => {}
    }
    step();
    branch {
        true => {
            have to_integer(count(contribution(counter))) == 2;
            destroy(contribution(counter));
            destroy(contribution(counter));
            step(pthread_mutex_destroy, { lifetime: lifetime });
            unfold(state);
            step();
            close();
        }
        false => {}
    }
    step();
    branch {
        true => {
            step();
            destroy(contribution(counter));
            destroy(contribution(counter));
            have to_integer(count(contribution(counter))) == 0;
            step(pthread_mutex_destroy, { lifetime: lifetime });
            unfold(state);
            step();
            close();
        }
        false => {}
    }
    step();
    destroy(contribution(counter));
    have to_integer(count(contribution(counter))) == 1;
    step();
    destroy(contribution(counter));
    have to_integer(count(contribution(counter))) == 0;
    step(pthread_mutex_destroy, { lifetime: lifetime });
    unfold(state);
    step();
    close();
}
```

```expect
pass
```
