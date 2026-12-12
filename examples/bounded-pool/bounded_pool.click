import click::integer;

authorized resource pool_slot(pool: struct pool*) {}
authorized resource pool_object(pool: struct pool*, object: struct object*) { owns *object; }
resource pool_storage(pool: struct pool*) {
    owns *pool;
    owns authority(pool_slot(pool));
    owns authority(pool_object(pool, _));
}
resource pool_control(pool: struct pool*) {
    owns *pool;
    owns authority(pool_slot(pool));
    owns authority(pool_object(pool, _));
    fact 0 <= pool->checked_out;
    fact pool->checked_out == count(pool_object(pool, _));
    fact pool->capacity == pool->checked_out + count(pool_slot(pool));
}
predicate valid_pool(pool: struct pool*, objects: int32, slots: int32) {
    0 <= pool->checked_out and
    pool->checked_out == objects and
    pool->capacity == pool->checked_out + slots
}
verifying "pool_init.c";
verifying "pool_destroy.c";
verifying "pool_zero_pipeline.c";
verifying "pool_checkout.c";
verifying "pool_return.c";
verifying "pool_transfer.c";
verifying "pool_transfer_pipeline.c";
verifying "pool_pipeline.c";
verifying "pool_grow.c";
verifying "pool_shrink.c";
verifying "pool_resize_pipeline.c";
void pool_init(struct pool* pool, int32 capacity) {
    consumes pool_storage(pool);
    requires 0 <= capacity;
    requires count(pool_slot(pool)) == 0;
    requires count(pool_object(pool, _)) == 0;
    produces pool_control(pool);
    produces capacity of pool_slot(pool);
    ensures defined(pool->capacity);
    ensures defined(pool->checked_out);
    ensures pool->capacity == capacity;
    ensures pool->checked_out == 0;
    ensures count(pool_object(pool, _)) == 0;
    ensures valid_pool(pool, count(pool_object(pool, _)), count(pool_slot(pool)));
} by {
    unfold(pool_storage(pool));
    step(); step();
    create(capacity of pool_slot(pool));
    fold(pool_control(pool));
    step_until(function.exit);
    reveal(valid_pool(pool, count(pool_object(pool, _)), count(pool_slot(pool))));
}
void pool_destroy(struct pool* pool) {
    consumes pool_control(pool);
    consumes pool->capacity of pool_slot(pool);
    requires pool->checked_out == 0;
    produces *pool;
    ensures pool->checked_out == 0;
    ensures pool->capacity == 0;
    ensures count(pool_slot(pool)) == 0;
    ensures count(pool_object(pool, _)) == 0;
    ensures valid_pool(pool, count(pool_object(pool, _)), count(pool_slot(pool)));
} by {
    unfold(pool_control(pool));
    destroy(pool->capacity of pool_slot(pool));
    have count(pool_slot(pool)) == 0;
    step();
    destroy(authority(pool_slot(pool)));
    destroy(authority(pool_object(pool, _)));
    step_until(function.exit);
    reveal(valid_pool(pool, count(pool_object(pool, _)), count(pool_slot(pool))));
}
void pool_zero_pipeline(struct pool* pool) {
    consumes pool_storage(pool);
    requires count(pool_slot(pool)) == 0;
    requires count(pool_object(pool, _)) == 0;
    produces *pool;
    ensures pool->checked_out == 0;
    ensures pool->capacity == 0;
    ensures count(pool_slot(pool)) == 0;
    ensures count(pool_object(pool, _)) == 0;
    ensures valid_pool(pool, count(pool_object(pool, _)), count(pool_slot(pool)));
} by {
    step();
    unfold(pool_control(pool));
    fold(pool_control(pool));
    step();
    step_until(function.exit);
    reveal(valid_pool(pool, count(pool_object(pool, _)), count(pool_slot(pool))));
}

void pool_checkout(struct pool* pool, struct object* object) {
    owns pool_control(pool);
    consumes pool_slot(pool);
    consumes *object;
    produces pool_object(pool, object);
    ensures count(pool_slot(pool)) == old(count(pool_slot(pool))) - 1;
    ensures count(pool_object(pool, _)) == old(count(pool_object(pool, _))) + 1;
    ensures pool->checked_out == old(pool->checked_out) + 1;
    ensures pool->capacity == old(pool->capacity);
    ensures valid_pool(pool, count(pool_object(pool, _)), count(pool_slot(pool)));
    ensures object->value == old(object->value);
} by {
    with(pool_control(pool)) {
        have defined(count(pool_object(pool, _)) + 1);
        have defined(pool->checked_out + 1);
        destroy(pool_slot(pool));
        have separate(memory(pool->checked_out), memory(object->value)) by { close(); }
        step();
        have separate(statement(0).footprint, memory(object->value)) by {
            deduce(separate(memory(pool->checked_out), memory(object->value)));
        }
        have object->value == at(statement(0).entry, object->value) by {
            preserve(memory(object->value), statement(0));
        }
        create(pool_object(pool, object));
        have pool->capacity == pool->checked_out + count(pool_slot(pool));
    }
    step_until(function.exit);
    reveal(valid_pool(pool, count(pool_object(pool, _)), count(pool_slot(pool))));
}

void pool_return(struct pool* pool, struct object* object) {
    owns pool_control(pool);
    requires count(pool_object(pool, object)) == 1;
    consumes pool_object(pool, object);
    produces *object;
    produces pool_slot(pool);
    ensures count(pool_slot(pool)) == old(count(pool_slot(pool))) + 1;
    ensures count(pool_object(pool, _)) == old(count(pool_object(pool, _))) - 1;
    ensures pool->checked_out == old(pool->checked_out) - 1;
    ensures pool->capacity == old(pool->capacity);
    ensures defined(pool->checked_out + count(pool_slot(pool)));
    ensures pool->capacity == pool->checked_out + count(pool_slot(pool));
    ensures valid_pool(pool, count(pool_object(pool, _)), count(pool_slot(pool)));
    ensures object->value == old(object->value);
} by {
    with(pool_control(pool)) {
        have defined(count(pool_slot(pool)) + 1);
        destroy(pool_object(pool, object));
        have separate(memory(pool->checked_out), memory(object->value)) by { close(); }
        step();
        have separate(statement(0).footprint, memory(object->value)) by {
            deduce(separate(memory(pool->checked_out), memory(object->value)));
        }
        have object->value == at(statement(0).entry, object->value) by {
            preserve(memory(object->value), statement(0));
        }
        create(pool_slot(pool));
        have pool->capacity == pool->checked_out + count(pool_slot(pool));
    }
    step_until(function.exit);
    reveal(valid_pool(pool, count(pool_object(pool, _)), count(pool_slot(pool))));
}

void pool_pipeline(struct pool* pool, struct object* first, struct object* second) {
    consumes pool_storage(pool);
    requires count(pool_slot(pool)) == 0;
    requires count(pool_object(pool, _)) == 0;
    owns *first;
    owns *second;
    produces *pool;
    ensures pool->checked_out == 0;
    ensures pool->capacity == 0;
    ensures count(pool_slot(pool)) == 0;
    ensures count(pool_object(pool, _)) == 0;
    ensures first->value == 11;
    ensures second->value == 22;
    ensures valid_pool(pool, count(pool_object(pool, _)), count(pool_slot(pool)));
} by {
    with(pool_storage(pool)) {
        have separate(memory(*pool), memory(first->value)) by { close(); }
        have separate(memory(*pool), memory(second->value)) by { close(); }
    }
    step();
    have separate(pool_control(pool), memory(first->value)) by { close(); }
    have separate(pool_slot(pool), memory(first->value)) by { close(); }
    have separate(pool_control(pool), memory(second->value)) by { close(); }
    have separate(pool_slot(pool), memory(second->value)) by { close(); }
    have defined(count(pool_object(pool, _)) + 1);
    step();
    have defined(count(pool_object(pool, _)) + 1);
    step();
    with(pool_object(pool, first)) {
        have separate(pool_object(pool, second), memory(first->value)) by { close(); }
        step();
        have first->value == 11;
    }
    with(pool_object(pool, second)) {
        have separate(memory(second->value), memory(first->value)) by { close(); }
        step();
        have separate(statement(4).footprint, memory(first->value)) by {
            deduce(separate(memory(second->value), memory(first->value)));
        }
        have first->value == at(statement(4).entry, first->value) by {
            preserve(memory(first->value), statement(4));
        }
        have first->value == 11 by {
            rewrite(first->value, at(statement(4).entry, first->value));
            close();
        }
        have second->value == 22;
    }
    step();
    have separate(statement(5).footprint, memory(first->value)) by {
        deduce(
            separate(memory(*pool), memory(first->value)),
            separate(memory(second->value), memory(first->value)),
            separate(pool_control(pool), memory(first->value)),
            separate(pool_object(pool, second), memory(first->value)),
            separate(pool_slot(pool), memory(first->value))
        );
    }
    have first->value == at(statement(5).entry, first->value) by {
        preserve(memory(first->value), statement(5));
    }
    have first->value == 11 by {
        rewrite(first->value, at(statement(5).entry, first->value));
        close();
    }
    have second->value == 22;
    have separate(pool_object(pool, first), memory(second->value)) by { close(); }
    step();
    have separate(statement(6).footprint, memory(second->value)) by {
        deduce(
            separate(memory(*pool), memory(second->value)),
            separate(memory(second->value), memory(first->value)),
            separate(pool_control(pool), memory(second->value)),
            separate(pool_object(pool, first), memory(second->value)),
            separate(pool_slot(pool), memory(second->value))
        );
    }
    have first->value == 11;
    have second->value == at(statement(6).entry, second->value) by {
        preserve(memory(second->value), statement(6));
    }
    have second->value == 22 by {
        rewrite(second->value, at(statement(6).entry, second->value));
        close();
    }
    unfold(pool_control(pool));
    have count(pool_object(pool, _)) == 0 by {
        rewrite(old(count(pool_object(pool, _))), 0);
        close();
    }
    have count(pool_slot(pool)) == 2 by {
        rewrite(old(count(pool_slot(pool))), 0);
        close();
    }
    have pool->checked_out == 0 by {
        rewrite(pool->checked_out, count(pool_object(pool, _)));
        rewrite(count(pool_object(pool, _)), 0);
        close();
    }
    have pool->capacity == 2 by {
        rewrite(pool->capacity, pool->checked_out + count(pool_slot(pool)));
        rewrite(pool->checked_out, 0);
        rewrite(count(pool_slot(pool)), 2);
        close();
    }
    fold(pool_control(pool));
    step();
    have separate(statement(7).footprint, memory(first->value)) by {
        deduce(
            separate(memory(*pool), memory(first->value)),
            separate(pool_control(pool), memory(first->value)),
            separate(pool_slot(pool), memory(first->value))
        );
    }
    have first->value == at(statement(7).entry, first->value) by {
        preserve(memory(first->value), statement(7));
    }
    have first->value == 11 by {
        rewrite(first->value, at(statement(7).entry, first->value));
        close();
    }
    have separate(statement(7).footprint, memory(second->value)) by {
        deduce(
            separate(memory(*pool), memory(second->value)),
            separate(pool_control(pool), memory(second->value)),
            separate(pool_slot(pool), memory(second->value))
        );
    }
    have second->value == at(statement(7).entry, second->value) by {
        preserve(memory(second->value), statement(7));
    }
    have second->value == 22 by {
        rewrite(second->value, at(statement(7).entry, second->value));
        close();
    }
    step_until(function.exit);
    reveal(valid_pool(pool, count(pool_object(pool, _)), count(pool_slot(pool))));
}

void pool_shrink(struct pool* pool, int32 amount) {
    owns pool_control(pool);
    consumes amount of pool_slot(pool);
    requires 0 <= amount;
    requires amount <= count(pool_slot(pool));
    requires defined(pool->capacity - amount);
    ensures pool->capacity == old(pool->capacity) - amount;
    ensures pool->checked_out == old(pool->checked_out);
    ensures count(pool_slot(pool)) == old(count(pool_slot(pool))) - amount;
    ensures count(pool_object(pool, _)) == old(count(pool_object(pool, _)));
    ensures valid_pool(pool, count(pool_object(pool, _)), count(pool_slot(pool)));
} by {
    with(pool_control(pool)) {
        destroy(amount of pool_slot(pool));
        step();
        have defined(old(count(pool_slot(pool))) - amount);
        have to_integer(count(pool_slot(pool))) == to_integer(old(count(pool_slot(pool)))) - to_integer(amount) by {
            apply(integer::int32_subtract_to_integer(old(count(pool_slot(pool))), amount));
        }
        have pool->capacity == pool->checked_out + count(pool_slot(pool));
    }
    step_until(function.exit);
    reveal(valid_pool(pool, count(pool_object(pool, _)), count(pool_slot(pool))));
}

void pool_resize_pipeline(struct pool* pool) {
    consumes pool_storage(pool);
    requires count(pool_slot(pool)) == 0;
    requires count(pool_object(pool, _)) == 0;
    produces *pool;
    ensures pool->checked_out == 0;
    ensures pool->capacity == 0;
    ensures count(pool_slot(pool)) == 0;
    ensures count(pool_object(pool, _)) == 0;
    ensures valid_pool(pool, count(pool_object(pool, _)), count(pool_slot(pool)));
} by {
    step();
    step();
    unfold(pool_control(pool));
    fold(pool_control(pool));
    step();
    step_until(function.exit);
    reveal(valid_pool(pool, count(pool_object(pool, _)), count(pool_slot(pool))));
}

void pool_grow(struct pool* pool, int32 amount) {
    owns pool_control(pool);
    requires 0 <= amount;
    requires pool->capacity + amount <= 2147483647;
    produces amount of pool_slot(pool);
    ensures pool->capacity == old(pool->capacity) + amount;
    ensures pool->checked_out == old(pool->checked_out);
    ensures count(pool_slot(pool)) == old(count(pool_slot(pool))) + amount;
    ensures count(pool_object(pool, _)) == old(count(pool_object(pool, _)));
    ensures valid_pool(pool, count(pool_object(pool, _)), count(pool_slot(pool)));
} by {
    with(pool_control(pool)) {
        have defined(count(pool_slot(pool)) + amount);
        have defined(pool->capacity) by { close(); }
        have defined(pool->capacity + amount);
        step();
        create(amount of pool_slot(pool));
        have pool->capacity == pool->checked_out + count(pool_slot(pool));
    }
    step_until(function.exit);
    reveal(valid_pool(pool, count(pool_object(pool, _)), count(pool_slot(pool))));
}

void pool_transfer(struct pool* source, struct pool* destination, struct object* object) {
    requires source != destination;
    owns pool_control(source);
    owns pool_control(destination);
    requires count(pool_object(source, object)) == 1;
    requires count(pool_object(destination, object)) == 0;
    consumes pool_object(source, object);
    consumes pool_slot(destination);
    produces pool_object(destination, object);
    produces pool_slot(source);
    ensures count(pool_object(source, _)) == old(count(pool_object(source, _))) - 1;
    ensures count(pool_object(destination, _)) == old(count(pool_object(destination, _))) + 1;
    ensures count(pool_slot(source)) == old(count(pool_slot(source))) + 1;
    ensures count(pool_slot(destination)) == old(count(pool_slot(destination))) - 1;
    ensures source->checked_out == old(source->checked_out) - 1;
    ensures destination->checked_out == old(destination->checked_out) + 1;
    ensures source->capacity == old(source->capacity);
    ensures destination->capacity == old(destination->capacity);
    ensures object->value == old(object->value);
    ensures valid_pool(source, count(pool_object(source, _)), count(pool_slot(source)));
    ensures valid_pool(destination, count(pool_object(destination, _)), count(pool_slot(destination)));
} by {
    with(pool_control(source)) {
        with(pool_control(destination)) {
            have defined(count(pool_slot(source)) + 1);
            have defined(count(pool_object(destination, _)) + 1);
            have defined(destination->checked_out + 1);
            destroy(pool_object(source, object));
            destroy(pool_slot(destination));
            have separate(memory(source->checked_out), memory(destination->checked_out));
            have separate(memory(source->checked_out), memory(destination->capacity));
            have separate(memory(source->checked_out), memory(object->value)) by { close(); }
            have separate(memory(destination->checked_out), memory(object->value)) by { close(); }
            step();
            have separate(statement(0).footprint, memory(destination->checked_out)) by {
                deduce(separate(memory(source->checked_out), memory(destination->checked_out)));
            }
            have destination->checked_out == at(statement(0).entry, destination->checked_out) by {
                preserve(memory(destination->checked_out), statement(0));
            }
            have separate(statement(0).footprint, memory(destination->capacity)) by {
                deduce(separate(memory(source->checked_out), memory(destination->capacity)));
            }
            have destination->capacity == at(statement(0).entry, destination->capacity) by {
                preserve(memory(destination->capacity), statement(0));
            }
            have separate(statement(0).footprint, memory(object->value)) by {
                deduce(separate(memory(source->checked_out), memory(object->value)));
            }
            have object->value == at(statement(0).entry, object->value) by {
                preserve(memory(object->value), statement(0));
            }
            have separate(memory(destination->checked_out), memory(destination->capacity));
            step();
            have separate(statement(1).footprint, memory(destination->capacity)) by {
                deduce(separate(memory(destination->checked_out), memory(destination->capacity)));
            }
            have destination->capacity == at(statement(1).entry, destination->capacity) by {
                preserve(memory(destination->capacity), statement(1));
            }
            have destination->capacity == at(statement(0).entry, destination->capacity) by {
                close();
            }
            have separate(statement(1).footprint, memory(object->value)) by {
                deduce(separate(memory(destination->checked_out), memory(object->value)));
            }
            have object->value == at(statement(1).entry, object->value) by {
                preserve(memory(object->value), statement(1));
            }
            have object->value == old(object->value) by { close(); }
            create(pool_object(destination, object));
            create(pool_slot(source));
            have destination->capacity
                == destination->checked_out + count(pool_slot(destination));
        }
        have source->capacity == source->checked_out + count(pool_slot(source));
    }
    step_until(function.exit);
    reveal(valid_pool(destination, count(pool_object(destination, _)), count(pool_slot(destination))));
}

void pool_transfer_pipeline(struct pool* source, struct pool* destination, struct object* object) {
    requires source != destination;
    consumes pool_storage(source);
    consumes pool_storage(destination);
    consumes *object;
    requires count(pool_slot(source)) == 0;
    requires count(pool_slot(destination)) == 0;
    requires count(pool_object(source, _)) == 0;
    requires count(pool_object(destination, _)) == 0;
    produces pool_control(source);
    produces pool_control(destination);
    produces pool_object(destination, object);
    produces pool_slot(source);
    ensures valid_pool(source, count(pool_object(source, _)), count(pool_slot(source)));
    ensures valid_pool(destination, count(pool_object(destination, _)), count(pool_slot(destination)));
    ensures source->checked_out == 0;
    ensures source->capacity == 1;
    ensures destination->checked_out == 1;
    ensures destination->capacity == 1;
    ensures count(pool_object(source, _)) == 0;
    ensures count(pool_object(destination, _)) == 1;
    ensures count(pool_slot(source)) == 1;
    ensures count(pool_slot(destination)) == 0;
    ensures object->value == old(object->value);
} by {
    with(pool_storage(source)) {
        with(pool_storage(destination)) {
        }
    }
    step();
    with(pool_control(source)) { step(); }
    have defined(count(pool_object(source, _)) + 1);
    with(pool_control(destination)) { step(); }
    have defined(count(pool_object(destination, _)) + 1);
    apply(population_member_count_zero(count(pool_object(destination, object))));
    step();
    step_until(function.exit);
    reveal(valid_pool(destination, count(pool_object(destination, _)), count(pool_slot(destination))));
}
