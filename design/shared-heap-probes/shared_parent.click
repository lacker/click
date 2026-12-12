import click::integer;

spec enum ParentLink {
    Empty,
    Linked(struct child*),
}

resource parent(p: struct parent*) {
    field link: ParentLink;
    match link {
        ParentLink::Empty => {
            owns p->kid;
            fact defined(p->kid);
            fact p->kid == 0;
        },
        ParentLink::Linked(kid) => {
            owns p->kid;
            fact defined(p->kid);
            fact p->kid == kid;
            fact kid != 0;
        },
    }
}

authorized resource child_ref(obj: struct child*) {}

resource child_storage(obj: struct child*) {
    owns allocation(obj, sizeof(struct child));
    owns *obj;
    owns authority(child_ref(obj));
}

resource child_control(obj: struct child*) {
    owns allocation(obj, sizeof(struct child));
    owns *obj;
    owns authority(child_ref(obj));
    fact defined(obj->refs);
    fact defined(obj->payload);
    fact to_integer(obj->refs) == to_integer(count(child_ref(obj)));
}

verifying "shared_parent.c";

void child_init(struct child* obj, int32 payload) {
    requires to_integer(count(child_ref(obj))) == 0;
    owns child_storage(obj);
    produces child_ref(obj);
    ensures obj->refs == 1;
    ensures defined(obj->refs);
    ensures defined(obj->payload);
    ensures obj->payload == payload;
} by {
    unfold(child_storage(obj));
    step();
    step();
    create(child_ref(obj));
    fold(child_storage(obj));
}

void child_retain(struct child* obj) {
    requires to_integer(count(child_ref(obj))) < 2147483647;
    owns child_control(obj);
    owns child_ref(obj);
    produces child_ref(obj);
    ensures obj->payload == old(obj->payload);
} by {
    unfold(child_control(obj));
    step();
    create(child_ref(obj));
    fold(child_control(obj));
}

void child_release(struct child* obj) {
    requires 1 <= obj->refs;
    consumes child_control(obj);
    consumes child_ref(obj);
    if old(obj->refs) > 1 {
        produces child_control(obj);
    }
    ensures to_integer(count(child_ref(obj))) == to_integer(old(count(child_ref(obj))) - 1);
    ensures old(obj->refs) > 1 implies obj->refs == old(obj->refs) - 1;
    ensures to_integer(old(count(child_ref(obj)))) > 1 implies obj->payload == old(obj->payload);
} by {
    unfold(child_control(obj));
    if obj->refs == 1 {
        destroy(child_ref(obj));
        destroy(authority(child_ref(obj)));
        step_until(function.exit);
        close();
    } else {
        destroy(child_ref(obj));
        have 1 < obj->refs by {
            deduce(1 <= obj->refs, obj->refs != 1);
        }
        have to_integer(obj->refs - 1) >= 1;
        step();
        step();
        fold(child_control(obj));
        step_until(function.exit);
        close();
    }
}

void parent_attach(struct parent* p, struct child* kid) {
    requires to_integer(count(child_ref(kid))) < 2147483647;
    requires kid != 0;
    requires separate(memory(p->kid), memory(kid->payload));
    consumes uninitialized(p->kid);
    owns child_control(kid);
    owns child_ref(kid);
    produces child_ref(kid);
    produces link: parent(p);
    ensures link.link == ParentLink::Linked(kid);
    ensures p->kid == kid;
    ensures kid->payload == old(kid->payload);
} by {
    step();
    let linked = statement(0).exit;
    have separate(statement(0).footprint, memory(kid->payload)) by close();
    have kid->payload == old(kid->payload) by {
        preserve(memory(kid->payload), statement(0));
    }
    step();
    have kid->payload == old(kid->payload) by {
        rewrite(kid->payload, at(linked, kid->payload));
        close();
    }
    step_until(function.exit);
    let link = fold(parent(p), { link: ParentLink::Linked(kid) });
    close();
}

int32 parent_read_payload(struct parent* p) {
    owns link: parent(p);
    requires link.link != ParentLink::Empty;
    owns child_control(p->kid);
    owns child_ref(p->kid);
    ensures result == p->kid->payload;
    ensures result == old(p->kid->payload);
    ensures p->kid == old(p->kid);
    ensures link.link == old(link.link);
    ensures link.link == ParentLink::Linked(old(p->kid));
} by {
    match link.link {
        ParentLink::Empty => {
            close();
        },
        ParentLink::Linked(entry_child) => {
            unfold(link);
            have old(p->kid) == entry_child;
            with(child_control(p->kid)) { step_until(function.exit); }
            let link = fold(parent(p), { link: ParentLink::Linked(entry_child) });
            close();
        },
    }
}

void parent_detach(struct parent* p) {
    consumes link: parent(p);
    requires link.link != ParentLink::Empty;
    requires 1 <= p->kid->refs;
    consumes child_control(p->kid);
    consumes child_ref(p->kid);
    if old(p->kid->refs) > 1 {
        produces child_control(old(p->kid));
    }
    produces p->kid;
    ensures old(p->kid->refs) > 1 implies old(p->kid)->payload == old(p->kid->payload);
} by {
    match link.link {
        ParentLink::Empty => {
            close();
        },
        ParentLink::Linked(entry_child) => {
            unfold(link);
            have old(p->kid) == entry_child;
            have to_integer(old(p->kid->refs)) == to_integer(old(count(child_ref(p->kid))));
            have old(exact(p->kid->refs)) == old(p->kid->refs) by { close(); }
            step();
            have entry_child->refs == old(p->kid->refs);
            if entry_child->refs > 1 {
                have to_integer(old(count(child_ref(p->kid)))) > 1;
                step_until(statement(2).entry);
                have kid == old(p->kid) by { close(); }
                with(child_control(kid)) {
                    have kid->payload == old(p->kid->payload) by { close(); }
                    have separate(memory(p->kid), memory(*kid)) by { close(); }
                    have contains(memory(*kid), memory(kid->payload)) by { close(); }
                    apply(click::separation::contains_refl(memory(p->kid)));
                    apply(click::separation::separate_restrict(memory(p->kid), memory(*kid),
                        memory(p->kid), memory(kid->payload)));
                    let before_clear = statement(2).entry;
                    step();
                    have separate(statement(2).footprint, memory(kid->payload)) by {
                        deduce(at(before_clear, separate(memory(p->kid), memory(kid->payload))));
                    }
                    have kid->payload == at(before_clear, kid->payload) by {
                        preserve(memory(kid->payload), statement(2));
                    }
                    have kid->payload == old(p->kid->payload) by {
                        rewrite(kid->payload, at(before_clear, kid->payload));
                        close();
                    }
                }
                have old(p->kid)->payload == old(p->kid->payload) by { rewrite(old(p->kid), kid); close(); }
                step_until(function.exit);
                close();
            } else {
                have to_integer(old(count(child_ref(p->kid)))) == to_integer(entry_child->refs);
                have to_integer(old(count(child_ref(p->kid)))) <= 1 by {
                    rewrite(to_integer(old(count(child_ref(p->kid)))), to_integer(entry_child->refs));
                    close();
                }
                step_until(function.exit);
                have to_integer(old(count(child_ref(p->kid)))) > 1 implies old(p->kid)->payload == old(p->kid->payload) by {
                    intro() {
                        close();
                    }
                }
                close();
            }
        },
    }
}

int32 run_first_destroyed(int32 payload) {
    ensures result == -1 or result == payload;
} by {
    step();
    step();
    branch { true => { step(); close(); } false => {} }
    create(authority(child_ref(kid)));
    fold(child_storage(kid));
    step();
    unfold(child_storage(kid));
    fold(child_control(kid));
    step();
    step();
    branch { true => { step(); step(); close(); } false => {} }
    step();
    step();
    branch { true => { step(); step(); step(); close(); } false => {} }
    let { link: first_link } = step(parent_attach);
    let { link: second_link } = step(parent_attach);
    let before_release = statement(9).entry;
    have kid->refs > 1 by { close(); }
    step(child_release);
    have at(before_release, kid->refs) > 1 by { close(); }
    apply(at(before_release, kid->refs) > 1 implies kid->refs == at(before_release, kid->refs) - 1);
    have first->kid == kid by { close(); }
    have first->kid->refs == kid->refs by { rewrite(first->kid, kid); close(); }
    have kid->refs == 2 by {
        rewrite(kid->refs, at(before_release, kid->refs) - 1);
        rewrite(at(before_release, kid->refs), 3);
        close();
    }
    have first->kid->refs == 2 by { close(); }
    have first->kid->refs > 1 by { rewrite(first->kid->refs, 2); close(); }
    have kid->payload == payload;
    have first->kid->payload == payload by { rewrite(first->kid, kid); close(); }
    let detaching = statement(10).entry;
    step(parent_detach, { link: first_link });
    have at(detaching, first->kid) == kid by close();
    have at(detaching, first->kid->refs) > 1 by { close(); }
    have at(detaching, first->kid)->payload == at(detaching, first->kid->payload) by {
        apply(at(detaching, first->kid->refs) > 1 implies
            at(detaching, first->kid)->payload == at(detaching, first->kid->payload));
    }
    have at(detaching, first->kid->payload) == payload by close();
    have at(detaching, first->kid)->payload == payload by {
        deduce(
            at(detaching, first->kid)->payload == at(detaching, first->kid->payload),
            at(detaching, first->kid->payload) == payload
        );
    }
    have kid->payload == payload by {
        have kid == at(detaching, first->kid) by { deduce(at(detaching, first->kid) == kid); }
        rewrite(kid, at(detaching, first->kid));
        close();
    }
    step();
    have second->kid == kid;
    have second->kid->payload == payload by { rewrite(second->kid, kid); close(); }
    let reading = statement(11).call(0).entry;
    let { result: observed } = step(parent_read_payload, { link: second_link });
    have observed == at(reading, second->kid->payload) by { close(); }
    have at(reading, second->kid->payload) == payload by { close(); }
    have observed == payload by { close(); }
    let after_read = statement(11).call(0).exit;
    step();
    have second->kid == kid by { close(); }
    have at(after_read, separate(memory(out), memory(kid->refs))) by { close(); }
    have separate(statement(11).assignment(out, 0).footprint, memory(kid->refs)) by {
        deduce(at(after_read, separate(memory(out), memory(kid->refs))));
    }
    have separate(statement(11).assignment(out, 0).footprint, memory(second->kid->refs)) by {
        rewrite(second->kid, kid);
        close();
    }
    have exact(second->kid->refs) == at(after_read, exact(second->kid->refs)) by {
        preserve(memory(second->kid->refs), statement(11).assignment(out, 0));
    }
    have out == observed by { close(); }
    have out == payload by { close(); }
    with(child_control(kid)) {
        have to_integer(count(child_ref(kid))) == 1 by { close(); }
        have to_integer(kid->refs) == 1 by {
            rewrite(to_integer(kid->refs), to_integer(count(child_ref(kid))));
            close();
        }
        have second->kid->refs == 1 by { rewrite(second->kid, kid); close(); }
        have second->kid->refs <= 1 by {
            rewrite(second->kid->refs, 1);
            close();
        }
    }
    step(parent_detach, { link: second_link });
    step();
    step();
    step();
    close();
}

int32 run_second_destroyed(int32 payload) {
    ensures result == -1 or result == payload;
} by {
    step();
    step();
    branch { true => { step(); close(); } false => {} }
    create(authority(child_ref(kid)));
    fold(child_storage(kid));
    step();
    unfold(child_storage(kid));
    fold(child_control(kid));
    step();
    step();
    branch { true => { step(); step(); close(); } false => {} }
    step();
    step();
    branch { true => { step(); step(); step(); close(); } false => {} }
    let { link: first_link } = step(parent_attach);
    let { link: second_link } = step(parent_attach);
    let before_release = statement(9).entry;
    have kid->refs > 1 by { close(); }
    step(child_release);
    have at(before_release, kid->refs) > 1 by { close(); }
    apply(at(before_release, kid->refs) > 1 implies kid->refs == at(before_release, kid->refs) - 1);
    have second->kid == kid by { close(); }
    have second->kid->refs == kid->refs by { rewrite(second->kid, kid); close(); }
    have kid->refs == 2 by {
        rewrite(kid->refs, at(before_release, kid->refs) - 1);
        rewrite(at(before_release, kid->refs), 3);
        close();
    }
    have second->kid->refs == 2 by { close(); }
    have second->kid->refs > 1 by { rewrite(second->kid->refs, 2); close(); }
    have kid->payload == payload;
    have second->kid->payload == payload by { rewrite(second->kid, kid); close(); }
    let detaching = statement(10).entry;
    step(parent_detach, { link: second_link });
    have at(detaching, second->kid) == kid by close();
    have at(detaching, second->kid->refs) > 1 by { close(); }
    have at(detaching, second->kid)->payload == at(detaching, second->kid->payload) by {
        apply(at(detaching, second->kid->refs) > 1 implies
            at(detaching, second->kid)->payload == at(detaching, second->kid->payload));
    }
    have at(detaching, second->kid->payload) == payload by close();
    have at(detaching, second->kid)->payload == payload by {
        deduce(
            at(detaching, second->kid)->payload == at(detaching, second->kid->payload),
            at(detaching, second->kid->payload) == payload
        );
    }
    have kid->payload == payload by {
        have kid == at(detaching, second->kid) by { deduce(at(detaching, second->kid) == kid); }
        rewrite(kid, at(detaching, second->kid));
        close();
    }
    step();
    have first->kid == kid;
    have first->kid->payload == payload by { rewrite(first->kid, kid); close(); }
    let reading = statement(11).call(0).entry;
    let { result: observed } = step(parent_read_payload, { link: first_link });
    have observed == at(reading, first->kid->payload) by { close(); }
    have at(reading, first->kid->payload) == payload by { close(); }
    have observed == payload by { close(); }
    let after_read = statement(11).call(0).exit;
    step();
    have first->kid == kid by { close(); }
    have at(after_read, separate(memory(out), memory(kid->refs))) by { close(); }
    have separate(statement(11).assignment(out, 0).footprint, memory(kid->refs)) by {
        deduce(at(after_read, separate(memory(out), memory(kid->refs))));
    }
    have separate(statement(11).assignment(out, 0).footprint, memory(first->kid->refs)) by {
        rewrite(first->kid, kid);
        close();
    }
    have exact(first->kid->refs) == at(after_read, exact(first->kid->refs)) by {
        preserve(memory(first->kid->refs), statement(11).assignment(out, 0));
    }
    have out == observed by { close(); }
    have out == payload by { close(); }
    with(child_control(kid)) {
        have to_integer(count(child_ref(kid))) == 1 by { close(); }
        have to_integer(kid->refs) == 1 by {
            rewrite(to_integer(kid->refs), to_integer(count(child_ref(kid))));
            close();
        }
        have first->kid->refs == 1 by { rewrite(first->kid, kid); close(); }
        have first->kid->refs <= 1 by {
            rewrite(first->kid->refs, 1);
            close();
        }
    }
    step(parent_detach, { link: first_link });
    step();
    step();
    step();
    close();
}
