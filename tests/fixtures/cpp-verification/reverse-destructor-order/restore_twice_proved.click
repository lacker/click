verifying "restore_twice.cpp";

Restore::Restore(int32* slot) {
    owns this->p;
    owns this->saved;
    owns slot[0..1];
    ensures this->p == slot;
    ensures this->saved == old(slot[0]);
    ensures slot[0] == 7;
}

Restore::~Restore() {
    requires separate(memory(*this), memory(this->p[0..1]));
    owns this->p;
    owns this->saved;
    owns this->p[0..1];
    ensures this->p == old(this->p);
    ensures this->saved == old(this->saved);
    ensures this->p[0] == old(this->saved);
}

int32 restore_twice(bool early, int32& value) {
    owns value;
    ensures early == true implies result == 7;
    ensures early == false implies result == 9;
    ensures value == old(value);
} by {
    step(); step(); step(); step();
    have first.p == &value;
    branch {
        true => { finish(); }
        false => {}
    }
    // `first`'s fields keep their values across `second`'s destructor.
    step(); step();
    have first.saved == old(value) by close();
    let before_second = statement(1).exit;
    step();
    have separate(memory(first), memory(second)) by close();
    have separate(memory(first), memory(value)) by close();
    have separate(memory(first), memory(second) * memory(value)) by close();
    have contains(
        memory((second as (int32 *))[0..2]) * memory((second as (int32 *))[2..4]) * memory(value),
        call(4).footprint
    ) by close();
    have separate(memory(first),
        memory((second as (int32 *))[0..2]) * memory((second as (int32 *))[2..4]) * memory(value)
    ) by close();
    have separate(memory(first.p), call(4).footprint) by close();
    have first.p == at(before_second, first.p) by {
        preserve(memory(first.p), call(4));
    }
    have separate(memory((first as (int32 *))[2..3]), call(4).footprint) by close();
    have first.saved == at(before_second, first.saved) by {
        preserve(memory((first as (int32 *))[2..3]), call(4));
    }
    step_until(call(5).entry);
    have first.p == &value by close();
    have first.saved == old(value) by close();
}
