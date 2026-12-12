verifying "overlap_restore.cpp";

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

int32 overlap_restore(bool early, int32& value) {
    owns value;
    ensures result == 7;
    ensures value == old(value);
} by {
    step(); step(); step(); step();
    branch {
        true => { finish(); }
        false => {}
    }
    // `outer`'s fields keep their values across `inner`'s destructor.
    step();
    have outer.p == &value by close();
    have outer.saved == old(value) by close();
    let before_inner = statement(1).exit;
    step();
    have separate(memory(outer), memory(inner)) by close();
    have separate(memory(outer), memory(value)) by close();
    have separate(memory(outer), memory(inner) * memory(value)) by close();
    have contains(
        memory((inner as (int32 *))[0..2]) * memory((inner as (int32 *))[2..4]) * memory(value),
        call(4).footprint
    ) by close();
    have separate(memory(outer),
        memory((inner as (int32 *))[0..2]) * memory((inner as (int32 *))[2..4]) * memory(value)
    ) by close();
    have separate(memory(outer.p), call(4).footprint) by close();
    have outer.p == at(before_inner, outer.p) by {
        preserve(memory(outer.p), call(4));
    }
    have separate(memory((outer as (int32 *))[2..3]), call(4).footprint) by close();
    have outer.saved == at(before_inner, outer.saved) by {
        preserve(memory((outer as (int32 *))[2..3]), call(4));
    }
    step_until(call(5).entry);
    have outer.p == &value by close();
    have outer.saved == old(value) by close();
}
