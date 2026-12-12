import click::integer;
import click::separation;

verifying "loop.rs";

impl Drop for Guard {
    fn drop(&mut self) {
        requires separate(memory(*self), memory(self.slot[0..1]));
        owns self.slot;
        owns self.saved;
        owns *self.slot;
        ensures self.slot == old(self.slot);
        ensures self.saved == old(self.saved);
        ensures *self.slot == old(self.saved);
    }
}

fn guarded_walk(value: &mut i32, n: i32) -> i32 {
    requires n >= 0;
    owns value[0..1];
    ensures result == n;
    ensures value[0] == old(value[0]);
} by {
    step_until(loop(0).entry);
    loop {
        decreases n - i;
        maintain by {
            apply(integer::int32_sub_defined_of_nonneg_of_le(n, i));
            have 0 < n - i by { deduce(0 <= i, i < n); }
            apply(integer::int32_sub_one_nonneg_of_pos(n - i));
            apply(integer::int32_sub_one_lt_of_pos(n - i));
            step_until(region(31).entry);
            have guard.slot == value by { close(); }
            have guard.saved == old(value[0]) by { close(); }
            have slot == value by { close(); }
            have separate(memory(*slot), memory(guard.slot)) by {
                rewrite(slot, value);
                close();
            }
            have separate(memory(*slot), memory((&guard.saved)[0..1])) by {
                rewrite(slot, value);
                have contains(memory(guard.saved), memory((&guard.saved)[0..1])) by close();
                apply(separation::contains_refl(memory(value[0..1])));
                apply(separation::separate_restrict(memory(guard.saved), memory(value[0..1]), memory((&guard.saved)[0..1]), memory(value[0..1])));
                close();
            }
            let before_write = region(31).entry;
            step();
            have separate(region(31).footprint, memory(guard.slot)) by {
                deduce(at(before_write, separate(memory(*slot), memory(guard.slot))));
            }
            have separate(region(31).footprint, memory((&guard.saved)[0..1])) by {
                deduce(at(before_write, separate(memory(*slot), memory((&guard.saved)[0..1]))));
            }
            have guard.slot == at(before_write, guard.slot) by {
                preserve(memory(guard.slot), region(31));
            }
            have guard.saved == at(before_write, guard.saved) by {
                preserve(memory((&guard.saved)[0..1]), region(31));
            }
            have guard.slot == value by {
                rewrite(guard.slot, at(before_write, guard.slot));
                close();
            }
            have guard.saved == old(value[0]) by {
                rewrite(guard.saved, at(before_write, guard.saved));
                close();
            }
            step_until(loop.back_edge);
        }
        owns value[0..1];
        views guard.slot;
        views guard.saved;
        invariant 0 <= i and i <= n;
        invariant separate(memory(guard.slot), memory(value[0..1]));
        invariant separate(memory(guard.saved), memory(value[0..1]));
        invariant guard.slot == value;
        invariant guard.saved == old(value[0]);
    }
}

fn final_header(n: i32) -> i32 {
    requires n >= 0;
    ensures result == n;
} by {
    step_until(loop(0).entry);
    loop {
        decreases n - i;
        maintain by {
            apply(integer::int32_sub_defined_of_nonneg_of_le(n, i));
            have 0 < n - i by { deduce(0 <= i, i < n); }
            apply(integer::int32_sub_one_nonneg_of_pos(n - i));
            apply(integer::int32_sub_one_lt_of_pos(n - i));
            step_until(loop.back_edge);
        }
        invariant 0 <= i and i <= n;
    }
}
