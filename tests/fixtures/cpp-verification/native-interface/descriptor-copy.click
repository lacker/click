verifying "copy.cpp";
int32 change(struct View value) {
 owns value.data[0..1];
 ensures result == 7;
 ensures load<int32>(old(value.data)) == 9;
}
int32 probe(struct View& input) {
 views input.data; views input.size;
 owns input.data[0..1];
 requires input.size <= 2147483631;
 ensures result == old(input.size) + 16;
 ensures input.size == old(input.size);
 ensures input.data == old(input.data);
 ensures input.data[0] == 9;
} by {
    step_until(call(change, 0).entry);
    step();
    have input.size == old(input.size) by { close(); }
    have input.data == old(input.data) by { close(); }
    have input.data[0] == 9 by { close(); }
    step();
    step();
    have separate(region(5).footprint, memory(input.data[0])) by close();
    have input.data[0] == at(region(5).entry, input.data[0]) by {
        preserve(memory(input.data[0]), region(5));
    }
    have input.data[0] == 9 by {
        rewrite(input.data[0], at(region(5).entry, input.data[0]));
        close();
    }
    step_until(function.exit);
    have result == old(input.size) + 7 + 9 by {
        rewrite(at(region(4).exit, program::result), 7);
        rewrite(at(region(5).exit, input.data[0]), 9);
        have to_integer(old(input.size)) <= 2147483631 by close();
        have to_integer(old(input.size) + 7) == to_integer(old(input.size)) + 7 by deduce(to_integer(old(input.size)) <= 2147483631);
        have to_integer(old(input.size) + 7 + 9) == to_integer(old(input.size) + 7) + 9 by deduce(to_integer(old(input.size) + 7) == to_integer(old(input.size)) + 7, to_integer(old(input.size)) <= 2147483631);
        close();
    }
    close();
}
