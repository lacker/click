verifying "cJSON.c";
import "cjson-utf16-literal-to-utf8.click";
import click::integer;
import click::separation;

contract void* Allocate(uint64 size) {
    requires size == 4u64;
    if result != 0 {
        allocates(result, size);
        produces uninitialized((result as (uint8 *))[0u64..size]);
    }
}

cJSON_bool parse_string(cJSON * const item, parse_buffer * const input_buffer) {
    owns item->type;
    owns item->valuestring;
    owns input_buffer->offset;
    views input_buffer->content;
    views input_buffer->length;
    views input_buffer->hooks.allocate;
    requires Allocate(input_buffer->hooks.allocate);
    let content = input_buffer->content;
    requires input_buffer->offset == 0u64;
    requires input_buffer->length == 5u64;
    views content[0u64..5u64];
    requires content[0] == 34 and content[1] != 34 and content[1] != 92 and content[2] == 92 and content[4] == 34;
    requires content[3] == 98 or
        content[3] == 102 or
        content[3] == 110 or
        content[3] == 114 or
        content[3] == 116 or
        content[3] == 34 or
        content[3] == 92 or
        content[3] == 47;
    if result != 0 {
        produces allocation(item->valuestring, 4u64);
    }
    ensures result == 0 or result == 1;
    ensures result == 1 implies item->type == 16 and input_buffer->offset == 5u64;
    ensures result == 0 implies input_buffer->offset == 1u64;
    ensures result == 0 implies item->type == old(item->type);
    ensures result == 0 implies item->valuestring == old(item->valuestring);
    ensures result == 1 implies (item->valuestring as (uint8 *))[0] == old(input_buffer->content[1]);
    ensures result == 1 implies item->valuestring[2] == 0;
    ensures result == 1 and old(input_buffer->content[3]) == 98 implies item->valuestring[1] == 8;
    ensures result == 1 and old(input_buffer->content[3]) == 102 implies item->valuestring[1] == 12;
    ensures result == 1 and old(input_buffer->content[3]) == 110 implies item->valuestring[1] == 10;
    ensures result == 1 and old(input_buffer->content[3]) == 114 implies item->valuestring[1] == 13;
    ensures result == 1 and old(input_buffer->content[3]) == 116 implies item->valuestring[1] == 9;
    ensures result == 1 and old(input_buffer->content[3]) == 34 implies item->valuestring[1] == 34;
    ensures result == 1 and old(input_buffer->content[3]) == 92 implies item->valuestring[1] == 92;
    ensures result == 1 and old(input_buffer->content[3]) == 47 implies item->valuestring[1] == 47;
} by {
    have viewable(memory(input_buffer->content[0u64..5u64])) by { observe(input_buffer->content[0u64..5u64]); }
    apply(separation::viewable_offset_nonnull(input_buffer->content, 0u64, 5u64, 1u64));
    step_until(statement(5).statement(6).entry);
    have program::input_pointer != 0 by { close(); }
    have same_allocation(program::input_pointer, old(input_buffer->content)) by { close(); }
    branch {
        true => { step_until(function.exit); }
        false => { }
    }
    // The first iteration copies one literal byte. Keep the escape and its code across the store.
    step_until(statement(7).statement(0).statement(0).region(6).entry);
    have program::input_pointer == input_buffer->content + 2u64 by { close(); }
    have input_buffer->content[2] == old(input_buffer->content[2]) by { close(); }
    have input_buffer->content[3] == old(input_buffer->content[3]) by { close(); }
    have program::input_pointer[0] == 92 by { close(); }
    have separate(memory(output[0]), memory(input_buffer->content[0u64..5u64])) by { close(); }
    step();
    have separate(memory(output[0]), memory(input_buffer->content[2])) by { close(); }
    have separate(statement(7).statement(0).statement(0).region(6).footprint, memory(input_buffer->content[2])) by { close(); }
    have at(statement(7).statement(0).statement(0).region(6).exit, input_buffer->content[2]) == at(statement(7).statement(0).statement(0).region(6).entry, input_buffer->content[2]) by { close(); }
    have input_buffer->content[2] == old(input_buffer->content[2]) by { close(); }
    have separate(memory(output[0]), memory(input_buffer->content[3])) by { close(); }
    have separate(statement(7).statement(0).statement(0).region(6).footprint, memory(input_buffer->content[3])) by { close(); }
    have at(statement(7).statement(0).statement(0).region(6).exit, input_buffer->content[3]) == at(statement(7).statement(0).statement(0).region(6).entry, input_buffer->content[3]) by { close(); }
    have input_buffer->content[3] == old(input_buffer->content[3]) by { close(); }
    have program::input_pointer[0] == 92 by { rewrite(program::input_pointer, input_buffer->content + 2u64); close(); }
    have input_buffer->content[3] == 98 or
        input_buffer->content[3] == 102 or
        input_buffer->content[3] == 110 or
        input_buffer->content[3] == 114 or
        input_buffer->content[3] == 116 or
        input_buffer->content[3] == 34 or
        input_buffer->content[3] == 92 or
        input_buffer->content[3] == 47 by { rewrite(input_buffer->content[3], old(input_buffer->content[3])); close(); }
    if input_buffer->content[3] == 98 {
        step_until(function.exit);
    } else {
        if input_buffer->content[3] == 102 {
            step_until(function.exit);
        } else {
            if input_buffer->content[3] == 110 {
                step_until(function.exit);
            } else {
                if input_buffer->content[3] == 114 {
                    step_until(function.exit);
                } else {
                    if input_buffer->content[3] == 116 {
                        step_until(function.exit);
                    } else {
                        if input_buffer->content[3] == 34 {
                            step_until(function.exit);
                        } else {
                            if input_buffer->content[3] == 92 {
                                step_until(function.exit);
                            } else {
                                have input_buffer->content[3] == 47 by { close(); }
                                step_until(function.exit);
                            }
                        }
                    }
                }
            }
        }
    }
}
