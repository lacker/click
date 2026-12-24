verifying "cJSON.c";
import "cjson-utf16-short.click";
import click::integer;
import click::separation;

contract void* Allocate(uint64 size) {
    requires 3u64 <= size and size <= 6u64;
    if result != 0 {
        allocates(result, size);
        produces uninitialized((result as (uint8 *))[0u64..size]);
    }
}

contract void Deallocate(void* p) {
    let size: uint64;
    if size == 3u64 {
        consumes allocation(p, 3u64);
        consumes uninitialized((p as (uint8 *))[0u64..3u64]);
    }
    if size == 4u64 {
        consumes allocation(p, 4u64);
        consumes uninitialized((p as (uint8 *))[0u64..4u64]);
    }
    if size == 5u64 {
        consumes allocation(p, 5u64);
        consumes uninitialized((p as (uint8 *))[0u64..5u64]);
    }
    if size == 6u64 {
        consumes allocation(p, 6u64);
        consumes uninitialized((p as (uint8 *))[0u64..6u64]);
    }
}

cJSON_bool parse_string(cJSON * const item, parse_buffer * const input_buffer) {
    owns item->type;
    owns item->valuestring;
    owns input_buffer->offset;
    views input_buffer->content;
    views input_buffer->length;
    views input_buffer->hooks.allocate;
    views input_buffer->hooks.deallocate;
    requires Deallocate(input_buffer->hooks.deallocate, { size: input_buffer->length - 1u64 });
    requires Allocate(input_buffer->hooks.allocate);
    let content = input_buffer->content;
    requires input_buffer->offset == 0u64;
    let length = input_buffer->length;
    requires length == 4u64 or length == 5u64 or length == 6u64 or length == 7u64;
    views content[0u64..length];
    requires content[0] == 34 and content[1] == 92 and content[2] == 117;
    requires length == 4u64 implies content[3] == 34;
    requires length > 4u64 implies content[3] != 34 and content[3] != 92;
    requires length == 5u64 implies content[4] == 34;
    requires length > 5u64 implies content[4] != 34 and content[4] != 92;
    requires length == 6u64 implies content[5] == 34;
    requires length > 6u64 implies content[5] != 34 and content[5] != 92;
    requires length == 7u64 implies content[6] == 34;
    ensures result == 0;
    ensures input_buffer->offset == 1u64;
    ensures item->type == old(item->type);
    ensures item->valuestring == old(item->valuestring);
} by {
    have viewable(memory(input_buffer->content[0u64..input_buffer->length])) by { observe(input_buffer->content[0u64..input_buffer->length]); }
    apply(separation::viewable_offset_nonnull(input_buffer->content, 0u64, input_buffer->length, 1u64));
    if input_buffer->length == 4u64 {
        have input_buffer->content[3] == 34 by { close(); }
        step_until(statement(5).statement(6).entry);
        have program::input_pointer != 0 by { close(); }
        have same_allocation(program::input_pointer, old(input_buffer->content)) by { close(); }
        branch {
            true => { step_until(function.exit); }
            false => { }
        }
        step_until(function.exit);
    } else {
        if input_buffer->length == 5u64 {
            have input_buffer->length > 4u64 by { close(); }
            have input_buffer->content[3] != 34 and input_buffer->content[3] != 92 by { close(); }
            have input_buffer->content[4] == 34 by { close(); }
            step_until(statement(5).statement(6).entry);
            have program::input_pointer != 0 by { close(); }
            have same_allocation(program::input_pointer, old(input_buffer->content)) by { close(); }
            branch {
                true => { step_until(function.exit); }
                false => { }
            }
            step_until(function.exit);
        } else {
            if input_buffer->length == 6u64 {
                have input_buffer->length > 4u64 by { close(); }
                have input_buffer->content[3] != 34 and input_buffer->content[3] != 92 by { close(); }
                have input_buffer->length > 5u64 by { close(); }
                have input_buffer->content[4] != 34 and input_buffer->content[4] != 92 by { close(); }
                have input_buffer->content[5] == 34 by { close(); }
                step_until(statement(5).statement(6).entry);
                have program::input_pointer != 0 by { close(); }
                have same_allocation(program::input_pointer, old(input_buffer->content)) by { close(); }
                branch {
                    true => { step_until(function.exit); }
                    false => { }
                }
                step_until(function.exit);
            } else {
                have input_buffer->length == 7u64 by { close(); }
                have input_buffer->length > 4u64 by { close(); }
                have input_buffer->content[3] != 34 and input_buffer->content[3] != 92 by { close(); }
                have input_buffer->length > 5u64 by { close(); }
                have input_buffer->content[4] != 34 and input_buffer->content[4] != 92 by { close(); }
                have input_buffer->length > 6u64 by { close(); }
                have input_buffer->content[5] != 34 and input_buffer->content[5] != 92 by { close(); }
                have input_buffer->content[6] == 34 by { close(); }
                step_until(statement(5).statement(6).entry);
                have program::input_pointer != 0 by { close(); }
                have same_allocation(program::input_pointer, old(input_buffer->content)) by { close(); }
                branch {
                    true => { step_until(function.exit); }
                    false => { }
                }
                step_until(function.exit);
            }
        }
    }
}
