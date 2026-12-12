# A static array read at a loop-computed index expands

`rounding[j]` reads a static array at `j`'s value after the loop, a value
the kernel introduced at the loop exit. A smart closer that spells the read
names the element's address as the array's storage at its stride plus the
index as the source names it, `j`, so the expansion parses and lowers back
to the same read.

```c filename=static_index.c
unsigned int round_up(unsigned int r, unsigned int cap)
{
	static const unsigned int rounding[] = { 500, 50, 5 };
	int j;

	for (j = 0; cap * 10 < 1000; j++)
		cap *= 10;
	r += rounding[j];
	return r;
}
```

```click
import click::integer;
verifying "static_index.c";

uint32 round_up(uint32 r, uint32 cap) {
    requires r <= 999u32;
    requires 1u32 <= cap and cap <= 1023u32;
    ensures true;
} by {
    step_until(loop(0).entry);
    loop {
        decreases 2 - j;
        invariant 0 <= j and j <= 2;
        invariant 1u32 <= cap and cap <= 1023u32;
        invariant j == 1 implies 10u32 <= cap;
        invariant j == 2 implies 100u32 <= cap;
        initialize by close();
        maintain by {
            let head = loop(0).head;
            step_until(loop.back_edge);
            have to_integer(at(head, cap)) * 10 <= 4294967295;
            apply(integer::uint32_mul_guard_of_integer_bound(at(head, cap), 10u32));
            apply(integer::uint32_multiply_to_integer(at(head, cap), 10u32));
            have at(head, cap) <= 99u32;
            have 1u32 <= cap;
            have cap <= 1023u32;
            have 10u32 <= cap;
            have at(head, j) < 2 by {
                if at(head, j) < 2 {
                    close();
                } else {
                    have at(head, j) == 2;
                    have 100u32 <= at(head, cap) by { close(); }
                    have 99u32 < at(head, cap);
                    close();
                }
            }
            have j <= 2;
            have 0 <= 2 - j;
            have j == 2 implies 100u32 <= cap by {
                intro() {
                    have at(head, j) == 1;
                    have 10u32 <= at(head, cap) by { close(); }
                    have 100u32 <= cap;
                    close();
                }
            }
        }
    }
    if j == 0 ensuring {
        fact r <= 1499u32;
    } then {
        step();
        step();
        have r <= 1499u32;
    } else {
        if j == 1 ensuring {
            fact r <= 1499u32;
        } then {
            step();
            step();
            have r <= 1499u32;
        } else {
            have 1 <= j by { deduce(0 <= j, j != 0); }
            have 2 <= j by { deduce(1 <= j, j != 1); }
            have j == 2 by { deduce(2 <= j, j <= 2); }
            step();
            step();
            have r <= 1499u32;
        }
    }
}
```

```expect
pass
```
