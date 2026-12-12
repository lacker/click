# A predicate takes a count by value

The definition of `one` only reads its integer argument. The postcondition
must name the same proposition as the proof, even when the argument comes
from a population that changed since entry. The caller uses that proposition
as a precondition and keeps it after creating another ticket.

```c filename=tickets.c
void first(int32* p) {}
void second(int32* p) {}
void both(int32* p) { first(p); second(p); }
```

```click
authorized resource ticket(p: int32*) {}
predicate one(n: int32) { n == 1 }

verifying "tickets.c";
void first(int32* p) {
    owns authority(ticket(p));
    requires count(ticket(p)) == 0;
    produces ticket(p);
    ensures one(count(ticket(p)));
} by {
    create(ticket(p));
    have one(count(ticket(p))) by {
        reveal(one(count(ticket(p))));
        close();
    }
}

void second(int32* p) {
    owns authority(ticket(p));
    requires one(count(ticket(p)));
    produces ticket(p);
    ensures count(ticket(p)) == 2;
} by {
    reveal(one(count(ticket(p))));
    create(ticket(p));
}

void both(int32* p) {
    owns authority(ticket(p));
    requires count(ticket(p)) == 0;
    produces 2 of ticket(p);
    ensures count(ticket(p)) == 2;
} by {
    step();
    have one(count(ticket(p))) by close();
    step();
    have one(old(count(ticket(p))) + 1) by close();
}
```

```expect
pass
```
