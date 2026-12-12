# A predicate keeps its count argument across a population change

Both folds happen at the same C point. After the second fold, the earlier
fact still refers to the entry count plus one.

```c filename=first_ticket.c
void first_ticket(int32 *owner) {}
```

```click
authorized resource ticket(owner: int32*) {}

predicate one(total: int32) {
    total == 1
}

verifying "first_ticket.c";
void first_ticket(int32* owner) {
    owns authority(ticket(owner));
    requires count(ticket(owner)) == 0;
    produces 2 of ticket(owner);
} by {
    create(ticket(owner));
    have count(ticket(owner)) == 1 by close();
    have one(count(ticket(owner))) by {
        reveal(one(count(ticket(owner))));
        close();
    }
    create(ticket(owner));
    have one(old(count(ticket(owner))) + 1) by close();
    have count(ticket(owner)) == 2 by close();
}
```

```expect
pass
```
