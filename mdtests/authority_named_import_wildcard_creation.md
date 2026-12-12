# Checked named births cross direct and nested helpers

```c filename=issue.c
void issue(int32* pool) {}
void nested(int32* pool) { issue(pool); }
int32 run() { int32 pool = 0; nested(&pool); return 0; }
```

```click
authorized resource ticket(pool: int32*, tag: int32) { field serial: int32; }
verifying "issue.c";
void issue(int32* pool) {
    owns authority(ticket(pool, _));
    requires defined(count(ticket(pool, _)) + 1);
    requires defined(count(ticket(pool, 7)) + 1);
    produces member: ticket(pool, 7);
    ensures member.serial == 7;
    ensures count(ticket(pool, _)) == old(count(ticket(pool, _))) + 1;
    ensures count(ticket(pool, 7)) == old(count(ticket(pool, 7))) + 1;
} by { let member = create(ticket(pool, 7), { serial: 7 }); }
void nested(int32* pool) {
    owns authority(ticket(pool, _));
    requires defined(count(ticket(pool, _)) + 1);
    requires defined(count(ticket(pool, 7)) + 1);
    produces member: ticket(pool, 7);
    ensures member.serial == 7;
    ensures count(ticket(pool, _)) == old(count(ticket(pool, _))) + 1;
    ensures count(ticket(pool, 7)) == old(count(ticket(pool, 7))) + 1;
} by { let { member: member } = step(issue); }
int32 run() { ensures result == 0; } by {
    step(); step();
    create(authority(ticket(&pool, _)));
    let retained = create(ticket(&pool, 7), { serial: 3 });
    let { member: member } = step(nested);
    have count(ticket(&pool, _)) == 2;
    have count(ticket(&pool, 7)) == 2;
    have member.serial == 7;
    have retained.serial == 3;
    destroy(member); destroy(retained); destroy(authority(ticket(&pool, _)));
}
```

```expect
pass
```
