# A checked named creation helper preserves a retained private member

```c filename=private_helper.c
void make(int32* pool, int32* p) {}
int32 run() {
    int32 pool = 0;
    int32* p = malloc(8);
    if (p == 0) return 0;
    p[0] = 1;
    p[1] = 2;
    make(&pool, p);
    int32 result = p[0] + p[1];
    free(p);
    return result;
}
```

```click
authorized resource ticket(pool: int32*, p: int32*) {
    field serial: int32;
    owns p[0..1];
}
resource control(pool: int32*) { owns authority(ticket(pool, _)); }
verifying "private_helper.c";
void make(int32* pool, int32* p) {
    owns authority(ticket(pool, _));
    requires defined(count(ticket(pool, _)) + 1);
    consumes p[0..1];
    produces member: ticket(pool, p);
    ensures member.serial == 1;
    ensures p[0] == old(p[0]);
    ensures count(ticket(pool, _)) == old(count(ticket(pool, _))) + 1;
} by { let member = create(ticket(pool, p), { serial: 1 }); }
int32 run() { ensures result == 0 or result == 3; } by {
    step(); step(); step(); step();
    branch { true => { step_until(function.exit); close(); } false => {} }
    step(); step();
    create(authority(ticket(&pool, _)));
    let second = create(ticket(&pool, p + 1), { serial: 2 });
    fold(control(&pool));
    unfold(control(&pool));
    let { member: first } = step(make);

    have second.serial == 2;
    have count(ticket(&pool, _)) == 2;
    destroy(first); destroy(second);
    destroy(authority(ticket(&pool, _)));
}
```

```expect
pass
```
