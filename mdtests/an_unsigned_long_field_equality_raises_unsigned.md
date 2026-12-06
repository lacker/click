# An `unsigned long` field compared with a resource field raises unsigned

A 64-bit equality between a read of an `unsigned long` cell and a `uint64`
resource field is the unsigned comparison the source wrote. The field names
its declared type, so both sides are spelled at `uint64` and the fact raises
and lowers back to itself.

```c filename=u64_field.c
struct node { unsigned long word; int *left; };
unsigned long get_word(struct node *p) { return p->word; }
```

```click
verifying "u64_field.c";
resource tagged(p: struct node*) {
    field word: uint64;
    owns p->word;
    fact p->word == word;
}
uint64 get_word(struct node* p) {
    owns t: tagged(p);
    ensures result == old(t.word);
} by {
    unfold(t);
    have p->word == t.word by close();
    step();
    let t = fold(tagged(p), { word: old(t.word) });
}
```

```expect
pass
```
