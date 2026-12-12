# A saved resource model keeps its constructor payload

The first statement exit records the model of the refolded instance. After the instance is
unfolded, reading the model at that exit still returns its constructor and
the original pointer payload.

```c filename=saved_resource_model.c
struct node { int word; };
void stamp(struct node *p) { int x; p->word = 7; }
```

```click
verifying "saved_resource_model.c";

spec enum Model { At(struct node*) }

resource cell(p: struct node*) {
    field model: Model;
    match model {
        Model::At(id) => {
            owns id->word;
            fact id == p;
        },
    }
}

void stamp(struct node* p) {
    owns c: cell(p);
    ensures c.model == old(c.model);
} by {
    match c.model {
        Model::At(first) => {
            unfold(c);
            let c = fold(cell(p), { model: Model::At(first) });
            step();
            let packed = region(0).exit;
            have (match c.model { Model::At(original) => original }) == first by close();
            match c.model {
                Model::At(second) => {
                    unfold(c);
                    have at(packed, c.model) == Model::At(first) by close();
                    have (match at(packed, c.model) { Model::At(original) => original }) == first by {
                        deduce();
                    }
                    have second == first by close();
                    step();
                    let c = fold(cell(p), { model: old(c.model) });
                    step();
                    close();
                },
            }
        },
    }
}
```

```expect
pass
```
