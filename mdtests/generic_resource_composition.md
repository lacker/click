# A nested resource passes its element type through two constructors

Opening a packet exposes exactly the ticket that the callback consumes.
The envelope adds the outer option even when its argument is already
optional. Both spellings of the integer type select the same ticket.

```click
abstract resource ticket<A>();

resource envelope<U>() {
    field serial: Integer;
    owns ticket<Option<U>>();
}

resource packet<T>() {
    field count: Integer;
    owns inner: envelope<Option<T>>();
    fact inner.serial == count;
}

contract int32 Spend() {
    consumes ticket<Option<Option<int32>>>();
    ensures result == 1;
}

contract int32 Wrapped() {
    consumes p: packet<int>();
    ensures result == 1;
}

theorem spend_packet(callback: int32 (*)()) executes callback() {
    requires Spend(callback);
    ensures Wrapped(callback) as { p: parcel } by {
        unfold(parcel);
        unfold(parcel.inner);
        step(Spend);
        close();
    }
}
```

```expect
pass
```
