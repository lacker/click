# Library interfaces

A library interface is how Click sees a library the verified code calls: the
types it provides, what a value of each type owns, and the contract of each
function. This page states how every library interface is designed, in C, C++
and Rust, and how to add one. Follow it whenever Click gains support for
another standard-library or core function or type.

A `*.interface.click` file supplies callable contracts without selecting
program bodies. Its function heads are declarations and its contracts are
reported as assumptions when a caller depends on them. Predicates, resources
and pure functions work as in other Click modules. A pure theorem declared
without proof clauses in an interface is a published guarantee. Consumers
can apply it after establishing its premises, and the verification summary
lists the theorem exports available from loaded interfaces. A theorem with
a proof clause has a proof to check in the declaring module. A verification
sidecar selects program source with `verifying` and can import an interface
with `import "name.interface.click";`.

Consumers trust these published guarantees today. A project can check
individual local function bodies against imported contracts as described
below. Proofless theorem exports remain assumptions.

A C interface can also declare a read-only scalar or pointer object supplied
by the library. For example, `int32 *const table;` matches the linked C
declaration `extern int *const table;` on the supported target. All reads
of that object share one symbolic value. The pointer qualifier constrains
the handle, and access to the pointee still requires the ordinary memory
authority. A pointer's type alone gives no non-null guarantee. The linked
object is reported as a C library assumption.

A standalone theorem can refer to a const library object declared in its
module or an imported interface. The linked C declaration supplies the same
symbolic value to the theorem and to C execution. The theorem can relate or
compare that value without taking a snapshot of the program's memory.

## Checking a local function incrementally

C, C++ and Rust sidecars can explicitly import a contract for a function
defined by the selected sources. For example, given C source
`int g(int x) { return x; } int f(int x) { return g(x); }`, put
`int32 g(int32 x) { ensures result == x; }` in `interfaces/local.interface.click`.
The sidecar initially checks only the caller.

<!-- verified-example: mdtests/local_interface_body.md -->
```click
import "interfaces/local.interface.click";
verifying "test.c";
int32 f(int32 x) { ensures result == x; }
```

Append `verify g;` to that same sidecar to check both functions. This
makes the imported contract an ordinary proof obligation, including
termination. A false postcondition can support a conditional proof of
`f` but will fail when checking `g`. Each selection names one imported
function. Use the name as written in the contract, including the path for
a qualified function, for example `verify call_slice_methods::whole;`.
The interface filename carries no program namespace. Conflicting imports
and unknown selections are errors.

Click checks the helper's signature and uses its contract without translating
the body. For example, a caller can use a C helper with a computed goto
(`mdtests/local_interface_unsupported_body.md`), a C++
`noexcept` helper with a goto, or a Rust helper that uses `u128` internally.
The signature and caller still have to fit Click's supported subset. C
preprocessing and tokenization must succeed and the braces must balance.
Clang and rustc still check the source, including the helper. A contract
cannot supply a missing header or crate.

Callers must establish the interface preconditions. The verification summary counts each reached
project interface file once. Selecting one function leaves other contracts
from the same file available as assumptions. See
`local_interface_contracts_can_be_assumed_then_checked` in
`tests/examples.rs` for all three languages.

## Principles

1. **Click defines the interface; the implementation is never used.** A
   library's own code, a C library's bodies, a C++ header's templates or the
   Rust standard library's source, is never imported or verified, and nothing
   Click does depends on how it is written. Each call is checked against the
   Click contract, and that the real library meets the contract is an
   assumption `click verify` reports ([trust](trust.md#library-interfaces)).
2. **State what is observable.** An interface describes a type by its logical
   value (a vector's elements, a box's contents), what its values own, each
   function's preconditions and effects, and what a call invalidates. It never
   names the type's private fields or its representation.
3. **Library types use the mechanisms user types use.** A library type's
   ownership and its functions' contracts are written the way a crate or a C
   program would write its own type's: the same resources and the same
   interface contracts. A user's `MyBox<T>` and Rust's `Box<T>` are handled
   alike, so neither the kernel nor a front end knows either one by name.
4. **Language primitives are lowered; library code is called.** A front end
   lowers the language's own primitives directly: C pointers and arrays, Rust
   references and slices, and the steps the compiler builds in, such as `*b`
   on a box. A library function or type gets only an entry in the front end's
   name table, mapping the call to its contract. A front end never rewrites a
   library call into what its implementation does.
5. **When a contract cannot say it, extend contracts.** If a library function
   cannot be stated with today's contracts and resources, the gap is in
   contracts, and its fix is general: every later interface gets it too. Do
   not add a front-end special case; report the gap and its proposed fix
   first.
6. **Guarantees come from resources, not axioms.** Facts such as "two boxes
   never share an allocation" follow from what each value owns, since owning
   something excludes every other owner. They are not kernel rules about a
   type, so code outside a language's safe subset, unsafe Rust or a foreign
   call, can be checked against the same interface.
7. **Keep program names and proof names distinct.** Preserve library types,
   names, and call signatures as the source language exposes them. Define
   resources and proof-only helpers whose meaning comes from that library in
   `click::<language>::<library>`, such as `click::c::stdio` for C format
   rendering. Define queries on ghost state as module-level specification
   functions. Keep operations with language-independent meanings, such as
   byte equality, in shared specification modules. In sidecar examples,
   prefer a selective import of the proof names the example uses.

## Adding an interface

1. Write the contract in a `*.interface.click` file under `library/c/`,
   `library/cpp/` or `library/rust/` and include the type's ownership
   resource if it owns memory. State observable effects only (principle 2).
2. For concrete inherent methods of Rust integers and `str`, add one
   `fn` per line to `integers.interface.click` or `str.interface.click`.
   Write the receiver as the first named parameter. Click indexes these
   signatures once and checks the resolved core implementation and call
   types before applying a contract. Trait dispatch and generic methods
   still need their own mappings. For other interfaces use the front end's
   name table in
   `src/languages/cpp/standard_library.rs` or
   `src/languages/rust/standard_library.rs`, or
   `src/languages/c/syntax/standard_library.rs`. Add nothing else to the front end (principle 4).
3. Add its inventory item and its entry in the
   [library reference](../reference/library/index.md), and name its file in
   its family's row of [trust](trust.md#library-interfaces).
4. Add a verified use: a test or fixture that calls it and verifies, and that
   is refused when a precondition is not met.
5. If a step above cannot be done with today's contracts, stop at principle 5.

A pure specification module, `click::list` or `click::nat`, is not an
interface: it is ordinary Click with no library behind it. Adding one follows
the [feature playbook](../internals/feature-playbook.md#adding-standard-library-definitions).

## Where the implementation departs from this

These front-end special cases predate the principles. Each is debt, unless
noted, and a new interface must not copy one.

| Language | Special case | Where | What replaces it |
| --- | --- | --- | --- |
| Rust | `?` checks the library's own `Try` and `FromResidual` impls, then rewrites them into the `match` they define | `src/languages/rust/charon/option_try.rs`, `src/languages/rust/charon/result_try.rs` | Contracts of `branch` and `from_residual` |
| Rust | `Range`, `slice::Iter`, `ChunksExact` and `Enumerate` are importer statements (`RangeNext`, `ChunkNext`, ...) over the iterators' fields | `src/languages/rust/charon/`, `src/languages/rust/lowering/` | Contracts of each iterator's `next` |
| Rust | With the standard allocator, `Option<Box<T>>` is eight bytes and `Vec<T>` 24 for every `T`, as `core::option` documents for a sized `T` and `alloc::vec` for its pointer, capacity and length; every other library value's size comes from the capture | `src/languages/rust/charon/value_layouts.rs` (`record_value_layout`) | Kernel proofs that keep such a value across a store and cover a field of a struct with an unknown size, or a layout the capture records for the generic type |
| C++ | `std::span` and `std::array` contracts read their objects' layout | `library/cpp/span.interface.click`, `library/cpp/array.interface.click` | Contracts over each object's logical state ([C++ standard library](../reference/language/cpp.md#c-standard-library)) |
| C | The allocator family is built into the C front end and the kernel | `src/languages/c/` | Justified: allocation is part of C's memory model, not a library call |
| C | The selected runtime still implements synchronization, creation, join and publication in Rust. The mutex clauses and binder names are in `library/c/pthread.interface.click`. | `src/kernel/thread_runtime.rs` (trusted transitions), `src/languages/c/thread_runtime.rs` (binding) | General deferred calls and named memory transfers. The selected runtime must authenticate acquisitions and apply interference. |

`snprintf` now uses one Click contract over the call's `List<VarArg>`
([variadic calls](../reference/language/c.md#variadic-calls)); the caller
supplies the format length, field plan, and lengths of `%s` arguments.

A gap is a missing feature in an interface that follows the principles:

- The [`Vec<T>` owner](../reference/rust.md#vec-values) covers the buffer
  and initialized elements opaquely. The indexing contracts lend a single
  element through `&v[i]` or `&mut v[i]`. Borrowing a range through
  `iter_mut` or `as_mut_slice` still needs contracts relating the borrowed
  cells to the sequence.
