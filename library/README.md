# The Click library

The table lists Click modules and the interface files selected by language
front ends. A full path such as `click::integer::le_of_lt` brings its module
into scope. To use the shorter `integer::le_of_lt`, write
`import click::integer;`. A file also sees the implicit modules and the
dependencies of its imports.

| Module | Seen | Contents |
| --- | --- | --- |
| `separation.click` | `import click::separation;` | Separation, containment and viewability laws over `Resource` descriptors |
| `primitives.click` | implicit | Verifier primitives, part of the language: the abstract resources the kernel interprets (`mutex_guard`, `mutex_live`, `mutex_use`, `publisher`, `subscriber`, `authority`, `allocation`) |
| `nat.click` | implicit | `Nat`, `to_nat`, `nat::add` and their laws |
| `list.click` | implicit | `List<T>`, `list::append`, `list::contains`, `list::length` and their laws |
| `option.click` | implicit | `Option<T>`, the value of a Rust `Option` |
| `result.click` | implicit | `Result<T, E>`, the value of a Rust `Result` |
| `permutation.click` | `import click::permutation;` | `permutation::count`, generic over the element type, and `permutation::permutation` over `int32[]` |
| `bytes.click` | `import click::bytes;`, or with `c/string` | `bytes::count`, `bytes::equal` and the other byte-range predicates over `uint8[]` |
| `c/string.interface.click` | `import click::c::string;`, or when the C declares or calls a modeled string function | `memcpy`, `memcmp`, `memset` and `strlen` contracts, C-string predicates and theorems, and the `cstr_at` resource |
| `c/assert.interface.click`, `c/errno.interface.click`, `c/math.interface.click` | C declaration or call of a modeled function | Assertion failure, Linux errno access and floating-point math contracts |
| `c/stdarg.click` | `import click::c::stdarg;` or a contract declaring `...args` | `VarArg` values |
| `c/stdio.interface.click` | projected `<stdio.h>` | `stdout` and its non-null guarantee |
| `c/stdio.click` | `import click::c::stdio;`, or with the projected `<stdio.h>` | `stream`, `write_requests` and decimal formatting functions and theorems |
| `c/printf.interface.click`, `c/fprintf.interface.click`, `c/snprintf.interface.click` | with the corresponding C calls | Variadic contracts for formatted output using the functions in `c/stdio.click` |
| `float_order.click` | `import click::float_order;` | Transitivity and rounded arithmetic bounds for ordered `float` and `double` comparisons |
| `integer.click` | `import click::integer;` | `integer::` order, increment and definedness lemmas over native integer widths, `to_integer` bridges for native arithmetic, unsigned wrapping operations, and `Integer` division laws |
| `rust/i8.click` ... `rust/usize.click` | `import click::rust::u32;`; the integer-method contracts of `rust/integers.interface.click` name them by path | One module per Rust integer type: `u32::min`, `u32::checked_add` and the other core methods the importer specifies, and the Rust names of the lemmas a Rust proof applies (`u32::multiply_to_integer`) |
| `cpp/memcpy.interface.click` | C++ call to `memcpy` | Byte copy with native pointer types |
| `cpp/vector_state.click` and `cpp/vector.interface.click` | `import click::cpp::vector_state;` for the state module, C++ calls for contracts | Logical state and accessors of `std::vector<unsigned char>` |
| `cpp/span.interface.click` | selected when a C++ import calls one of its methods | `std::span<T>` and static-extent `std::span<T, N>` contracts, as template methods written out at each called element type and extent |
| `cpp/span_state.click` and `cpp/span_state_contracts.interface.click` | `import click::cpp::span_state::{span_state};` | Logical state, copy construction, and `empty()` for dynamic `std::span<int>` |
| `cpp/array.interface.click` | selected when a C++ import calls one of its methods | `std::array<T, N>` contracts, with each element accessor's `const` and mutable overload as two template methods |
| `cpp/as_writable_bytes.interface.click` | selected when a C++ import calls it | The `std::as_writable_bytes<T, N>` contract, a function template written out at each called instance |
| `rust/option.click` | `import click::rust::option;` | Rust's `Option::unwrap_or` proof helper |
| `rust/result.click` | `import click::rust::result;` | Rust's `Result::unwrap_or` proof helper |
| `rust/vec.click` | `import click::rust::vec;` | The primitive type `Vec<T>`, its bodyless operations and their trusted axioms |
| `rust/slice.click` | `import click::rust::slice;` | the operations of `Slice<T>`, the built-in Rust slice: its data pointer and length as one value |
| `rust/str.click` | `import click::rust::str;` | the operations of `Str`, the built-in Rust string slice: its length, data pointer and bytes, and its retyping from bytes |
| `rust/str.interface.click` | Rust import calling a modeled `str` method | String slice method contracts |
| `rust/core.interface.click` | appended to a Rust sidecar when an import calls one of its methods | The `Vec`, `slice::swap` and `Option`/`Result` unwrapping contracts, as generic `extern fn` blocks written out at each called type; a block no call names is dropped |
| `rust/integers.interface.click` | the line of each integer method an import calls is appended to its Rust sidecar | One-line `extern fn` contracts of the integer core methods, `u32::min`, each stating its result with the function of the same path in `rust/<type>.click` |

Each declaration is in one layer, which sets its trust:

- **Verifier primitives** (`primitives.click`) are part of
  the language. The kernel or the C front end gives them their meaning; they are
  written here only so the parser declares them. The language reference
  documents them (`docs/reference/language/index.md#verifier-primitives`), with
  `primitive.` inventory IDs.
- **Language library interfaces** are assumed `extern` contracts for the C,
  C++ or Rust library the verified code calls. The `.interface.click` files
  can also include proof declarations. See
  [library interfaces](../docs/concepts/library-interfaces.md) for design and [trust](../docs/concepts/trust.md#library-interfaces) for assumptions.
- **The specification library** includes types, pure functions, predicates,
  theorems and trusted axioms such as those in `float_order.click` and
  `rust/vec.click`.

`integer::uint64_product_bound_from_division` turns the native nonzero-divisor bound
`x <= 18446744073709551615u64 / y` into an exact Integer product bound. Combine
it with `integer::uint64_multiply_to_integer` for checked unsigned multiplication.

The implicit set is `IMPLICIT_LIBRARY_MODULES` in
`src/surface/validation/declaration_expansion.rs`. The C front end records
the modules a program's declarations and calls bring
(`LIBRARIES` in `src/languages/c/syntax/standard_library.rs`). A module lists the earlier
modules its declarations use with its own `import click::...;` lines.
Built-in tactics apply library theorems whatever a file imports; a library
theorem's verifier identity is its qualified name, `click::module::name`,
so a file theorem may share its bare name (`library_theorem_identity` in
`src/surface/names.rs`). Imports gate the declarations a file names. A
library proof can use only earlier library theorems in declaration order.

Each module is parsed with the declarations of the modules before it, and
its diagnostics name its own file and line. Types, pure functions, and
theorems use ordinary Click declarations. Ordinary library theorems have checked
proofs. The Integer order axioms `add_le`, `le_antisymmetric`, `add_one_le_of_lt`, `multiply_order_nonnegative`, and
`round_down_le` are trusted declarations, used through ordinary explicit application.
The unsigned address-word laws expose bitmask and modular addition identities,
and scalar pointer address offsets at their exact element/index widths. Their
foundational axioms are trusted; alignment weakening and masked-tag helpers are
proved. Expansion cites the alignment and literal-mask guards explicitly.
Kernel standard theorems (13 machine-integer laws including `integer::uint32_from_le_bytes`, 5 Integer truncation laws, 6 `Nat`
laws and 15 separation laws including `separation::separate_restrict`) are backed by
trusted kernel constructors. Their declarations must match the corresponding kernel
axioms exactly. The `extern` contracts are knowns, listed in
[trust](../docs/concepts/trust.md).

A module's `click::` path mirrors its file. Importing `click::c::string`
selects `c/string.interface.click`. Its length predicate is `click::c::string::len`
or `string::len` once the module is in scope.

The library is checked on its own, like any dependency: `verify_standard_library`
proves every library theorem that has a proof, checks each kernel standard
theorem's declaration against its kernel builder
([trust](../docs/concepts/trust.md#the-click-library)), and the gate
runs it in `standard_library_theorems_are_proved_by_their_own_entry_point`. Verifying a
sidecar applies library theorems as dependency declarations and proves only
the sidecar's own theorems. Whole-contract certification accepts a pure theorem
only with kernel authority from a checked proof, so a C proof that cites one of
the few library theorems that certification consumes checks that cited theorem
once during its verification.

## Naming theorems

Use the module to identify the subject. Within a module use lower snake
case. For a structural law, lead with the operation, as in
`list::length_append` and `nat::add_commutative`.

For integer order and bounds, put the conclusion first. Append each
distinguishing premise with `_of_` in the order the theorem takes it.
Use `lt`, `le`, `gt`, `ge`, `eq`, and `ne` for relations, `pos` and
`nonneg` for signs, and `add`, `sub`, `mul`, and `rem` for arithmetic
in these names. Keep a machine type prefix when the statement depends on
that type. For example, `integer::lt_of_le_of_ne` and
`integer::int32_lt_of_le_of_ne` express the same inference at different
types. Use `le_trans` for two non-strict steps. Mixed chains spell out
both premises, as in `integer::int32_lt_of_le_of_lt`.

Name evaluation laws by the expression evaluated. A numeric argument
can follow the function directly (`stdio::pow10_2`). Mark a numeric
result with `eq` (`stdio::decimal_length_eq_2`).

## Adding a declaration

- Add the declaration to the module for its topic. A new module needs an
  entry in `CLICK_LIBRARY_MODULES` in `src/surface.rs`, after every module it
  uses.
- Put positive and negative client examples in `mdtests/`. List clients live
  in `stdlib_list*.md` and should use the implicit library, not redeclare it.
- Add a checked use to `mdtests/stdlib_every_symbol.md`.
- Copy the exact declaration into its module's section of
  `docs/reference/library/index.md` and add its entry to
  `docs/reference/inventory.toml`. A verifier primitive instead goes in the
  language reference as inline code, with a `primitive.` inventory ID. A module in
  `QUALIFIED_MODULES` lists its functions, predicates and theorems by
  in-scope path, `library.function.bytes::count`. The documentation gate checks
  these against the source.
- Run a focused fixture check, then the full `scripts/check.sh` gate. Add
  expansion coverage when exercising a new proof path.

Generic proofs are verified for each concrete instance when used. Exercise
different element families explicitly; a test at `int32` does not check every
possible instantiation. The list fixtures cover scalar and pointer elements
and append over nested lists. The library reference documents current limits.
