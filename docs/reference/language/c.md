# Supported C

This page lists the C that Click models. Coverage is incomplete: a construct
that is not listed here is refused with a diagnostic rather than approximated.
The same is true of C++ and Rust, whose coverage is described in
[`click capture`](../cli/capture.md) and
[Experimental Rust imports](../rust.md);
[language coverage](../coverage.md) summarizes all three side by side. When C syntax appears inside Surface
Click, this documentation calls that syntax a **C fragment**.

## C implementation target

A C target is a target triple and a mode. The one supported triple is
`x86_64-unknown-linux-gnu`, which C++ and Rust imports also use. Its default
mode, `userspace`, has the LP64 data layout of the x86-64 System V ABI,
as GCC and Clang build it by default, with eight-bit, signed plain `char`. The
`kernel` mode has the same layout with unsigned plain `char`, following
the Linux kernel's explicit `-funsigned-char` build setting; select it with
`mode "kernel";` or `"mode": "kernel"` in a
`click.project.json` for kernel code. The settings are centralized in `CTarget`; LP64 alone
does not imply char signedness. Under either target `char` remains a distinct
C type from both `signed char` and `unsigned char`; only its values and its
one-byte representation are those of `unsigned char` (kernel) or `signed
char` (user space). The signedness is fixed when the source is parsed, so the
same C verified under the two targets can have different results
(`mdtests/kernel_plain_char_is_unsigned.md`,
`mdtests/userspace_plain_char_is_signed.md`).

<!-- verified-example: mdtests/userspace_plain_char_is_signed.md -->
```click
target "x86_64-unknown-linux-gnu";
verifying "userspace_plain_char.c";

int32 negative_byte() {
    ensures result == 1;
}
```

Header discovery and expansion use the profile's modeled predefines, including
`__CHAR_UNSIGNED__` (kernel target only, as plain `char` is unsigned there),
`__CHAR_BIT__`, LP64 type-size macros, Linux/x86-64 markers,
`__KERNEL__` (kernel target only), and byte-order constants. These are not a complete compiler macro
environment: compiler-version and feature-test macros are not synthesized.

Verification results apply to this supported subset under these assumptions,
not to every C target or every Linux kernel compiler option. The verifier does
not discover the user's compiler flags or prove portability between the two
plain-`char` signednesses, to 32-bit, or to differently laid-out builds. Compiler-provided layout validation and
symbolic target-independent proofs remain future work.

The `click verify` command does not print the target on each run (see
[click verify](../cli/verify.md#output-and-exit-behavior)). Verified C theorem
results expose the target they were checked under through `target()`, and
incremental verification markers include its name.

### Selecting a target

A project can select its C implementation target in its `click.project.json`,
the nearest one at or above a sidecar. For example, the JSON object
`{"target":"x86_64-unknown-linux-gnu","runtime":"modeled-pthread"}` selects
the user-space target and Click's conditional pthread model for every sidecar
of the project; `"mode": "kernel"` selects kernel mode.
The fields are optional. Conflicting sidecar directives are rejected. The same
file can declare compiler-import units; see
[Project units](../cli/capture.md#project-units).

Existing sidecars may also select the C target with a top-level directive
alongside `verifying`:

<!-- verified-example: mdtests/userspace_target_directive.md -->
```click
target "x86_64-unknown-linux-gnu";
verifying "null_pointer.c";

int32 is_null(int32* p) {
    requires p == 0;
    ensures result == 1;
}
```

The accepted target is `x86_64-unknown-linux-gnu`, and the accepted
modes are `userspace` and `kernel`, selected with
`mode "kernel";`; any other name is a parse error. The retired
single-name forms `x86_64-linux-userspace` and `x86_64-linux-kernel` are
refused with their replacement
(`mdtests/target_directive_refuses_retired_name.md`). A file declares at most
one `target` and one `mode`, and every module of one project must agree
on the pair, since a project is preprocessed once. Place the directives in the
module that declares `verifying`. Without either directive the default,
`x86_64-unknown-linux-gnu` in `userspace` mode, is selected; a
`mode` without a `target` selects the same triple. Diagnostics name the
pair as `x86_64-unknown-linux-gnu (kernel)`.

The selected target and project configuration participate in the proof-artifact identity, so the same C
and Click sources verified under different targets are different artifacts:
certificates and incremental caches are never reused across them.

The `userspace` mode is C11/POSIX user space with the same LP64 layout,
signed plain `char` (no `__CHAR_UNSIGNED__`), and no `__KERNEL__` predefine. Its
modeled `<stddef.h>` supplies `NULL`, and its declaration-only `<pthread.h>`
declares `pthread_create`, `pthread_join`, and `pthread_mutex_init`, `_lock`,
`_unlock`, and `_destroy`; the kernel target rejects both
headers. Its declaration-only `<stdatomic.h>` projects the one-shot
publication subset: an opaque `atomic_int`, the `memory_order` constants, and
`atomic_init`, `atomic_store_explicit` and `atomic_load_explicit` for
`atomic_int`, with the order passed as an `int`. Only the modeled-pthread
runtime gives those operations meaning; without it, a proof that reaches one
is refused by name
(`mdtests/stdatomic_operations_need_the_modeled_pthread_runtime.md`). Selecting this target chooses an include model and an artifact
identity. It is not an import of a platform's headers, an external contract for any pthread
function, or any specification of concurrency, scheduling, or data-race
behavior.

### Conditional modeled pthread binding

For the portable pthread probe, the project config explicitly selects Click's
trusted create/join model with `"runtime":"modeled-pthread"` alongside
`"target":"x86_64-unknown-linux-gnu"`. Existing sidecars may use the
`runtime "modeled-pthread";` directive with the corresponding target.

This selection requires Click's built-in `<pthread.h>` declarations. They are
an interface Click defines: a compiler import, even of a platform's real
`<pthread.h>`, cannot supply them, and the runtime refuses a compiler-imported
source. The verifier checks the declarations' origin and types. A same-named
user declaration, local definition,
shadowing local, incompatible redeclaration, or kernel target cannot provide
the binding. The first model accepts only null create attributes, a direct
worker function, and a null join-result slot.
The verified artifact and incremental session bind the selected declarations
and the trusted specification in `src/languages/c/modeled_pthread_spec.md` by
digest; verification reports it as the `runtime` assumption, and proof
profiling reports it too.

The selection states a conditional client assumption about create and join:
the proof holds for any C library that implements the specification. Click
does not verify the host's pthread library. The first checked
create/join transitions support one unresolved create, scalar local work, and
an owner-authorized store to disjoint external memory before its status branch.
The selector alone does not prove a concurrent parent; the worker and every
parent path still need proofs.

Click does not check for deadlock. Two threads that take the same two mutexes
in opposite order verify, and each is claimed to return, although the program
can hang; keep a fixed lock order yourself.

Another thread may write a global or `static` object at any time. Under this
runtime a function that reads one needs `owns` or `views` for it in its
contract, as it would for memory reached through a pointer
(`mdtests/threaded_global_read_without_authority_is_refused.md`). A constant
object needs neither (`mdtests/threaded_global_reads_with_authority_verify.md`).

### One-shot release/acquire publication

Under the modeled-pthread runtime, Click's `<stdatomic.h>` operations model
one flag that publishes one payload once. A program's own function with one
of these names is refused rather than modeled.

<!-- verified-example: mdtests/publication_one_shot_handoff.md -->
```click
step(atomic_init, { payload: ready_payload(channel) });
```

`atomic_init` takes the flag's 4 bytes of explicit storage and mints
`publisher(&channel->ready, ready_payload(channel))` and
`subscriber(&channel->ready, ready_payload(channel))`. The payload resource
must have a body and no fields, and neither it nor a resource in it may have a
`views`: a published borrow could never be given back
(`mdtests/publication_payload_cannot_hold_a_borrow.md`). The flag storage is
not returned: C has no atomic destroy. A local that holds a flag can therefore
end only while its function still holds both rights
(`mdtests/a_local_flag_with_both_rights_held_ends_with_its_function.md`).

A release store of a value proven nonzero consumes the publisher right and a
folded `ready_payload(channel)`. An acquire load returns an unconstrained
`int` and marks the subscriber right as read through it. The C branch that
decides the value then settles the right: a branch that knows the value is
zero keeps it, and a branch that knows the value is nonzero receives
`ready_payload(channel)` in its place. A spin loop
`while (atomic_load_explicit(&f, memory_order_acquire) == 0) {}` therefore
holds the subscriber right in its invariant and receives the payload on exit.
Click does not check that the pointer passed to `atomic_load_explicit` is
valid: a load through a null pointer verifies, so make sure yourself that it
points to a live, initialized flag.
Orders other than `memory_order_release` for the store and
`memory_order_acquire` for the load are refused, including
`memory_order_seq_cst`. The demonstration is
`design/concurrency-publication/`, and the trusted rules are in
`src/languages/c/modeled_pthread_spec.md`. See
`mdtests/publication_one_shot_handoff.md` for the whole handoff and the other
`mdtests/publication_*.md` files for refused misuses.

## System headers

Click supplies its own system headers; it never reads a platform's. Each one
declares only what Click models, and a call is checked against Click's
specification of the function. A proof therefore assumes a C library that
implements Click's interfaces as specified, and holds for any library that
does. Verifying plain C needs no compiler or system headers; see the
[interface boundary](../cli/capture.md#interface-boundary).

| Header | Targets | Provides |
| --- | --- | --- |
| `<stdint.h>`, `<inttypes.h>`, `<stdbool.h>` | all | the standard type names mapped to Click's C types, and the limit and boolean macros whose values the target fixes |
| `<limits.h>` | all | `CHAR_BIT`, the integer limit macros for LP64, and the `_POSIX_` minimums; `CHAR_MIN`/`CHAR_MAX` follow the target's plain `char` |
| `<stddef.h>` | user space | `NULL` |
| `<string.h>` | user space | `memcpy`, `memmove`, `memcmp`, `memset`, `strcmp`, `strlen`, and `NULL` |
| `<stdlib.h>` | user space | `malloc`, `calloc`, `realloc`, `free`, and `NULL` |
| `<assert.h>` | user space | statement-form `assert(condition)`, disabled when `NDEBUG` is defined at the include |
| `<errno.h>` | user space | the address of the hosted `errno` cell and selected Linux error numbers, including `EDOM`, `EILSEQ`, `ERANGE`, `EINVAL`, and `ENOMEM` |
| `<math.h>` | user space | `HUGE_VAL`, `HUGE_VALF`, `INFINITY`, `NAN`, `isfinite`, `isinf`, `isnan`, `fabs`, and `fabsf` for binary32 and binary64 |
| `<stdio.h>` | user space | opaque `FILE` and the hosted `stdout` handle |
| `<stdarg.h>` | user space | the `va_list` type only, so prototypes that take one parse; `va_start`, `va_arg`, `va_copy` and `va_end` are not provided, since variadic bodies are not modeled. Calls to a variadic function are modeled by its contract; see [variadic calls](#variadic-calls) |
| `<sys/types.h>` | user space | `ssize_t` and `off_t`, both `long` on LP64 |
| `<unistd.h>` | user space | `ssize_t`, `off_t`, `pid_t`, and `STDIN_FILENO`, `STDOUT_FILENO`, and `STDERR_FILENO` |
| `<pthread.h>` | user space | the modeled pthread subset; see [the modeled binding](#conditional-modeled-pthread-binding) |
| `<stdatomic.h>` | user space | the one-shot publication subset; see [publication](#one-shot-releaseacquire-publication) |

Any other system include is refused. The kernel target refuses the hosted
headers, since kernel code uses its own.

An enabled `assert` evaluates its operand once and the verifier requires its
failure path to be unreachable. A disabled assertion leaves its operand
unevaluated. Reinclude `<assert.h>` after changing `NDEBUG` to select the
new behavior. See the [assertion interface](../library/index.md#clickcassert).

The hosted `errno` macro uses the glibc `__errno_location` ABI. The contract
guarantees a nonnull address. Proofs of reads and writes through that address
need a model of the calling thread's cell. See the [errno
interface](../library/index.md#clickcerrno).

A call to one of these library functions is checked against Click's
specification of the function, which binds by its name. A program may also
declare the function itself (C11 7.1.4p2), as in `void *malloc(unsigned long
size);`, but only with a type compatible with the library's prototype (C11
6.7.6.3p15): a parameter's own qualifiers do not matter, a pointee's
qualifiers and plain `char` do, and `unsigned long f();` without a prototype
needs only the library's result type. Click refuses an incompatible
declaration such as `int strlen(int s);` and names both types; GCC and Clang
reject it when the header is included and Clang warns otherwise
(`mdtests/a_library_function_redeclared_with_an_int_parameter_is_refused.md`,
`mdtests/a_compatible_redeclaration_of_strlen_binds_its_contract.md`).
Click also refuses a program's definition of one of these functions with
external linkage: the name is reserved for the library (C11 7.1.3), and GCC
and Clang compile calls to it as calls to the library's function, folding
`strlen("abc")` to 3 whatever the program's body says. Both targets compile
hosted, without `-ffreestanding` or `-fno-builtin`, so the same holds for
kernel code: Linux builds its own `lib/string.c` freestanding, which no Click
target models
(`mdtests/a_kernel_target_definition_of_strlen_is_refused.md`,
`mdtests/a_kernel_target_incompatible_declaration_of_strlen_is_refused.md`).
A global with external linkage may not be named after one of these functions, one
that compilers call themselves, or `stdin`, `stdout` or `stderr`: the linker
would bind another file's use of the library's symbol to the object
(`mdtests/a_global_named_strlen_is_refused.md`). A `static` one is accepted,
except `memcpy`, `memmove`, `memset` and `memcmp`.
The same refusal covers an external definition with the name and type of
another library function that GCC or Clang knows, such as `abs`, `isdigit`,
`isnan`, `floor`, `atoi`, `remove`, `access` or `rewind`. The compiler replaces
some calls with its own code. For others it assumes the library function's
behavior: a call to `int remove(struct node *)` in another file is compiled as
one that changes nothing through its pointer. The type is the machine type, so
`struct node *` counts as `const char *`, and a struct passed or returned by
value counts as anything it could be passed as. The list is in
`src/languages/c/syntax/compiler_builtins.rs`
([how it was measured](../../internals/compiler-library-names.md)).
A function of the same name at another type, such as `long remainder(long, long)`
or `int remove(struct node *, int)`, is the program's own. The exceptions,
refused at any type, are `exit`, `_exit`, `_Exit` and `abort`, and the functions
compilers call themselves: `puts` and `putchar` in place of some `printf` calls,
`fputc`, `fputs`, `fwrite`, `strcpy`, `bcmp`, `calloc` and `strlen`. There is no
setting for a unit built with `-fno-builtin`, so C code that implements these
functions, as a C library does, verifies only under other names
(`mdtests/an_external_definition_of_abs_is_refused.md`,
`mdtests/an_external_definition_of_isinf_is_refused.md`,
`mdtests/an_external_definition_of_isnan_is_refused.md`,
`mdtests/a_function_named_remove_at_the_library_type_is_refused.md`,
`mdtests/a_function_named_remove_at_another_type_verifies.md`,
`mdtests/an_abs_of_a_struct_is_refused.md`).
Click verifies a `static` function of the same name as the program's own, whose
calls execute its body (`mdtests/a_program_definition_of_strlen_is_refused.md`,
`mdtests/a_static_function_named_strlen_is_the_programs_own.md`). GCC compiles
it so. Clang at `-O1` and above can still compile calls to a `static` function
such as `floor`, `sqrt`, `abs` or `strlen` as the library's, so build that file
with `-fno-builtin` under Clang.

A `static` `memcpy`, `memmove`, `memset` or `memcmp` is refused. GCC and
Clang call these for ordinary object copies, clears and comparisons, even with
`-ffreestanding` or `-fno-builtin`, and in that file the calls reach the
`static` body (`mdtests/a_static_memcpy_is_refused.md`,
`mdtests/a_static_memset_is_refused.md`).

The modeled `memcpy`, `memmove`, `memcmp` and `memset` take native object
pointers through their `void *` parameters without source-level byte casts. Lowering supplies
the byte view their contracts use, retaining pointer provenance, subobject
bounds and qualifiers. For example, `memcpy(&out, &value, sizeof(out))` copies
a scalar's representation directly (`mdtests/memcpy_typed_scalar_arguments.md`).

Taking `&p` for a pointer parameter `p` selects its local pointer slot.
`memcpy(&copy, &p, sizeof(copy))` preserves the pointer's declared target,
bounds and allocation identity. The caller still needs permission to read
the target. Overwriting `p` through `&p` changes the parameter inside the
function. Copying only part of the pointer into an unwritten slot leaves
no usable pointer there. See `mdtests/memcpy_record_pointer_parameter.md`
and `mdtests/memcpy_partial_record_pointer_parameter.md`.
The ordinary ownership, initialized-source, separation and destination-write
requirements still apply.

A [compiler import](../cli/capture.md#clicks-system-headers) searches the same
headers, with the same text, in the place of the C library's: after the
project's `-iquote`, `-I`, and `-isystem` directories, as GCC orders them. It
refuses `<pthread.h>` and `<stdatomic.h>`, whose runtime does not accept
compiler-imported sources, and names any other standard C or POSIX header it
refuses. The headers carry no contracts: a call is checked against Click's
contract for the function's name, whichever declaration the compiler selected,
and that declaration must be compatible with the library's, as above.

## Generic resources

A Click sidecar can declare `resource buffer<T>(p: T*)` and use it with
several C pointer types. Write the type argument explicitly at each use.
For example, `buffer<int32>(p)` expects an `int32*`. In the resource body,
`sizeof(T)` and `alignof(T)` use the layout of the selected type.
A body can also pass `Option<T>` to a child resource. The
[nested ticket example](https://github.com/clicklang/click/blob/master/mdtests/generic_resource_composition_c.md)
opens a cell at `int` and returns the memory permission and the
`ticket<Option<int32>>` separately.

The [optional pointer example](https://github.com/clicklang/click/blob/master/mdtests/c_generic_resources_optional_pointer.md)
uses null for an empty slot. For a non-null pointer, the resource owns the
allocation and the value it points to. The slot and the pointee have
separate permissions. Both versions of insert own the slot through
`owns *s`.

- An owning insert consumes `buffer<int32>(p)` and produces
  `buffer<int32>(*s)`. Taking the pointer transfers the resource to the
  result. Destroying a populated slot frees the allocation.
- A borrowing insert uses `views buffer<int32>(p)`. The caller retains
  ownership. Clearing the slot leaves the caller responsible for freeing
  the allocation. Click rejects [freeing through a view](https://github.com/clicklang/click/blob/master/mdtests/c_generic_resources_borrow_free.md).

## Program-entry static ownership

A definition of parameterless `main` in the selected C sources is verified
as program startup. Its entry state owns each defined writable static object
once, at its C-initialized value, and has read-only views of const objects.
This includes file-scope objects, function-local statics, and storage in
data-only translation units. Repeated external declarations share storage;
private objects retain translation-unit or function-qualified identities.

The permissions use the existing typed memory ranges, with byte ranges for
padding and opaque union storage. This does not introduce cross-width
ownership conversion or a module concept. With no explicit effect clause,
the startup frame permits writes to its writable static storage; explicit
effect clauses may restrict that frame.

Startup proofs require no parameters or preconditions. They are
not reusable function contracts: an ordinary call to `main` cannot assume
startup values or receive fresh permissions. Click does not model
`argc`/`argv`, constructors before main, or separate library-initialization
proofs. Owned global ranges can be folded into named resources and transferred
through helper contracts. Resource tactics retain the current function's
static bindings, including parameter shadowing; unfolding scalar ranges keeps
their declared signedness and width. The unchanged pcg-c-basic wrappers over
their private `pcg32_global` verify in `examples/pcg/pcg-basic/`, and a separate
client of them in `examples/pcg/pcg-client/`.

See `mdtests/program_entry_static_ownership.md` for ownership transferred
through two calls to a pointer-taking helper without resetting the state.

## Supported types

- `int32`
- `uint8`
- `char`, an eight-bit C type distinct from both `signed char` and
  `unsigned char`, with scalar, pointer, pointer-cell, and array forms. Its
  values are unsigned on the kernel target and signed on the user-space
  target
- `int8`/`signed char`/`int8_t`, a signed byte with range `-128..127`
- `int16`/`short` and `uint16`/`unsigned short`
- `uint32`
- `int64`/`long`/`long long` and `uint64`/`unsigned long`/`unsigned long long`.
  `long` and `long long` share the 64-bit representation but, as in GCC and
  Clang, are distinct, incompatible C types: their values convert implicitly,
  but `long *` and `long long *` (of either signedness) do not convert without
  a cast, a cast between them retypes the pointee and is refused, pointers to
  them compare after only a warning in GCC and Clang and so compare in Click
  (`mdtests/long_and_long_long_pointers_compare_after_a_warning.md`), and
  declarations, function pointer types, and library prototypes that differ only
  in rank conflict. A function head restates its C declaration and keeps the
  rank, so a `long long` function's head writes `long long`
  (`mdtests/a_function_head_keeps_the_c_long_long_rank.md`); in a head,
  `int64` and `uint64` are `long` and `unsigned long`. A Click `int64` or
  `uint64` in a specification position specifies either.
  See `mdtests/long_and_long_long_values_convert_implicitly.md` and
  `mdtests/a_long_pointer_does_not_initialize_a_long_long_pointer.md`.
- C `_Bool` and the modeled `stdbool.h` name `bool`; both denote Click's
  logical `Bool` and use one-byte storage whose byte is `1` or `0` (see
  Boolean objects below)
- `float` (IEEE-754 binary32) and `double` (IEEE-754 binary64) as typed value
  types with width-preserving arithmetic, comparisons, and conversions
- Standard names for the modeled integer types: under the supported LP64
  ABI, `signed char` and `int8_t` map to `int8`; `int`, `signed int`, and `int32_t` map to `int32`; `short`, `signed short`, and
  `int16_t` map to `int16`; `unsigned char` and `uint8_t` map to the one-byte
  `uint8`; `unsigned short` and `uint16_t` map to `uint16`; `unsigned int` and
  `uint32_t` map to `uint32`; `long`, `long long`, and `int64_t` map to
  `int64`; `ssize_t` also maps to `int64`; `unsigned long`, `unsigned long
  long`, `uint64_t`, `size_t`, and `uintptr_t` map to `uint64`. As C types,
  `size_t` and `uintptr_t` are `unsigned long` on both targets.
  `ssize_t` is `long` on both targets. The names `int64_t` and
  `uint64_t` are `long` and `unsigned long` in user space (glibc) and `long
  long` and `unsigned long long` on the kernel target, whose `s64`/`u64` they
  follow. See `mdtests/size_t_and_int64_t_are_long_types_in_user_space.md`
  and `mdtests/int64_t_is_long_long_on_the_kernel_target.md`.
  A pointer can round-trip through `uintptr_t` using the existing pointer
  and integer casts. See `mdtests/c_uintptr_t_pointer_round_trip.md`.
  C and Click accept valid contiguous standard integer specifiers in any
  order: `long unsigned int` and `int unsigned long` both mean `uint64`.
  `short`, `long`, and `long long` accept an optional `int`; bare `signed`
  and `unsigned` mean `int32` and `uint32`. Duplicate and conflicting
  specifiers are rejected. These rules also apply in typedefs, casts, and
  `sizeof`, but do not permit appending specifiers to typedef names or
  fixed-width aliases. See `mdtests/c_integer_trailing_int.md` and
  `mdtests/c_integer_specifier_order.md` for promotion and width checks.
- The modeled `<stdbool.h>` header defines `true` and `false` as 1 and 0. Click
  also understands `bool`, `true`, and `false` directly. The `true` and `false`
  constants are fallbacks when no ordinary C declaration binds that name;
  explicit macros expand before parsing.
  These fallback constants apply in C source. In contract expressions `true`
  and `false` are Click's `Bool` literals; a `bool` is compared with them or
  written as a claim on its own, and `1` or `0` against a `bool` is refused
  (write `flag as int32 == 1`). Other unbound value names in `requires` and `ensures` are
  also refused during declaration checking, before any proof runs.
- `void` as a function return type
- `void*` and `const void*` as opaque object pointers. They preserve pointer
  identity, provenance, nullness, and qualification, but have no modeled
  pointee width.
- `void **` as a typed pointer to an eight-byte `void *` cell; the current
  pthread declaration probe uses only a null `void **` join-result argument.
- Data pointers for all modeled scalar widths, including `int8*`, `int16*`, `uint16*`,
  `int32*`, `uint8*`, `uint32*`, `int64*`, `uint64*`, `float*`, and `double*`.
- Pointer-to-pointer forms for all modeled scalar widths, such as `int32**`
  and `uint64**`, including `float**` and `double**`.
- Pointer-to-pointer forms for named struct pointers, such as `struct node**`.
  Reading the eight-byte cell through a `struct node **` produces a
  `struct node *`. The pointee type includes the tag even if the definition
  is still incomplete. Assigning a pointer to another struct through this
  cell fails type checking. A global, a field or a function result preserves
  the same type.
- Function parameters written as a modeled scalar array, such as `int16 p[]`,
  `uint32 p[3]`, `uint64 p[]`, or `double p[]`, plus pointer arrays such as
  `int64* p[]`, lowered like C array parameters to pointers.
- Local fixed-size scalar arrays of every modeled width, including
  `int32 a[3];`, `int32 matrix[3][4];`, `uint64 values[2];`, and
  `double samples[2];`. Fixed pointer arrays such as `int *slots[2]` are
  supported in local, static, and file-scope storage and as struct fields.
  For supported arithmetic element types, a local `const` array accepts
  explicit or inferred bounds and positional runtime initializers without
  calls, updates, or references to the array under construction. Omitted
  elements are zero-filled. The stored elements are read-only through aliases,
  including pointers produced by casts that drop `const`.
<!-- verified-example: mdtests/c_const_automatic_array.md -->
<!-- verified-example: mdtests/c_const_automatic_array_cast_write.md -->
- `const` on a pointed-to struct: `const struct h *h` makes every member of
  `*h` read-only, including struct members and the elements of array members,
  but not what a pointer member points to, so `*(h->q) = r` is accepted.
<!-- verified-example: mdtests/a_struct_is_assigned_through_a_pointer_in_a_const_struct.md -->
- Fixed-dimensional local arrays of copyable structs with nested positional
  element initializers and integer array-element designators at each dimension;
  omitted fields and elements are zero-filled.
- One-dimensional function parameters declared as arrays of supported structs;
  these decay to pointers while retaining the ABI-sized struct stride.
- Modeled function-pointer fields, such as `int32 (*compare)(int32, int32)`,
  in both pointer-backed and by-value structs. Click retains the callback
  signature and LP64 pointer slot in field metadata; a compatible concrete
  `&function` may be stored, loaded into a local callback, dispatched, or
  called directly as `p->callback(args)`. A named Click contract can authorize
  an abstract value loaded from a struct field. [Struct subset](#struct-subset)
  covers by-value copies and `static const` callback tables.
- Copyable struct values whose fields are `int8`, `int16`, `int32`, `uint8`, `uint16`,
  `uint32`, `int64`, `uint64`, `float`, `double`,
  named enum fields, modeled data pointers, modeled function pointers,
  fixed-dimensional scalar or pointer
  arrays, recursively embedded copyable structs, fixed-dimensional arrays
  of such embedded structs, or a named read-only union field; parameters,
  locals, assignments, and returns use
  independent address-backed copies.
- Named unions whose members are `int32`, `uint8`, or modeled pointer fields;
  they are embedded in structs and accessed through read-only member loads.

Pointers are semantic objects with address bases and address offsets.
They are not modeled as `int32` values. The current target layout assumes
8-byte pointer objects.

An opaque object pointer such as `void *key` or `const void *key` preserves the
same provenance-carrying pointer identity as a typed object pointer while it
crosses a generic boundary. Object-pointer assignment, parameter passing,
return, equality, null checks, implicit assignment from `void *` to a named
struct pointer, and explicit casts between `void *` and a modeled
object-pointer type are supported; casts preserve the pointer's
qualification metadata. An opaque pointer cannot be dereferenced, indexed,
or used in pointer arithmetic, and it does not create an ownership or memory
view. Convert it to a modeled typed pointer before accessing an object. A
sidecar contract describes the object such a parameter carries by casting the
parameter, `argument as (struct name *)`, in its clauses; see
[contract pointer casts](index.md#old).
Function pointers are not object pointers, so a `void *` position does not
change a callback's signature. Opaque-pointer fields are not supported;
the `void **` declaration form does not itself specify what an
external call may write through such a pointer.

<!-- verified-example: mdtests/c_void_pointers.md -->
<!-- verified-example: mdtests/c_void_pointer_operations_rejected.md -->
<!-- verified-example: mdtests/c_void_pointer_callback_rejected.md -->

Click accepts top-level aliases for modeled scalar and struct types, such as
`typedef int32_t index_t;` and `typedef struct item item_t;`. The latter can
be used as `item_t*` or as a copyable struct value under the field restrictions
below.

A function head, verified or `extern`, may write a typedef name of a verified
source for the type it stands for: `u32 twice(u32 n)`, `int node_value(node_t
*node)`, or an anonymous struct's alias, `const point_t *point`. The head
still has exactly the declaration's types, so an alias of `long long` does not
restate a `long`. A pointer alias, `typedef struct node *node_ptr;` or
`typedef const int *int_view;`, stands for its pointer type, and a `const`
written before it qualifies the pointer itself, as in C: `const node_ptr` is
`struct node *const`. A parameter of a function-pointer alias is written
with the alias, `int apply(unary f, int x)` for `typedef int (*unary)(int);`,
and has the alias's exact signature. A function-type alias
(`typedef int unary(int);` or `typedef int (unary)(int);`) can declare a
function at file scope. For example, `static unary inc;` declares
`static int inc(int);`. The function definition still writes the return
type and parameter list. A pointer to the function type uses an explicit
star, as in `int apply(unary *f, int x)`, in C declarations and function heads.
The C frontend reuses the callback signature for
fields, parameters, and locals declared through the alias.
<!-- verified-example: mdtests/c_function_typedef_prototype.md -->
A parameter of a scalar array alias is
written with the alias, `int first(triple values)` for `typedef int
triple[3];`, and means `int values[3]`: C passes it as a pointer to its
first element, and the alias's length bounds the bytes the head declares.
The C front end adjusts such a parameter to a pointer whether the source
writes the alias or the array declarator, so either head form restates
it. A head writes the C type of a union, volatile or aligned alias, of an
array or function-pointer alias anywhere but as a parameter's whole type,
and of a name two verified sources alias to different types. A standard name such as `size_t` or `uint32_t` keeps its
meaning even when a source typedefs it, so a source `typedef` that gives one
another type is refused. A C object, function or enumeration constant hides a
type name of the same spelling, as in C. A specification position writes
Click's type, not a typedef name. See
`mdtests/a_function_head_writes_the_source_typedef_names.md`,
`mdtests/a_head_typedef_keeps_its_long_long_rank.md`,
`mdtests/a_function_head_writes_pointer_typedef_names.md`,
`mdtests/a_function_head_writes_function_pointer_typedef_names.md`,
`mdtests/a_function_head_writes_array_typedef_names.md`,
`mdtests/c_typedef_array_parameter_is_adjusted_to_a_pointer.md`,
`mdtests/c_object_hides_a_type_name.md`,
`mdtests/c_typedef_of_a_library_type_name_rejected.md` and
`mdtests/a_specification_writes_click_types_not_typedef_names.md`.

The GNU `__extension__` marker before a file-scope declaration suppresses a
compiler diagnostic. It does not change the declaration's type, layout, or
supported semantics.

An incomplete struct tag may appear behind a pointer typedef and in ordinary
and callback signatures. Click retains the tag's identity. Field access,
`sizeof`, and by-value use still require a complete definition.

Function-pointer typedefs, such as `typedef int (*callback_t)(int);`, retain
checked signatures through further aliases, parameters, automatic locals, and
struct fields. Signatures preserve scalar widths, struct pointee identity, and
pointee constness. Assignments, initializers, and calls reject incompatible
targets. Callback arrays, global/static callback objects, functions returning callbacks,
nested callback signatures, and enum/union/volatile callback signatures remain
unsupported; their metadata is never discarded to admit a declaration.

<!-- verified-example: mdtests/c_callback_typedef_dispatch.md -->

Anonymous struct definitions are also accepted in a typedef, such as
`typedef struct { int values[2]; } pair;` or
`typedef struct { int value; } *item_pointer;`. They use the same field,
alignment, and copy rules as named structs. Each anonymous declaration has
its own private identity within its translation unit; aliasing that typedef
preserves the identity and does not introduce a `struct pair` tag. Separate
anonymous declarations are not interchangeable. Anonymous unions in typedefs
or in named struct members retain their nominal identity and ABI layout. Inline
tagged definitions in typedefs have the same support. See [Struct subset](#struct-subset)
for member expressions. Multiple typedef declarators remain unsupported, and Click
sidecars read typedef names only in function heads.
See `mdtests/c_anonymous_struct_typedef.md` and `mdtests/c_inline_union_member_layout.md`.

GNU integer typedef attributes `mode(word)` and `__mode__(__word__)` select
64-bit machine-word storage on both supported x86-64 targets. Signedness and
qualifiers remain those of the underlying ordinary integer type. The parser
applies that width to parameter types, object size, and aggregate layout;
it does not discard the attribute. Other modes and attributes on pointers,
arrays, enums, aggregates, floating-point types, or `_Bool` are refused.

The exact compiler builtin `__builtin_va_list` may be retained in typedef aliases
and otherwise unused body-less prototypes. This is declaration-only syntax;
it grants no layout or call ABI. Storage, casts, `sizeof`, function definitions,
calls and function-address uses involving that type remain unsupported. Explicit
`&function` and implicit function decay enforce the same declaration checks.

Unused prototypes may also mention `long double` in return and parameter
positions. The adapter retains those type identities, but grants no callable
extended-precision ABI. Their definitions, calls, and function addresses are
rejected. This does not admit automatic `long double` values or arithmetic.

The accepted standard scalar type names alias the existing Click's C type model,
except that plain `char` retains its distinct C type identity. `signed char`
is modeled separately as `int8`. Where plain `char` is signed it has `int8`'s
values and representation without becoming `signed char`.

Click accepts what GCC and Clang accept by default, not the letter of C11,
with the meaning they give it. Integer conversions follow that rule. A
conversion to an unsigned type reduces the value modulo 2^N (C11 6.3.1.3p2),
and a conversion to a signed type that cannot represent the value reduces it
modulo 2^N into the type's range, GCC's documented implementation-defined
result: `(signed char)200` is -56, `(unsigned char)300` is 44, `(int)` of a
`long` keeps the low 32 bits, and `(long)` of an `unsigned long` reads the same
64 bits as signed. Initializations, assignments, returns, call arguments, and
casts all convert this way and owe no range
(`mdtests/int8_conversion_wraps_modulo_256.md`,
`mdtests/uint8_conversion_wraps_modulo_256.md`,
`mdtests/int16_conversion_wraps_modulo_65536.md`,
`mdtests/uint16_conversion_wraps_modulo_65536.md`,
`mdtests/int32_conversion_from_a_long_wraps_modulo_2_to_the_32.md`,
`mdtests/int32_conversion_from_an_unsigned_long_wraps_modulo_2_to_the_32.md`,
`mdtests/int64_conversion_from_an_unsigned_long_wraps_modulo_2_to_the_64.md`).
Signed overflow in arithmetic remains undefined behavior and is refused.
A conversion is its operand when the operand is inside the destination range;
see [Supported expressions and statements](#supported-expressions-and-statements)
for how proofs use that.
A cast written in a Click specification is the same conversion: `x as uint8` is
`x` modulo 256 there too. A specification states a checked conversion, which
owes the destination range, with `to_uint8(...)` and its relatives.

An uncast conversion between pointers to distinct one-byte character types,
`char *`, `signed char *` (`int8 *`), and `unsigned char *` (`uint8 *`), with
otherwise allowed qualifiers, is only a `-Wpointer-sign` warning there, so
Click accepts it in a return, an initialization, an assignment, a call argument
(including a `static inline` callee's), and the operand of a comparison, where
the warning is `-Wcompare-distinct-pointer-types`. Each is lowered exactly as
the explicit cast to the destination type and reads the same bytes: a `uint8 *`
passed as a `char *` reads the byte `0xC8` as `-56` where plain `char` is
signed (`mdtests/a_uint8_pointer_passed_as_a_char_pointer_reads_signed_bytes.md`,
`mdtests/a_char_pointer_assigned_to_an_unsigned_char_pointer_reads_unsigned_bytes.md`).
A converted pointer keeps its `const` view, so discarding `const` is still
refused. Conversions GCC and Clang refuse stay refused: pointers to character
pointers such as `char **` to `unsigned char **`
(`mdtests/a_char_pointer_pointer_is_not_converted_to_an_unsigned_char_pointer_pointer.md`),
`?:` arms of different character pointer types, whose common type would be
`void *`, the subtraction of such pointers, and conversions between a
character pointer and a pointer to a wider integer type.

The same holds for the signed and unsigned integer types of one wider width:
`short *` and `unsigned short *`, `int *` and `unsigned int *`, and `long *`
and `unsigned long *`. GCC and Clang convert between them with only a
`-Wpointer-sign` warning, and C11 6.5p7 lets the signed or unsigned type
corresponding to an object's type access it. Click accepts the conversion,
uncast in the positions above or as an explicit cast, at one level of
indirection. A load reads the cell's bits in its own signedness, so the `int`
`-1` reads as `4294967295` through an `unsigned int *`; a store through either
pointer writes the bits a later read of the object sees; and a contract stated
over `int32` cells accepts a pointer to `uint32` cells
(`mdtests/integer_pointers_of_either_signedness_read_the_same_bits.md`).
Pointers to such pointers, `?:` arms of the two types, and their subtraction
stay refused as in GCC and Clang
(`mdtests/an_int_pointer_pointer_does_not_convert_to_an_unsigned_int_pointer_pointer.md`),
and a conversion between integer pointers of different widths, such as `int *`
to `short *`, is a retyping object-pointer cast, which Click does not support
(`mdtests/a_short_pointer_is_not_a_view_of_an_int.md`). `long` and
`long long` are distinct types of one width, so `long *` and
`unsigned long long *` differ in more than signedness and do not convert.

An integer constant expression converted to an integer type that cannot
represent it, such as `unsigned char c = -56;` or `signed char c = 200;`, is at
most a `-Woverflow` or `-Wconstant-conversion` warning in GCC and Clang, which
reduce the value modulo 2^N into the type's range: C11 6.3.1.3p2 defines this
for an unsigned type, and GCC defines the implementation-defined signed
conversion the same way. Click converts such a constant identically in a
static, automatic, or array initializer, an assignment, a store, an explicit
cast, a `return`, and a call argument: `unsigned char c = -56` holds 200,
`short s = 40000` holds -25536, and plain `char c = -56` holds 200 in the
`kernel` mode
(`mdtests/an_out_of_range_integer_constant_converts_modulo_its_destination_width.md`,
`mdtests/a_negative_char_constant_is_unsigned_on_the_kernel_target.md`).

The character pointer types `char *`, `signed char *`, and `unsigned char *`
convert to one another by an explicit one-level cast, which C11 6.3.2.3p7 and
6.5p7 allow: a character type may read any object's bytes. A byte has one
value in memory, its unsigned value; a `signed char` read of it is that
value's two's-complement reinterpretation, so the reads agree
(`mdtests/userspace_character_pointer_casts_read_the_same_bytes.md`,
`mdtests/a_signed_read_of_a_byte_follows_from_its_unsigned_read.md`).

Direct and callback function returns may be pointers to const-qualified data, including
`const char *`. Qualification is retained across definitions, prototypes,
sidecars, external contracts, and calls. Implicit const removal is rejected.
Callback signatures retain pointee const on both returns and parameters;
incompatible qualified signatures cannot be assigned or used interchangeably.
Ordinary function declarations and definitions likewise require matching
pointee qualification on pointer parameters.
Const results permit reads when the contract supplies the necessary memory
access, but cannot be written through or implicitly converted to writable views.
Top-level const return qualifiers remain unsupported.

A declaration records only the immediate pointee's const qualification. A
qualifier deeper than that, as in `const char *const *units`, is accepted and
changes no behavior. Each pointer stored in a cell keeps its own pointee
qualification, and that qualification governs writes through it
(`mdtests/string_get_size_unit_tables_are_static_string_pointer_tables.md`).
Click does not refuse a conversion that adds a deeper qualifier, although C
requires a cast for one.

An array parameter adjusts to a pointer to its first element. For example,
`struct node *children[2]` has type `struct node **`, and
`struct node *const children[2]` makes the slots read-only. Click rejects
`const struct node *children[2]` because adjustment would push the qualifier
beyond the first pointer level.

<!-- verified-example: mdtests/array_of_node_pointers.md -->
<!-- verified-example: mdtests/const_callback_return.md -->
<!-- verified-example: mdtests/const_callback_contract.md -->
<!-- verified-example: mdtests/const_callback_field.md -->
<!-- verified-example: mdtests/const_pointer_cast.md -->
<!-- verified-example: mdtests/const_pointer_cast_write_rejected.md -->
<!-- verified-example: mdtests/const_parameter_signature_mismatch.md -->
<!-- verified-example: mdtests/const_parameter_click_signature_mismatch.md -->

Pointer casts to a const-qualified pointee destination, including
`(const char *)p`, preserve the pointer's identity and add a read-only view.
As in C, the result of an explicit pointer cast has exactly the destination's
pointee qualification, so `(struct node *)p` with `p` a
`const struct node *` yields a writable view of the same pointer. Implicit
conversions never drop `const`: initializing, assigning, returning, or
passing a pointer to const where a pointer to non-const is expected is
rejected. Dropping the qualifier does not make const storage writable. A
store into a const object (a const global, table, or aggregate, a
function-local `static const` object, or a string literal) is undefined
behaviour whatever the pointer's qualification, and no owned footprint may
cover such storage. A write through a cast pointer to storage that is not
itself const needs ordinary write authority, as any other store does. See
`mdtests/c_const_cast_storage_writes_rejected.md` and
`mdtests/c_const_cast_owned_write.md`.
Top-level const pointer casts remain unsupported because Click does not represent
qualifiers on a pointer rvalue itself. The one volatile exception is a
pointer-cell view such as `(int32 * volatile *)p`: the immediate pointee cell
is marked volatile for sequential loads and stores, while the `int32` storage
reached through that cell is not. The same holds for a struct-pointer cell:
`(struct node **)&parent->left` and `(struct node * volatile *)&parent->left`
point to the field's pointer cell, so a store through the cast, as in
`*(volatile typeof(parent->left) *)&(parent->left) = value;` (what the Linux
`WRITE_ONCE` macro expands to), writes that cell and needs the cell's write
authority. A cast that would view the cell at another type, such as another
struct's pointer or an integer, is rejected as a retyping cast. See
`mdtests/c_pointer_cell_cast_store.md`. Explicit unqualified `char *` to `unsigned
char *` casts and the reverse remain supported. Other casts between modeled
typed object pointers are unsupported; identity casts preserve the source
pointer type.

An enumeration's objects have its compatible type, as GCC and Clang choose
it: `uint32` when no value is negative and `int32` otherwise
(`mdtests/an_enum_with_no_negative_value_is_unsigned.md`,
`mdtests/an_enum_with_a_negative_value_is_signed.md`). Enum fields, parameters,
return values, and locals take that type, and a sidecar writes them with it. A
range neither type holds is refused. Its constants are `int32` when every value
fits `int`, and otherwise have the enumerated type, as C23 6.7.2.2p15 and GCC 13
type them; Clang 18 keeps the fitting constants `int`. A value above `INT_MAX`,
such as Linux's `STRING_UNITS_NO_BYTES = BIT(31)`, is accepted when no value is
negative (`mdtests/enum_parameters_locals_and_constants_above_int_max.md`).
Click preserves the enum name and enumerator values in imported metadata, and
named enumerators such as `PACKET_READY` lower to their values in C expressions
and by-value copies. Anonymous enumerations, including one a typedef defines
(`mdtests/a_typedef_may_define_an_anonymous_enum.md`), are supported. Fixed-size
arrays of enum values in automatic local storage, including multidimensional
arrays and typedef-named enums, use the compatible integer element type
(`mdtests/c_local_enum_arrays.md`); their initialization and bounds checks are
the same as for integer arrays. Pointers to enum values, enum arrays in other
storage classes or record fields, `static` enum locals, and enum types in
callback signatures are not supported.

## Floating-point boundary

Click models `float` as an IEEE-754 binary32 payload and `double` as an IEEE-754
binary64 payload. Slices 1 through 5 support their declared widths and LP64
alignment, parameters, locals, struct fields, arrays, allocation, typed
loads/stores, value-preserving copies, unary negation, exceptional constants,
classification predicates, C/IEEE comparisons, constant scalar conversions,
and same-width `+`, `-`, `*`, and `/`.

Decimal floating literals are converted to the declared binary format and
stored without being lowered to integers or mathematical reals. Conversion
uses round-to-nearest, ties-to-even in integer space, independent of the host
floating-point mode. The source-level constants `INFINITY` and `NAN` denote
canonical binary64 values; `INFINITYF` and `NANF` provide the corresponding
binary32 values. These constant conveniences do not override declared C
identifiers: a parameter, local, global, enumerator, or function with one of
these names keeps its declared meaning. Explicit macros expand before parsing,
and ordinary identifiers surviving compiler preprocessing retain their bindings.

<!-- verified-example: mdtests/c_constant_identifier_parameter.md -->
<!-- verified-example: mdtests/c_constant_identifier_false_contract.md -->

The builtins `isfinite`, `isinf`, `iszero`, `issubnormal`, and
`isnan` classify a float or double expression and return `int32`; constant
arguments fold immediately and symbolic arguments become checked path
conditions. Hexadecimal
floating literals and unsupported suffixes are rejected with a source-positioned
diagnostic. On the selected x86-64 targets, `long double` has a 16-byte,
16-aligned opaque ABI slot for `sizeof` and aggregate declarations. Its value
operations remain unsupported rather than being silently treated as `double`.
The source expander likewise rejects
floating-point environment directives such as `#pragma STDC FENV_ACCESS ON`.

With the modeled `<math.h>`, `INFINITY` and `NAN` are C `float` expressions,
`HUGE_VAL` is `double`, and `HUGE_VALF` is `float`. Its `isinf` macro preserves
the glibc result of `1` for positive infinity, `-1` for negative infinity, and
`0` otherwise. See the [math interface](../library/index.md#clickcmath).

The value model is explicit and target-bound. `float` is IEEE-754 binary32
with four-byte size and alignment, and `double` is IEEE-754
binary64 with eight-byte size and alignment under Click's LP64 ABI. Arithmetic
operations use round-to-nearest, ties-to-even at the declared result type.
Constant arithmetic is folded in integer space; symbolic arithmetic remains a
typed, checked operation term until its operands are known. Alternate
rounding modes, `fenv` access, traps, excess precision, decimal floating point,
and compiler-specific extended precision are unsupported. Build such C with
`-ffp-contract=off`, so that the compiler rounds each operation too
([optimizer promises](../cli/capture.md#optimizer-promises)).

The model distinguishes finite values, signed zero, infinities, and NaNs;
copies preserve the value representation. Click gives a NaN that an operation
produces one fixed bit pattern (`0x7ff8000000000000` for `double`), but real
compilers and processors differ in its sign and payload, so do not rely on a
claim about the bits of a NaN result, `==` between floats included; `isnan` of
the result is reliable. As in C/IEEE arithmetic, `+0 == -0`, an
ordered comparison with a NaN is false, and `!=` with a NaN is true.
Click propositions use `ieee_eq(a, b)` for C equality and `a == b` for exact
representation equality between same-width floats. IEEE
overflow and floating division by zero produce their specified infinity or NaN
results rather than integer-style undefined behavior. A floating-to-integer
conversion is a separate operation and is undefined for NaN, infinity, or a
value outside the destination range. Raw representation casts remain outside
the model. Constant float-to-integer casts are accepted only when the
truncated value is finite and representable; NaN, infinity, out-of-range
values, and nonconstant float-to-integer casts remain explicit
unsupported/type-error outcomes when their definedness checks are not
established; symbolic conversions carry those checks as proof obligations.

The integer constant `0`, alone or cast to `void *` as in `((void *)0)`, is
the supported null pointer constant. Click converts
it to the canonical null pointer when returning or initializing a pointer,
assigning a pointer local or field, passing a pointer argument, and comparing
a pointer with zero. Nonzero integers do not implicitly convert to pointers;
this is not a general integer-to-pointer conversion or cast facility. The
only other route from an integer to a pointer is an explicit cast of a 64-bit
value that is exactly the recorded address of an object pointer or is proven
zero by the current facts; see the pointer/integer cast entry below and the
memory model's treatment of pointer addresses.

Click follows the modeled LP64 C integer-constant rules. An unsuffixed decimal
literal has type `int32` when it fits and otherwise `int64`; an unsuffixed
octal or hexadecimal literal tries `int32`, `uint32`, `int64`, and `uint64` in
that order. `U`, `L`, and `LL` suffixes select the corresponding modeled
unsigned or 64-bit candidates. Unary `-` is applied after the positive token
has been typed, so `-2147483648` is an `int64` expression while
`-0x80000000` is an unsigned 32-bit expression with modulo arithmetic.

`sizeof` has type `size_t`, modeled as `uint64` under LP64. When both operands
of a scalar operator are arithmetic, Click applies integer promotions and the
usual arithmetic conversions before evaluating the operation. The same rule
selects and converts both arms of an arithmetic conditional expression; only
the selected arm is evaluated. When one arm is a pointer and the other a null
pointer constant, the result has the pointer's type, as in C; two struct
pointer arms must point to the same struct type. Other conditional pointer
combinations, including a struct pointer against a non-null `void *`, are
rejected with a source-positioned diagnostic. See
`mdtests/c_conditional_null_pointer_constant.md`.

A `bool` value is Click's logical `Bool`, not an integer. Assignment,
initialization, parameter passing, returns, and casts to `bool` or `_Bool`
convert an integer `x` to the `Bool` `x != 0`, exactly at every width
(`(bool)2` and `(bool)-1` are true), and a pointer to its non-null test. A
`bool` rvalue is promoted for arithmetic, comparisons, shifts, and bitwise
operators to its integer value `b as int32`, 1 when it holds and 0 otherwise;
comparisons and logical operators still produce `int32` results, and `a == b`
over two `bool`s is their logical equality. A `bool` parameter is a named
`Bool`, and each `bool` value read in C files the range of its integer
value, `0 <= flag as int32`, `flag as int32 <= 1` and `flag as int32 == 0
or flag as int32 == 1`, so a claim such as `result == 0 or result == 1`
about the promoted value needs no explicit case split. In a contract a
`bool` is a claim (`ensures result;`) or is compared with `true`, `false` or
another `bool`; its integer value is written `flag as int32`.

Boolean objects use Click's one-byte LP64 layout. A store writes the byte
`b as uint8`, `1` or `0`, and a read of a byte `β` is the `Bool` `β != 0`.
A `memcpy` straight into a `bool` object is refused
(`mdtests/a_bool_cell_is_not_copied_into_as_bytes.md`). A byte write or a copy
over a struct can leave any byte in a `bool` member, so a read owes that the
byte is 0 or 1
([the rule](../../concepts/undefined-behavior.md#a-_bool-read-owes-a-byte-of-0-or-1)). Pointers to boolean
objects and boolean pointer arithmetic are not modeled.

## Supported expressions and statements

Supported C surface includes:

- ordinary `//` line comments and `/* ... */` block comments
- decimal, octal, and hexadecimal integer literals, with the conventional
  `U`, `L`, and `LL` suffixes (including their standard combinations), and
  variables
- named enum constants from supported declarations
- negative integer literals and unary `-`; leading-zero literals use C's octal
  syntax, and the positive token's C type is retained before negation
- unary `+` for scalar expressions; the result has the promoted type of its
  operand, so `sizeof(+c)` is 4 for a `char`
  (`mdtests/unary_plus_promotes_its_operand.md`)
- scalar casts `(int8) expression`, `(int16) expression`, `(int32) expression`, `(uint8) expression`,
  `(uint16) expression`, `(uint32) expression`, `(int64) expression`, and
  `(uint64) expression`; supported widening conversions preserve the value,
  and every narrowing or signedness-changing integer conversion in C source,
  explicit or implicit, constant or symbolic, is GCC's modulo 2^N conversion
  described above and owes no range, while aggregate casts remain outside supported C. Into
  `int32` and `uint32` a 64-bit source keeps its low word, and into `int64` an
  `unsigned long` keeps its 64 bits. Into `int8`, `uint8`, `int16` and
  `uint16` from a 16-, 32- or 64-bit source the result is a typed conversion
  of the source, in the destination's range. Where the operand is provably
  inside that range (`int8`: `-128..127`, `int16`: `-32768..32767`, `uint8`:
  `0..255`, `uint16`: `0..65535`, stated in the source's own type), the
  conversion is the operand. The conversion term itself never depends on what
  the proof knows; the identity is reasoning: `normalize using` the two
  bounds, a decision that decides them, and the `signed_int32` certificate
  step `interval_narrowed_cast` (planned by `close()` and `deduce`) apply
  it, and the conversion of a known constant folds to its residue. A fact
  equating a value with a conversion whose operand the context already places
  in range, such as a callee's guarantee about a narrowed argument, also
  relates the value to the operand
  (`mdtests/an_in_range_argument_to_a_narrow_parameter_is_its_value_at_the_caller.md`,
  `mdtests/an_argument_past_the_range_of_a_narrow_parameter_is_not_its_value.md`)
  (`mdtests/uint8_narrowing.md`,
  `mdtests/a_conversion_in_range_is_its_operand_in_a_signed_certificate.md`,
  `mdtests/a_false_claim_about_a_wrapped_value_is_refused.md`). Relating a
  narrowed 64-bit value back to its source uses the range-checked
  `integer_cast_identity` rule
  (`mdtests/narrowing_from_wide_sources_into_bytes_and_shorts.md`)
- the GNU type operators `typeof(type-name)` and `__typeof__(type-name)`, plus
  their expression forms `typeof(expression)` and `__typeof__(expression)`;
  expression operands are inspected only for their modeled Click's C type and are not
  evaluated, including when they contain a call. The result preserves the
  modeled scalar or pointer type, struct-pointer tag, and supported `const`
  qualification. Unsupported or unmodeled operand types are rejected
- pointer/integer casts under the LP64 profile: `(unsigned long) p` (or any
  64-bit integer type) converts an object pointer to its address, an integer
  term that keeps the exact source pointer; `(struct T*) word` converts back
  when the word is such an address plus a tag proven zero (after masking, or
  by a fact), or zero, restoring the original pointer and its provenance.
  Tag operations `word + t`, `word | b`, `word & ~m`, and `word & m` on such
  a word are checked against the pointer's `aligned` evidence. Narrower
  integer targets, function pointers, and integers with no originating
  pointer are rejected
- object-pointer casts between a modeled typed pointer and `void *`, preserving
  the source pointer's provenance and pointer qualifiers; the opaque result
  may be compared or passed onward, but not dereferenced or used in arithmetic.
  One-level conversions between `char *` and `uint8 *` are also supported.
  Other retyping casts are rejected. The diagnostic names the target and operand
  types, including struct tags and pointer depth
- constant casts between integer, `float`, and `double` values; integer-to-float
  and float-width conversions use round-to-nearest, ties-to-even, while
  float-to-integer conversion truncates toward zero and requires a finite,
  representable source value
- same-width floating arithmetic with `+`, `-`, `*`, and `/`; operations use
  the declared result width, preserve signed zero and infinities, produce
  canonical NaNs for invalid IEEE operations, and never use integer overflow
  or division-by-zero behavior
- decimal floating literals, `INFINITY`, `NAN`, `INFINITYF`, and `NANF`, plus
  `isfinite`, `isinf`, `iszero`, `issubnormal`, and `isnan` for constant or
  symbolic float/double expressions
- ASCII byte character literals such as `'x'`, `'\n'`, and `'\0'`, with the
  simple escapes `\a`, `\b`, `\f`, `\n`, `\r`, `\t`, `\v`, `\\`, `\'`, `\"`, and
  `\?`, octal escapes of one to three digits such as `'\001'`, and
  hexadecimal escapes such as `'\x7f'`. A numeric escape must fit one byte.
  A character constant has type `int` and the value of a plain `char` holding
  the byte (C11 6.4.4.4p10): `sizeof('a')` is 4
  (`mdtests/a_character_constant_has_type_int.md`), and `'\377'` is 255 on the
  kernel target and -1 on the user-space target. String literals are arrays of plain `char`.
  Multi-character literals and universal character names are rejected. See
  `mdtests/c_numeric_character_escapes.md`
- signed `+`, `-`, `*`, `/`, and `%`; in a proof, `defined(a + b)` or
  `defined(a - b)` over `int32` follows from ordinary Integer range bounds.
  `close()` expands the range argument and checks the resulting domain
- `uint32` `+` and `-` with 32-bit modular results
- `uint32` `*`, `/`, and `%` with modular multiplication, unsigned division
  and remainder, and division-by-zero undefined behavior
- `int8`, `int16`, `int32`, `uint8`, and `uint16` rvalues promote to `int32` before
  arithmetic, comparisons, shifts, and bitwise operators
- `int64` and `uint64` arithmetic, comparisons, bitwise operators, and shifts
  retain their eight-byte signed or unsigned semantics; signed arithmetic keeps
  its overflow obligations and unsigned arithmetic wraps modulo 2^64. An
  `int64` addition or subtraction whose operands were widened from 32-bit
  values is defined by their source ranges alone, and constant `int64` order
  facts on the operands discharge the obligation for other operands. In a
  proof, `defined(a + b)` or `defined(a - b)` over `int64` follows from the
  same range argument; `close()` expands it to ordinary steps
- a sum of two `uint32` values widened to `int64` can be bounded using
  explicit operand bounds and ordinary Integer addition laws.
  Narrow unsigned casts retain their source range for subsequent statements
- `size_t` is the modeled LP64 `uint64` type and can be used for scalar
  arithmetic and array or pointer indices
- mixed arithmetic operands use C's integer promotions and usual arithmetic
  conversions; arithmetic conditional arms are converted to their common type
- `int32` and `uint32` shifts `<<` and `>>`; unsigned right shifts are logical,
  and shift results use the promoted left operand's type
- `uint32` bitwise `&`, `|`, `^`, and unary `~`
- `int32` bitwise `&`, `|`, `^`, and unary `~` with fixed 32-bit
  two's-complement bitvector semantics
- signed comparisons and equality, with C's precedence: `==` and `!=` bind
  more loosely than `<`, `<=`, `>`, and `>=`, so `a == b < c` is
  `a == (b < c)`
- C logical `&&`, `||`, and unary `!` with short-circuit C scalar truthiness
- the scalar ternary operator `condition ? then_expression : else_expression`
  with the usual arithmetic conversion of arithmetic arms and short-circuit
  branch evaluation; array arms, such as string literals of different lengths,
  convert to pointers to their first elements. A `&&`, `||` or ternary
  operator whose operands make steps decides which run as a region of its
  statement, `S.and(j)`, `S.or(j)` or `S.ternary(j)`, whose `.result` is its
  value (`mdtests/an_operator_value_is_named_by_its_operator.md`)
- assignment, sequencing, empty blocks, and empty `;` statements
- scalar declaration initializers such as `int32 i = 0;`, and scalar array
  initializers such as `int32 values[3] = {1, 2, 3};` or nested
  `int32 matrix[2][3] = {{1, 2, 3}, {4, 5, 6}};`
- same-type local declaration lists such as `int32 i = 0, j = 1;`, with each
  declarator lowered in source order; in any declaration list, a later
  declarator that writes another number of pointer `*`s than the first is
  refused (`mdtests/c_later_declarator_without_a_star_rejected.md`)
- function-local scalar `static` declarations and fixed or inferred
  scalar `static` arrays such as `static int32 calls = 0;` and
  `static int32 values[3] = {1, 2};`; the object is initialized once at
  program startup, retains its stable address across calls, and may be named by
  the owning function's contracts
- basic ASCII string literals with the supported escapes; each literal is a
  NUL-terminated read-only `uint8` array whose pointer can be returned,
  indexed, and passed through the existing byte-buffer interfaces
- scalar statement update sugar: `x++`, `x--`, `++x`, `--x`, `x += expr`, `x -= expr`,
  `x *= expr`, `x /= expr`, `x %= expr`, `x <<= expr`, `x >>= expr`,
  `x &= expr`, `x |= expr`, and `x ^= expr`; the same read-modify-write forms
  are supported for indexed and field lvalues such as `a[i] += expr` and
  `p->count++`, with the lvalue address evaluated once. A parenthesized
  target names the object it encloses, as in `(*count)++`, `++(*count)`, and
  `(pos) += n` (`mdtests/a_statement_may_update_a_parenthesized_lvalue.md`);
  `+=`, `-=`, and statement increment or decrement also work on a pointer
  stored in memory when its scalar pointee type is known. The update applies
  ordinary pointer arithmetic, including element scaling and one-past bounds,
  and stores the new value in the owned pointer cell
  (`mdtests/a_parenthesized_update_of_a_stored_pointer.md`).
- expression-valued prefix and postfix `++`/`--` on named arithmetic and
  typed data-pointer scalars. The update is a step of its own; prefix forms
  read the updated local, and postfix forms read the value the update
  replaced, `at(<the update's region>.entry, x)`. Updates in loop guards run
  on every condition evaluation,
  including the final false guard and a do-while `continue`. Unsigned updates
  wrap at their full native width; signed overflow remains undefined behavior.
  Pointer updates preserve struct stride and const pointee access. Reads such
  as `sum += *p++` are supported when the updated pointer is an automatic local
  whose address has not escaped. Unsequenced reads of an updated scalar,
  potentially aliasing reads through address-exposed or static pointer objects,
  and expression updates of memory lvalues remain rejected. See
  `mdtests/c_expression_updates.md`.
- simple expression-valued assignment to a modeled scalar variable or a
  nonvolatile scalar struct field, with C assignment precedence and right
  associativity. A field assignment evaluates and converts the value once,
  stores it once, and uses the converted value as the expression result. In
  `&&` and `||`, the right operand's call and store execute only when the
  operator selects that operand
  (`mdtests/c_field_assignment_in_short_circuit_guard.md`). The same
  sequencing applies in reevaluated loop guards. Other memory-lvalue and
  compound assignment expressions and assignment/read combinations in
  unsequenced operator operands or function arguments are restricted. Beside
  a chain of simple assignments `a = b = value`, the other operand may read
  named scalar locals other than the assigned ones, and nothing else (no
  load through a pointer and no call), so it cannot read or write an
  assigned variable. This covers `p->field = local = value`, whose store is
  sequenced after `value` is read whether or not the pointers alias. An
  assignment and another update of its own target with no sequence point
  between them, as in `x = x++`, is undefined in C and rejected
  (`mdtests/an_assignment_and_an_update_of_its_target_are_undefined.md`).
  When the store goes through a pointer and the updated name is a global or
  has its address taken, as in `a[n++] = v`, the two objects must be separate
  (`mdtests/assignments_with_sequenced_or_separate_updates_are_supported.md`,
  `mdtests/a_store_and_an_update_of_its_object_are_undefined.md`). An
  lvalue that reads an assigned variable, as in `p->next = p = q`, is
  undefined in C and stays rejected. See `mdtests/c_chained_assignment.md`.
  Click also accepts `p->left = p->right = value` for disjoint scalar fields
  accessed directly through the same nonvolatile pointer parameter. Its
  address must never be taken. The value may be a literal or a direct
  local read, including casts. Both stores use the inner assignment's
  converted value. See `mdtests/c_chained_member_assignment.md`.
- `if` with an optional `else`, using C scalar truthiness; each arm may be a
  single statement, so ordinary `else if` chains are accepted
- direct function-body labels and unconditional forward `goto` to them from
  the function body, an `if` arm, or inside a loop or switch. The edge skips
  intervening statements and retires the automatic objects in the scopes it
  leaves. It carries the remaining C state and resources to the named label.
  A jump out of a loop leaves directly from the body, so it owes neither a
  false test nor the invariant and measure checks of a back edge. A
  summarized `loop` proof step may still be refused when a jump and ordinary
  fallthrough are both feasible.
  A narrow natural-cycle form also permits one direct function-body label at the entry and backward
  `goto` edges to that label in its re-entered region, including edges nested
  in an `if`; the existing `loop` proof supplies that cycle's invariant and
  termination measure. Forward exits from a supported natural cycle share
  one later target label; distinct forward exit targets remain unsupported.
  Outside a natural cycle, loops and switches may come before every label.
  A forward jump may skip them or leave them for a later label. A label may
  also govern an `if` whose arms contain no labels, jumps, loops, or switches, as
  in `out: if (...) unit = "UNK"; else ...`
  (`mdtests/goto_out_may_skip_loops_that_precede_its_label.md`).
  Unknown, duplicate, general backward, and nested targets remain rejected,
  as do loops and switches after a label
  (`mdtests/goto_refuses_a_loop_after_a_label.md`). A jump cannot bypass a
  function-body local declaration. In flattened inner blocks it may skip
  scalar declarations whose storage cannot be reached through an alias.
  Multiple later labels may form an ordinary fallthrough cleanup chain; each
  release remains an explicit C statement rather than an implicit edge effect
- `switch (expression)` with a compound body whose direct labels are integer
  or character literals and at most one `default`; execution starts at the
  selected label and falls through later cases in source order, while `break`
  exits the switch
- `while` with either a compound body or one controlled statement; `break`
  exits the innermost `while`, and `continue` skips to its next condition check
- `break` exits the innermost `while`, `do ... while`, or `for` loop; `continue`
  skips to the next condition check in `while` and `do ... while`, and executes
  the `for` step before its next condition check
- `do ... while` loops with either a compound body or one controlled statement,
  executing the body once before its first condition check; `break` exits the
  loop and `continue` proceeds to the post-test condition
- assignment-style `for (init; condition; step)` loops lowered to `while`,
  including an omitted condition (equivalent to true),
  with either a compound body or one controlled statement; the step may be a
  comma-separated sequence of scalar assignments or updates, and the
  initializer or step may be omitted; scalar assignment initializers and
  same-type declaration initializers may also be comma-separated
- `return`
- bare `return;` and ordinary fallthrough from `void` functions
- address-of lvalues, including direct and nested modeled scalar leaf fields
  and indexed cells in fixed-dimensional scalar-array fields
- pointer addition and indexing for every modeled data-pointer type, scaled by
  the pointee width; `size_t`, `int64`, and `uint64` indices retain their
  64-bit value while forming the pointer offset
- pointer-array arithmetic for every modeled `T**`, scaled by the LP64
  eight-byte pointer pointee
- pointer loads and stores, including pointer-valued cells through `T**`
- `p[i]` indexing for all modeled scalar pointers
- pointer-array indexing such as `p[i]` for every modeled `T**`
- row-major indexing for multidimensional scalar local arrays
- fixed-width local row pointers such as `int (*row)[3] = matrix;`
  for compatible two-dimensional automatic arrays of unqualified arithmetic
  elements. A declaration or assignment can use a compatible matrix,
  `&matrix[i]`, or another local row pointer, with one optional additive
  offset. Standalone increments, decrements, and additive updates advance
  in rows. `row[i][j]` selects one row, then accesses an element within that
  row's own bounds. Row offsets use modeled integers up to 32 bits
<!-- verified-example: mdtests/c_local_row_pointer.md -->
<!-- verified-example: mdtests/c_local_row_pointer_offset.md -->
- one-dimensional array parameters of supported structs. Both
  `items[i].field` and `(items + i)->field` use the record's full ABI
  stride, including padding. After parameter adjustment, `items->field`
  and `items[0].field` designate the same field. A bare `items[i]` denotes
  the record. To read a scalar in a contract, select a field explicitly.
<!-- verified-example: mdtests/adjusted_record_parameter.md -->
<!-- verified-example: mdtests/struct_array_offset_pointee.md -->
<!-- verified-example: mdtests/struct_subscript_value.md -->
<!-- verified-example: mdtests/struct_subscript_first_word.md -->
- heap arrays of supported structs, allocated with `malloc` or `calloc` using
  `count * sizeof(struct T)` and resized with bounded `realloc`; indexed
  `items[i].field` accesses use the complete ABI struct stride
- a struct subset: `struct name { ... };`, `struct name*` and
  `struct name**` pointers, chained `p->child->field` loads/stores for scalar
  fields and pointer fields, and address-taking of struct-pointer cells such
  as `&p->child` for `struct name** link; *link = replacement;`
- local arrays of the supported struct shapes, with indexed `items[i].field`
  loads and stores using the struct's LP64 stride
- known function calls through the current function environment, either
  assigned, used as standalone statements when the result is discarded, or
  embedded in an unconditional expression; an expression call is a call
  step of its own whose result the expression reads, named
  `statement(i).call(f, j).result`; body-less C callees may be
  declared as `extern` contracts in the sidecar. In operators whose operands
  C leaves unsequenced, and between separate function arguments, an expression
  call may only be combined with sibling expressions that do not read mutable
  runtime values. Literals, `sizeof`, function addresses, direct object
  addresses, fixed-array decay, direct scalar reads of `const` objects, and
  automatic scalar values whose addresses are never formed in the function
  are stable under this rule. In a binary operator, the other operand may
  also read named non-volatile integer or object-pointer globals and static
  locals, through casts and integer arithmetic. C may run the call or the
  read first, so Click checks both orders rather than choosing one: it reads
  each such object before the call and requires the call to leave it with
  the same value, so the read is defined in both orders and gives one result
  (`mdtests/a_call_that_keeps_a_global_read_in_the_other_operand_verifies_in_either_order.md`,
  `mdtests/a_call_that_changes_a_global_read_in_the_other_operand_is_refused.md`).
  When the operand makes several calls, each must leave the value unchanged,
  because the read may fall between two of them
  (`mdtests/a_global_restored_by_a_second_call_may_be_read_between_them.md`).
  An automatic local whose address a loop or `goto` cycle takes only later
  gets the same check, by exact representation if it is a float. The operand
  may compute anything from such a local, as long as nothing else it reads can
  change (`mdtests/an_address_taken_later_in_a_loop_reaches_an_earlier_call.md`,
  `mdtests/an_operand_may_compute_from_a_local_a_loop_addresses_later.md`,
  `mdtests/a_float_an_earlier_call_may_reach_must_keep_its_sign.md`).
  A float that only the callee's contract keeps is still refused
  (`mdtests/a_float_kept_only_by_a_contract_is_not_read_beside_its_call.md`).
  The same limits apply between a called function pointer and its arguments
  (`mdtests/a_called_pointer_is_not_ordered_with_its_arguments.md`) and between
  the elements of one automatic array's initializer list
  (`mdtests/array_initializers_with_effects_are_not_ordered.md`), except that a
  list may hold several calls and several updates of different objects. C does
  not order two such calls, or a call and a statement expression, and Click
  checks them in element order only
  (`mdtests/array_initializers_with_independent_effects_are_supported.md`).
  Reads of volatile or floating-point objects, address-exposed automatic
  scalars, pointer loads, field loads, and indexed loads, and any such read
  between function arguments, are still conservatively rejected because
  Click does not infer a callee's effects. The same check covers a loaded indirect-call designator versus an
  argument call. Statement boundaries and the existing left-to-right
  sequencing of a short-circuit left operand or conditional condition may be
  used when the source already specifies the order. Rejection diagnostics
  point to the original call expression rather than a synthesized temporary.
- multiple C function definitions and forward prototypes in one verifying
  source
- file-scope scalar definitions for the modeled integer, floating-point, and
  data-pointer types, with literal, null-pointer, or address-constant
  initializers (or zero initialization); compatible
  `extern` declarations may be shared through project-local headers. Each
  external object used by verified C needs a definition or a matching const
  object declaration in an imported [library interface](../../concepts/library-interfaces.md).
  Unused declarations remain checked for compatible types without allocating
  storage. File-scope `static` definitions use private storage for their
  own source file, so same-named statics in different files are independent;
  `const` scalar objects and scalar tables use stable read-only storage
- fixed-size file-scope arrays of those scalar types, including fixed
  multidimensional scalar arrays, with bounded integer constant-expression or
  zero-filled initializers; compatible `extern` array declarations may be
  shared through project-local headers, and file-scope `static` arrays use
  private storage for their own source file
- GNU function attributes `nothrow`, `leaf`, `const`, `nonnull`, `noreturn`,
  `deprecated`, `unused`, `no_instrument_function`, and `access` on prototypes
  and definitions, before the return
  type (after storage/inline specifiers) or
  after the parameter list. Supported function attributes may share a
  comma-separated list or appear in repeated `__attribute__((...))` groups.
  These annotations contribute no proof facts in the C model: bodies, calls, memory
  effects, and safety obligations are checked as usual. Compilers do act on
  them, so `nonnull`, `const` and `noreturn` are refused on a function the file
  defines, calls or names as a value, unless it is a library function whose
  contract implies the promise; `restrict` is supported only in a prototype
  ([optimizer promises](../cli/capture.md#optimizer-promises)). It does not implement
  C++ exception semantics or use `leaf` to infer purity or absence of callbacks.
  Weak linkage and `returns_twice` are retained on declarations, but calls and
  function-address uses are refused until symbol availability or returning-twice
  control flow is modeled. GNU asm labels on external function declarations
  select the linked symbol while preserving the C source name. Unknown
  attributes and arguments to the no-argument annotations remain unsupported.
  See `mdtests/c_nothrow_attributes.md` and
  `mdtests/c_leaf_attributes.md`.
- Unused prototypes carrying GNU `pure`, bare `malloc`, `alloc_size`, or
  `alloc_align` attributes are retained as declarations with unmodeled promises.
  Their bodies, calls, and function-address uses are rejected in every compiler
  profile. Allocation indices must be positive; `alloc_size` accepts one or two
  indices and `alloc_align` accepts one. These declarations grant no allocation,
  size, alignment, purity, or ownership fact. No-argument `cold` and
  `warn_unused_result` attributes are accepted without proof effects.
- file-scope `static` functions without `inline`, in a verifying `.c` source
  or a compiler-preprocessed translation unit. `static` and `static inline`
  differ only in an optimization hint, so such a function is handled like a
  `static inline` helper: it is local to its translation unit, its kernel
  identity includes its translation unit, and a call applies its
  verified contract when it has one and executes its checked body otherwise. A non-inline `static` definition in a source-bundle header
  stays rejected. See `mdtests/c_static_function.md`.
- unnamed parameters in a body-less prototype, such as
  `extern void link(struct node *, struct root *);`. The prototype is checked
  against later declarations by type as usual; a function definition with an
  unnamed parameter is rejected. See
  `mdtests/c_unnamed_prototype_parameters.md`.
- body-less variadic function prototypes such as
  `int report(const char *format, ...);`, with at least one named parameter
  before the trailing `...`. The prototype is retained as a declaration
  and adds no executable code or proof facts. A call uses the function's
  `extern` contract, which names the variable arguments with a last
  parameter `...args` ([variadic calls](#variadic-calls)). A
  function-address use is rejected at its own source line. A
  redeclaration must agree on being variadic. Variadic definitions,
  variadic function-pointer signatures, and the `<stdarg.h>` access macros
  remain unsupported; `<stdarg.h>` supplies only the `va_list` type.
  See `mdtests/c_variadic_prototype_declared.md`.
- project-local quoted `#include "header.h"` declarations supplied in the
  verifying source bundle; a path that steps back over a symbolic link, as
  `link/../header.h` does, is refused; headers may contain supported type declarations,
  prototypes, and `static inline` or `static __always_inline` function bodies.
  Those helpers may carry the allowlisted declaration-only GNU forms
  `__attribute__((always_inline))` or `__attribute__((__always_inline__))`
  before the return type or after the parameter list. They may also carry
  `gnu_inline` (or `__gnu_inline__`), which the Linux kernel's `inline`
  expands to together with `unused` and `no_instrument_function`. On a
  `static inline` function `gnu_inline` selects nothing, so it is accepted
  only there; on any other declaration, including `extern inline`, it stays
  rejected. See `mdtests/c_kernel_inline_attributes.md`.
  Each verifying `.c` file gets its own instance of a shared header helper, a
  translation-unit-local identity. Diagnostics can qualify its name with the
  file, as in `"main.c"::helper`. A sidecar contract names an inline helper by
  its ordinary C name or by a declared source alias, as in `unit::helper`. Parse diagnostics for bundle sources name the bundle file and
  line behind the expanded text, so an error inside a header helper points at
  `header.h:line`.
  A helper without a contract executes at the call site, including concrete
  loops. Each unrolled loop guard must be decided by the current arguments
  and facts. An undecidable guard fails promptly with the helper's name and
  asks for a contract with a checked loop proof
  (`mdtests/inline_helper_symbolic_loop_refused_promptly.md`); concrete and
  fact-decided guards remain supported; ordinary termination requirements
  still apply
  (`mdtests/inline_helper_concrete_loop_without_contract.md`).

  A call to an inline helper is a call like any other. When the helper has a
  verified Click contract, the call applies that contract as its boundary,
  and the body is checked once, against the contract, in the helper's own
  proof (`mdtests/inline_helper_contract_is_the_call_boundary.md`). The caller
  owes the contract's preconditions even where the body would be safe without
  them (`mdtests/inline_helper_contract_precondition_is_owed_at_the_call.md`),
  and a call step's binder map selects the contract's instance binders
  (`mdtests/call_step_binder_map_selects_an_inline_helpers_contract.md`).
  None of this depends on the order in which the sidecar lists its
  functions. Only a helper with no Click contract executes its checked
  expanded C body at each call site, on the caller's own memory and
  resources; a binder map on such a call names no binder and is refused
  (`mdtests/call_step_binder_map_on_an_uncontracted_inline_helper_rejected.md`).
  Linkage and body-selection rules, under either supported x86-64 Linux
  target: Click never emits a standalone
  out-of-line definition and never selects an external definition. Applying
  a verified contract at a call is sound whether or not the compiler inlines
  the body, because the contract holds of the body that runs. Termination
  follows the same split. A helper with a contract is a callee with its own
  verified termination rule, and a recursive one may be ranked by an
  expression `decreases` like any function
  (`mdtests/inline_helper_expression_measure_recursion.md`). A contract-less
  helper's body runs at the call site, so it is a node of the caller's call
  graph rather than an opaque callee. A straight-line contract-less helper
  over terminating callees terminates by construction, so a ranked loop may
  call one: `mdtests/c_decreases_loop_inline_helper.md`, and
  `mdtests/rb_ascending_walk_to_root.md`, whose ascent calls the unchanged
  Linux `rb_parent`. A contract-less helper containing a loop still needs that
  loop ranked and certified
  (`mdtests/c_decreases_rejects_inline_helper_loop.md`), and a recursive
  contract-less helper is a cycle needing a checked rule
  (`mdtests/c_decreases_rejects_recursive_inline_helper.md`). A helper's own
  `decreases` is planned under the name its body executes under, not its
  sidecar name (`mdtests/inline_helper_ranked_loop.md`).
  `extern inline`, bare `inline` without `static`, and other
  inline forms have profile-dependent emission rules and remain
  rejected. Canonical whole-header guards
  using `#ifndef NAME`/`#define NAME`/`#endif` and `#pragma once` are supported,
  so a shared header may be reached through multiple include paths without
  being expanded twice; a second name for a `#pragma once` header, or a copy of
  it, is refused, because compilers may skip it; other function definitions in headers remain
  unsupported
- no trigraphs: `??/` and the other eight are refused wherever they appear,
  because standard and GNU modes read them differently
- object-like macros in C sources and local headers, including integer and
  string literals, keyword aliases, and multi-token expressions; these are
  rescanned for exact identifier uses in translation-unit order. Comments in
  replacements become whitespace; quoted text is preserved. Backslash-newline
  continuation, with optional white space between the two as in GCC and Clang,
  is processed before comments and directives. `#undef NAME`
  removes a macro from later expansion and conditions.
- one- to three-parameter function-like macros in C sources and local headers,
  such as `#define ADD(left, right) ((left) + (right))`; whitespace and block
  comments may separate a macro name from the opening `(` on the same logical
  line. Calls use ordinary argument substitution, parse balanced nested
  arguments, and rescan the
  replacement for other supported macros. Parameter substitution replaces whole
  identifier tokens; numeric literal prefixes, suffixes, and exponents are not
  parameter occurrences. Character and string literal encoding prefixes are
  also preserved. Substituted arguments retain token boundaries, so
  adjacent operators such as `+` and `+` do not become `++`.
  An invocation whose `(` lies on a later line, in another file, or after the
  end of the replacement that names the macro is refused, and so is a
  self-referential macro in an argument.
  Macro recursion, more than three
  parameters, empty arguments, stringification, and token pasting remain
  unsupported. Expansion is limited to depth 64 and one megabyte per expanded
  line or replacement, with a four-megabyte cumulative scan-work limit
- bounded conditional compilation using `#if 0`, `#if 1`, `#if NAME` for a
  previously defined 0/1 literal macro, `#ifdef NAME`, `#ifndef NAME`,
  `#if defined(NAME)`, `#if !defined(NAME)`, and those atoms combined with
  `!`, `&&`, `||`, or parentheses; `#elif`, `#else`, and `#endif` are also
  supported. The `defined` operand accepts both `defined NAME` and
  `defined(NAME)`, with optional whitespace inside the parentheses. Within a
  conditional line, comments between tokens act as whitespace; comments do not
  join separate identifiers, literals, or operators into one token.
  Equality and inequality comparisons (`==` and `!=`) are supported
  between integer or character literals, literal-valued macros, and
  `defined(NAME)`, and can be combined with those boolean operators. Undefined
  identifiers evaluate to zero, including after `#undef`. A conditional that
  finds a standard macro undefined, even after `#undef`, is refused when a
  compiler would define it there: `__STDC__`, `__STDC_VERSION__`, `__LINE__`
  and the other macros C11 has the compiler define, and the C and POSIX macros
  that an included system header defines and Click's version leaves out, such
  as `PATH_MAX` after `<limits.h>` or `bool` after `<stdbool.h>`
  (`mdtests/c_ifdef_of_an_omitted_standard_macro_rejected.md`,
  `mdtests/c_ifdef_of_a_compiler_defined_standard_macro_rejected.md`,
  `mdtests/c_ifdef_of_project_and_modeled_macros.md`). Compiler-specific
  macros such as `__GNUC__`, and those a command-line option defines, are
  undefined unless the target defines them. Arithmetic,
  relational operators, and other general preprocessor expressions remain
  unsupported
- the modeled system headers `#include <stdint.h>`, `#include <inttypes.h>`, and `#include <stdbool.h>`, which contribute the
  standard type names already mapped to Click's C types, including `int32_t` and
  `uint8_t`. The first two define the `<stdint.h>` limit macros, such as
  `INT32_MAX` and `SIZE_MAX`, except those of the `int_fast16_t` and
  `int_fast32_t` families, whose width the C library chooses; `<stdbool.h>`
  defines `true`, `false` and `__bool_true_false_are_defined`. `INT64_C` and
  its relatives, and `bool` as a macro, exist only in a
  [captured unit](../cli/capture.md). This does not model format macros or
  library functions from `<inttypes.h>`
- the built-in `#include <limits.h>` on every target, which defines
  `CHAR_BIT`, the `char`, `short`, `int`, `long`, and `long long` minimum and
  maximum macros, and the unsigned maxima, for the LP64 layout. `CHAR_MIN`
  and `CHAR_MAX` are 0 and 255 on the kernel target and -128 and 127 on the
  user-space target (`mdtests/userspace_char_limits_are_signed.md`). A
  program's own different definition of one of these names conflicts with
  the header
- for the user-space target, the declaration-only `#include <string.h>` and
  `#include <stdlib.h>`. Each declares exactly the functions Click specifies,
  `memcpy`, `memmove`, `memcmp`, `memset`, `strcmp`, and `strlen`, and `malloc`, `calloc`,
  `realloc`, and `free`, and defines `NULL`; calls are checked against the
  standard-library contracts and the allocation model
  (`mdtests/c_builtin_string_and_stdlib_headers.md`,
  `mdtests/c_builtin_string_header_declares_strlen.md`). A program's own
  declaration of one of these functions must be compatible with the
  library's, and a program may not define one with external linkage; see
  [System headers](#system-headers). A specification may
  pass a `char` or `signed char` pointer where a predicate or pure function
  takes `uint8` bytes, as in `requires string::readable(s);` for a `const char *s`.
  For a signed character type, the argument is elaborated to the explicit byte view
  `s as (uint8 *)`: the predicate reads the string's bytes as unsigned values,
  and since a signed read of a byte is the conversion of its unsigned read,
  `s[k] == '\0'` holds exactly when `(s as (uint8 *))[k] == '\0'` does. A library
  contract over `uint8` bytes, such as `strlen`'s, likewise accepts a `char`
  pointer of either signedness. As in C, the `strlen`
  contract's result and every C-string length in the library are `size_t`
  (`uint64`) values
- function-pointer callbacks for modeled signatures, using `&function` to
  form a callback and a function-pointer local or parameter as an indirect
  call target. A bare function designator decays to that same address wherever
  a value is expected, so `apply(compare, 40, 2)` and `apply(&compare, 40, 2)`
  pass the same callback; the name must be declared as a function in the
  translation unit that uses it, and a name in call position stays a call.
  Callback signatures may include modeled `struct T *` and
  `struct T **` parameters and returns; Click retains those nominal tags and
  rejects a known callback target with a different struct identity before
  lowering. An indirect call whose exact target is known dispatches that
  function. A call through an abstract function-pointer parameter or an
  unknown field value is rejected until it has a checked named contract;
  Click does not infer behavior by enumerating same-signature project
  functions. Function pointers are not dereferenceable or subject to pointer
  arithmetic
- C99 block-scope struct compound literals, such as
  `&(struct pair){ .left = 20, .right = 22 }`, for mutable non-volatile
  struct object types; see [compound literals](#block-scope-struct-compound-literals)
- One-dimensional block-scope array compound literals with modeled arithmetic
  elements, such as `(int[]){10, 20, 30}`; see
  [array compound literals](#block-scope-array-compound-literals)
- GNU statement expressions of the exact form `({ statements; value; })`;
  `statements` use the supported C statement grammar and execute in a nested
  scope, while the final `value` must be a modeled scalar, pointer, or function
  pointer expression. The body and final value are lowered into an explicit
  temporary in source order, preserving assignments and calls; `return`,
  `break`, and `continue` inside the statement expression remain unsupported.
  An assignment in the body to a name declared outside it, or a call or store
  there, counts as an effect of the operand when Click checks unsequenced
  operands
  (`mdtests/statement_expression_effects_are_ordered_with_operands.md`).
  As a statement, such as Linux's `do_div(n, base);`, its value is discarded,
  and so is the value of an operand cast to `void`, such as `(void)(x = 1);`.
  The value is still computed, so an operation that is undefined there is
  refused (`mdtests/a_discarded_do_div_runs_its_statement_expression.md`,
  `mdtests/a_discarded_division_by_zero_is_still_undefined.md`)
- the optimization-only GNU builtin `__builtin_expect(value, hint)`, with
  exactly two operands. Like GCC's `long __builtin_expect(long, long)`, it
  evaluates `value` and returns it converted to `long`, so
  `__builtin_expect(x, 0) - 1` is -1 for an `unsigned int` zero
  (`mdtests/c_builtin_expect_returns_long.md`); a pointer `value` is refused.
  `hint` must be an integer expression without a modeled runtime effect. Other
  `__builtin_*` calls are rejected rather than silently treated as ordinary
  functions
- `_Static_assert(condition, "message")` at file, block, struct, and union
  declaration scope. The existing integer constant evaluator checks the
  condition during parsing; a zero result, nonconstant expression, or undefined
  arithmetic is rejected. Adjacent message strings are concatenated. A successful
  assertion adds no runtime call or assumption.
- pointer subtraction with unsigned 32-bit and signed/unsigned 64-bit offsets,
  using checked signed displacement rather than unsigned negation. Displacements
  outside the modeled signed 64-bit range are rejected; object-bound checks
  still apply. Two pointers formed on different terms, such as two
  reads of one field across a store, subtract to the signed difference of
  their addresses in elements, whatever the facts say; a proof relates it to
  their offsets
  (`mdtests/a_pointer_subtraction_across_a_preserved_field_read_verifies.md`). The
  distance must be a whole number of elements, which such a subtraction owes
  (`mdtests/pointer_subtraction_across_part_of_an_element_is_refused.md`).
  Subtracting two struct pointers is not modeled and is refused
  (`mdtests/a_struct_pointer_difference_is_not_an_integer_offset.md`). GNU `void*` addition and subtraction use one-byte steps. See
  `mdtests/c_unsigned_pointer_subtract.md` and
  `mdtests/c_unsigned_pointer_subtract_rejects_wrap.md`.
- `__builtin_offsetof(struct_type, member)` for a direct member of a complete
  modeled struct, including a struct typedef. The result is an unsigned 64-bit
  `size_t` constant from the existing ABI layout, including field padding and
  alignment. Unknown members, pointer types, incomplete structs, and nested or
  indexed member designators are rejected. See
  `mdtests/c_static_assert_offsetof.md` and
  `mdtests/c_static_assert_rejects_false.md`. The complete Linux macro is
  exercised by `mdtests/c_container_of.md`.
- the GNU builtin `__builtin_types_compatible_p(type1, type2)` for retained
  scalar, struct, union, and object-pointer type identities. It produces the
  integer constant 0 or 1, ignores top-level const/volatile, preserves pointee
  qualifiers, and distinguishes `long` from `long long` even at equal widths.
  Typedefs retain this identity. Expression `typeof` is supported for struct
  values, including the dereference and embedded-member forms used by
  `container_of`; it does not read memory or execute its operand. Queries whose
  exact C identity is unavailable are rejected: these include expression
  `typeof` of scalars, pointers, or arrays, pointers derived from expression
  `typeof`, nested const typedefs, enum/function types, GNU mode typedefs,
  and array typedefs. The built-in names `size_t`, `ssize_t`, `int64_t`,
  and `uint64_t` have the target's `long` or `long long` identity. Array
  declarators
  are not supported. See `mdtests/c_builtin_types_compatible.md` and
  `mdtests/c_builtin_types_compatible_rejects_false_equality.md`.
- the GNU builtin `__builtin_constant_p(operand)`. Whether the compiler folds
  the operand to a constant depends on optimization, so its value is an
  unknown 0 or 1: a function is verified only if its claims hold for both,
  and no claim depends on which arm the compiler kept. The operand is not
  evaluated and must be free of side effects. `click verify` lists the
  [builtin](index.md#__builtin_constant_p) among the assumptions as a
  `primitive`. See `mdtests/c_builtin_constant_p.md`.
- `sizeof(expression)` for an operand of scalar, pointer, or modeled struct
  type, or a named complete array object such as a local array or a string
  literal, whose size is the whole array's. The operand is not evaluated;
  other array operands are rejected. See `mdtests/c_sizeof_expression.md`
  and `mdtests/string_get_size_tables_take_designators_sizeof_and_literal_branches.md`
- a block-scope `extern` function prototype with the GNU `error` attribute,
  as the Linux `compiletime_assert` macro writes it, for example
  `__attribute__((__noreturn__)) extern void check(void) __attribute__((__error__("...")));`.
  It executes nothing and is visible until its block ends. The compiler
  accepts a program only if it removes every call to such a function, so a
  call must be a discarded statement with no arguments and must be
  unreachable: the proof fails on any path that reaches it. The `error`
  attribute is rejected at file scope. See
  `mdtests/c_compiletime_assert_declaration.md`
- the inline assembly statement `__asm__ __volatile__("" : : : "memory");`
  (also written `asm volatile`), the Linux `barrier()`: an empty template, no
  operands, and exactly the `memory` clobber. It emits no instruction and
  does nothing in the sequential semantics. This is a claim about sequential
  execution only: what the barrier tells the compiler about reordering, and
  so its meaning for concurrent readers, is outside it. Every other inline
  assembly statement and all file-scope assembly are rejected. See
  `mdtests/c_asm_memory_barrier.md`
- `sizeof` for supported scalar and pointer types, and
  `malloc(sizeof(struct T))` or `malloc(count * sizeof(struct T))` assigned to
  a matching `struct T*`, runtime-sized
  `int32` backing allocation such as `malloc(count * sizeof(int32))`,
  width-preserving allocation for the other modeled scalar pointer types,
  byte-oriented `uint8` backing allocation such as `malloc(count * sizeof(uint8))`,
  pointer-array allocation such as `malloc(count * sizeof(int32*))` or
  `malloc(count * sizeof(uint64*))` assigned to the matching `T**`, arbitrary
  positive byte sizes assigned to supported pointer types, zeroed
  runtime-sized scalar allocation such as `calloc(count, sizeof(int32))`,
  matching zeroed struct allocation such as `calloc(count, sizeof(struct T))`,
  bounded `realloc(data, bytes)` for the pointer types listed in
  [Heap allocation](#heap-allocation), and matching `struct T*` allocations, including arbitrary byte
  sizes; initialized cells are preserved only when their complete byte
  ranges fit, and standalone `free(pointer);`
- local scalar, pointer, and fixed-size array declarations for the modeled
  integer and floating-point types, plus the supported struct shapes
- struct-value declarations, assignments, parameters, and returns for the
  supported scalar, data-pointer, fixed-array, and embedded-struct shapes; each
  value has independent storage and may be accessed with `value.field`

Struct-valued calls within expressions and struct-valued conditional operators
produce address-backed step results. They introduce no program local. A proof
reads their fields as `statement(i).call(f, j).result.field` or
`statement(i).ternary(j).result.field`; embedded fields and literal array
indexes are supported, for example `.result.inner.value` and
`.result.items[1]`. These reads use the producer's exit state. Pointer fields
are shallow values: their pointees retain their own storage and permissions.
The anonymous result's storage ends with its full expression; copying a pointer
into that storage does not extend its lifetime. A source `statement(i).exit` includes
that lifetime boundary.

<!-- verified-example: mdtests/aggregate_result_storage_ends_at_the_statement_exit.md -->
<!-- verified-example: mdtests/aggregate_expression_result_field.md -->
<!-- verified-example: mdtests/aggregate_expression_results_are_named_by_their_source_steps.md -->

If `get_object` is declared to return `struct T *`, the direct call in
`get_object()->field` selects the member using the layout of `struct T`.

<!-- verified-example: mdtests/c_struct_pointer_return_member.md -->

Comparisons return C-style `int32` values: `0` or `1`. They are not Click
propositions by themselves. `int8`, `int16`, `uint8`, and `uint16` rvalues, and
a `bool`'s integer value `b as int32`, promote to `int32` for arithmetic, ordered comparisons, shifts, bitwise operators,
assignments, and returns.
`uint32` equality compares 32-bit values directly and its ordered comparisons
use unsigned order. Its addition, subtraction, and multiplication wrap modulo
2^32; division and remainder use unsigned operands. Its shifts preserve the
promoted left operand's type, with logical right shift for `uint32`. Narrowing
an `int32` to `int8`, `int16`, `uint8`, or `uint16` uses the integer conversion
described above in casts, assignments, and returns. Conditional
expressions first convert arithmetic arms to their common C type, then evaluate
only the selected branch.

Click follows the GCC/Clang/MSVC consensus for signed right shift: `int32 >> k`
is arithmetic right shift with sign extension. This is implementation-defined
in ISO C for negative signed values, but it is the behavior of the mainstream
compilers Click is targeting.

### Local integer bit-fields

On x86-64, a standalone file-scope struct definition can mix modeled
ordinary members with `int`, `signed int`, and `unsigned int` bit-fields. A bit-field that does not fit in the current 32-bit allocation
word starts at the next word. An ordinary member starts at the first
byte that satisfies its ABI alignment after the preceding member.
An unnamed bit-field occupies bits but supplies no field value or initializer
slot. An unnamed zero-width field advances placement to the next word boundary.
Unnamed fields do not raise the record's alignment. Widths are decimal literals
from 0 through 32, with zero reserved for unnamed fields.

Local records support positional and designated literal initialization,
including zero initialization of omitted named fields, or can start unwritten.
`sizeof` uses the complete record layout, and `__builtin_offsetof` gives
the offset of an ordinary addressable member.
Reads promote narrow signed and unsigned fields to `int`. A 32-bit unsigned
field retains type `unsigned int`. Signed values use the target's two's
complement representation. Writes retain the assigned value's low bits up
to the field width and preserve neighboring fields.

`object.field` and `pointer->field` read fields. A fixed local pointer can be
initialized by `struct tag *p = &object`, including a pointer to a const
record. Member assignment accepts a side-effect-free arithmetic expression
for ordinary scalar members and an integer expression for bit-fields.
Ordinary members have addresses and can be operands of `sizeof`.
Standalone `++`, `--`, `+=`, and `-=` statements read the old field, perform
arithmetic after promotion, and store the result. Increment and decrement
expressions used for their values are outside this subset.

Copies between same-type local records, including `struct tag copy = object`
and `*destination = *source`, transfer the named fields and their initialization
state. Assigning a record with an unwritten field leaves that field unwritten
in the destination. Typed assignment supplies no padding bits: the
destination may keep a padding byte or take the source's, so the byte is
written afterwards only where both were
(`mdtests/a_struct_assignment_leaves_written_padding_unwritten.md`). A local's
padding is always unwritten after it.

A character pointer cast from the address of a local record observes that
record's representation. A byte write initializes all eight bits of its
destination and subsequent field reads see the new bits. A field write
initializes only its own bits. Reading a whole byte requires all eight bits
to have been written, including any padding bits it contains.

The modeled `memcpy` transports values and initialization together. Copying
a partially written record to a local record or character array retains the
written fields and replaces initialization in the copied span, even when the
destination was previously initialized. A copy with unwritten source bits
requires exact source and destination offsets and an exact byte count. Use
`sizeof(record)` or `sizeof(struct tag)` for the full representation.

Typed field access through pointers still requires a fixed local alias.
Pointer reassignment for such aliases, addresses or unevaluated operands
of bit-fields, and combinations with `goto` are outside the subset.
Packed or explicitly aligned struct definitions are unsupported.
Local objects of mixed record type require modeled unqualified arithmetic
scalar members. Layout queries also support modeled array, pointer, and
embedded members.

<!-- verified-example: mdtests/c_bit_field_neighbor.md -->
<!-- verified-example: mdtests/c_bit_field_partial_initialization.md -->
<!-- verified-example: mdtests/c_bit_field_pointer_and_promotion.md -->
<!-- verified-example: mdtests/c_bit_field_assignment_through_pointers.md -->
<!-- verified-example: mdtests/c_bit_field_byte_interop.md -->
<!-- verified-example: mdtests/c_bit_field_memcpy_partial.md -->
<!-- verified-example: mdtests/c_bit_field_memcpy_roundtrip.md -->
<!-- verified-example: mdtests/c_bit_field_multiword_update_and_copy.md -->
<!-- verified-example: mdtests/c_bit_field_multiword_memcpy.md -->
<!-- verified-example: mdtests/c_bit_field_mixed_layout.md -->
<!-- verified-example: mdtests/c_bit_field_mixed_composite_layout.md -->
<!-- verified-example: mdtests/c_bit_field_unnamed_layout.md -->

### Block-scope struct compound literals

A `(struct T){ initializer-list }` expression is an unnamed aggregate lvalue.
Its initializer uses the existing automatic struct initializer grammar:
positional and designated members, nested brace groups for supported embedded
members, and zero-filled omitted members. Struct typedef names are accepted.
The object can be addressed, read or mutated through its members, copied into
another struct, or passed to a function. A pointer-to-const view may refer to
a mutable literal. `sizeof` and GNU `typeof` inspect its type without running
its initializer.

Storage belongs to the innermost enclosing C block, including the implicit
blocks introduced by selection and iteration statements and their unbraced
bodies. Initialization runs each
time the expression is evaluated, once on a selected conditional branch.
Repeated evaluations of one source occurrence within one active block use the
same object; entering a loop body again creates a new block instance, with or without braces.
Leaving the block retires the object. A load through an escaped pointer after
that point is rejected. GNU statement-expression blocks end after their final
value is evaluated, so returning a literal's address from one does not extend
its lifetime. The frontend uses existing automatic aggregate allocation and
lifetime-end operations; it adds no kernel primitive or axiom.

A proof can name the object of a struct or array compound literal with
`f.compound_literal(i)`. The zero-based index counts compound literal
initializers in source order within the function, independently of local
declaration ordinals. The fully qualified spelling is
`"file.c"::f.compound_literal(i)`. Use `&f.compound_literal(i)` for the
address of the active object. An exact storage address can use
`f.compound_literal(i).storage(implicit)`, `.storage(lifetime, n)`, or
`.storage(frame, n)` as in [automatic declaration references](#automatic-declaration-references).
An unevaluated occurrence does not give access to an initialized object.

File-scope and scalar compound literals, const-qualified
or volatile struct object types, and aligned typedef object types remain outside
this increment. Functions combining `goto` and compound literals are refused
until jump edges retire the newly introduced lexical objects. Repeatable loop
conditions and steps restrict literal initializer values to supported scalar-local
and literal forms; calls and reads through pointers require a broader
reinitialization/evaluation-order model. Const-qualified objects require immutable aggregate construction;
merely adding a read-only pointer view does not make their storage immutable.
Initializer lists with multiple side-effecting expressions, or a side-effecting
expression beside another initializer's runtime read, are rejected until all
permitted evaluation orders are modeled. Pure dynamic initializers and one
side-effecting initializer beside literal values are supported. Initializer
calls and updates retain their source positions for the enclosing expression's
existing sequencing checks; hiding an effect inside a literal does not choose
an outer operand's evaluation order.

Checked examples: [`c_struct_compound_literal.md`](https://github.com/clicklang/click/blob/master/mdtests/c_struct_compound_literal.md),
[`c_struct_compound_literal_designated.md`](https://github.com/clicklang/click/blob/master/mdtests/c_struct_compound_literal_designated.md),
[`c_struct_compound_literal_mutable.md`](https://github.com/clicklang/click/blob/master/mdtests/c_struct_compound_literal_mutable.md),
[`c_struct_compound_literal_argument.md`](https://github.com/clicklang/click/blob/master/mdtests/c_struct_compound_literal_argument.md),
[`c_struct_compound_literal_evaluated_once.md`](https://github.com/clicklang/click/blob/master/mdtests/c_struct_compound_literal_evaluated_once.md),
[`c_struct_compound_literal_conditional.md`](https://github.com/clicklang/click/blob/master/mdtests/c_struct_compound_literal_conditional.md),
[`c_struct_compound_literal_loop.md`](https://github.com/clicklang/click/blob/master/mdtests/c_struct_compound_literal_loop.md),
[`c_struct_compound_literal_expired.md`](https://github.com/clicklang/click/blob/master/mdtests/c_struct_compound_literal_expired.md),
and [`c_struct_compound_literal_gnu_expired.md`](https://github.com/clicklang/click/blob/master/mdtests/c_struct_compound_literal_gnu_expired.md).

<!-- verified-example: mdtests/c_struct_compound_literal.md -->
<!-- verified-example: mdtests/c_struct_compound_literal_argument.md -->
<!-- verified-example: mdtests/c_struct_compound_literal_loop.md -->

### Block-scope array compound literals

An expression such as `(int[]){10, 20, 30}` is an unnamed array lvalue.
The type name can supply a fixed positive bound or leave it to be inferred
from the positional initializer list. Omitted trailing elements of an
explicit bound receive the element type's zero value.

The array decays to an element pointer in ordinary value expressions and
supports subscripting and writes through the resulting pointer. `sizeof`
uses the completed array size without evaluating the initializer. Storage and
initializer sequencing follow the block-scope struct literal rules above.
Each evaluation restores omitted elements to zero. Leaving the enclosing
block retires the storage, even if a pointer to an element escaped.

This supports one-dimensional arrays of unqualified, modeled arithmetic
types with ordinary alignment. Array designators, multidimensional literals,
and pointers to the whole array are outside this support.

<!-- verified-example: mdtests/c_array_compound_literal.md -->
<!-- verified-example: mdtests/c_array_compound_literal_evaluation.md -->
<!-- verified-example: mdtests/c_array_compound_literal_sizeof.md -->

## File-scope scalar globals

Click models a supported file-scope scalar definition as one program object.
For example, `int32 counter = 3;` defines `counter`, while
`extern int32 counter;` declares the same object for another translation unit.
A source selected by `verifying` may contain only data declarations and
definitions; it does not need a function body. These objects participate in
the same bundle linking and conflict checks as objects in function-bearing files.

<!-- verified-example: mdtests/data_only_translation_unit.md -->
<!-- verified-example: mdtests/data_only_duplicate_definition.md -->
<!-- verified-example: mdtests/data_only_private_not_external.md -->

Definitions without an initializer are tentative definitions and start at zero;
repeated compatible tentative declarations coalesce, including across
translation units, and one initialized definition supersedes them. Multiple
initialized definitions remain rejected, and so are declarations that differ in
`const` or `volatile`, in one file or across files.
<!-- verified-example: mdtests/a_global_declared_const_in_another_file_is_refused.md --> Integer scalar initializers
may use bounded constant expressions built from supported integer literals and
arithmetic, bitwise, shift, comparison, logical, and conditional operators,
plus checked scalar integer casts, with the same usual arithmetic conversions
and unsigned wrapping as runtime expressions. A final value the target type
cannot represent converts modulo 2^N, as GCC converts it; signed overflow
within the expression is still refused.
<!-- verified-example: mdtests/c_expression_typing.md -->
Logical and conditional expressions evaluate only the branch selected by their
constant condition. Pointer initializers may use the null pointer constant `0`, a string literal,
or the address of a declared scalar object. An array plus a nonnegative
constant, `a + 4`, is the address of that element, `&a[4]`.
<!-- verified-example: mdtests/a_static_pointer_to_an_array_plus_an_offset_counts_elements.md --> Address constants retain the target's stable
global or function-qualified static block identity, including when a pointer is
used through a `const`-qualified pointee view. Floating-point initializers
remain literal-only, and other dynamic expressions remain unsupported.
File-scope `static` definitions have internal linkage and are
private to their
translation unit. Fixed-size scalar arrays use the same linkage rules,
including coalesced compatible tentative declarations and one initialized
definition across translation units. One-dimensional arrays are initialized
element-by-element (omitted elements are zero) and accept constant-expression
values plus literal index designators such as `[2] = 7`. Fixed multidimensional
scalar arrays use nested positional initializer groups, preserve their
declared shape, and flatten indexes row-major into the same stable element
block. Extern and tentative definitions must agree on every complete
dimension; an omitted outer dimension must retain compatible inner bounds.
For `int32 matrix[2][3]`, the array name decays to a pointer to the first
three-element row. Moving by one row advances twelve bytes. A complete
subscript `matrix[i][j]` selects the cell at offset `3*i + j` in units of
four bytes. A contract range over the same array also counts cells, so
`owns matrix[0..6]` covers both rows.
Fixed-size one-dimensional arrays of supported scalar-field structs use the
same stable linkage and ABI-sized element stride; incomplete, non-literal,
or dynamically initialized arrays are not supported. An external
declaration or external-linkage tentative definition may omit its outer bound,
as in `extern int32 table[];`, `extern int32 matrix[][3];`,
`int32 values[];`, or `int32 matrix[][3];`; bundle linking resolves it against
one complete fixed-size definition in the source bundle, preserving any
declared inner bounds. An external-linkage multidimensional definition may
also omit its outer bound when nested positional initializer groups infer it,
as in `int32 matrix[][3] = {{1, 2}, {3, 4, 5}};`. A file-scope `static`
multidimensional definition with a nested positional initializer may likewise
omit its outer bound; the resulting storage remains private to its translation
unit. An
unresolved incomplete tentative definition and a file-scope
`static` incomplete array without a complete definition in the same
translation unit remain unsupported. A scalar definition may also
infer its bound from a non-empty initializer, as in
`int32 values[] = {1, 2, 3};`; the resulting object is the same fixed-size
array model. Designators in that initializer may be integer constant
expressions, including enumeration constants; the bound is one past the
largest initialized index, and unnamed elements are zero. Empty initializers,
flat or designated initializers for inferred multidimensional arrays, file-scope `static` incomplete multidimensional
declarations without initializers, array designators on multidimensional arrays,
and aggregate arrays still require an explicit one-dimensional form or remain
unsupported.
String literals are described below.

Every function sees the linked object through its stable address. Contracts
name the scalar value directly, and name its one-cell memory footprint with
`owns counter`.
`old(counter)` refers to the value at the function's entry point.
Qualified names follow the same rule for scalar and pointer slots:
`unit::slot` reads current memory, while `old(unit::slot)` reads entry memory.
A store changes the current qualified value without changing its entry value.
These reads require permission for the pointer slot itself, such as
`owns unit::slot`; owning its pointee alone does not authorize the slot read.
Function-static pointers, named as `unit::function::slot`, behave likewise.
<!-- verified-example: mdtests/qualified_pointer_global_store_keeps_old_state.md -->
Global writes therefore participate in ordinary contract certification and are
visible to later calls in the same verified execution.
A summarized call write may span adjacent owned fields: its complete footprint
must be covered by the union of the caller's owned ranges. It need not fit one
individual field clause. Views do not contribute to this write footprint.
<!-- verified-example: mdtests/whole_object_call_effect_combines_global_fields.md -->

A function may read a global its contract does not mention. Once a call has
consumed bytes of the global, under any name or address the facts at the call
state equal to its own, the caller must own or view the bytes it reads there,
because the call may have left them unwritten
(`mdtests/a_global_a_call_took_is_not_read_without_an_owner.md`,
`mdtests/a_global_a_call_took_under_an_equal_name_is_not_read.md`,
`mdtests/a_global_a_call_took_at_a_compared_address_is_not_read.md`). A call
that gives the global back is enough
(`mdtests/a_global_given_back_by_a_call_is_read.md`), and so is one that gives it
back in the only arm that took it
(`mdtests/a_global_taken_and_returned_in_one_arm_is_read_after_the_branch.md`).
A global handed back in a named resource on a pointer inside a returned struct
needs that resource unfolded before the read.
The caller is not asked for
an owner when the read is in a function it calls, or when the call took the
global inside a list or through a pointer not known, at that call, to be its
address. A pointer that a consumed resource chooses with `let` can be such a
pointer, even where the resource states its address. A comparison counts as known only when it is tested directly, as in
`if (p == &s)`: not when its result was first stored in a variable
(`int e = p == &s; if (e)`), nor when the equality follows only from `<=` with
`>=` or from integer arithmetic on addresses.

A file-scope `static int32 counter = 0;` is a separate object in each source
file that defines it. The owning source file's functions can name it in
contracts and authorize its one-cell footprint with `owns counter`.
It cannot satisfy an `extern` declaration in another translation unit, and
file-scope static definitions are not allowed in declaration-only headers.
Static-storage pointers may likewise be initialized from the address of a
declared scalar object, an array element, or a scalar struct field, or from a
static array, which converts to its first element's address. The target
address is materialized from the containing object's stable block plus its ABI
byte offset; function-local static pointers retain that address across calls.

Struct objects whose layouts contain only supported scalar fields are also
available with zero initialization, for example `struct state shared;` and
`extern struct state shared;`. An externally linked definition is shared by
all translation units, while `static struct state private;` gets private
translation-unit storage. The object is modeled as typed leaf fields rather
than as a scalar value, so contracts authorize the fields they write with
footprints such as `owns shared.value[0..1]`; `old(shared.value)` refers
to the field's entry value. Positional initializers containing compile-time
scalar or null-pointer literals are supported for these aggregates as well;
omitted leaves retain zero initialization. A declaration such as
`struct state entries[2] = {{1}, {3, 1}};` provides the same field access
through `entries[1].value` and `entries[1].ready`, with each element advancing
by the complete ABI struct size. Static-storage designated initializers select
scalar fields with `.field = literal`; designated fields may appear in any
order and omitted leaves retain zero initialization. One-dimensional arrays of
these aggregates also accept `[literal] = {...}` element designators, with
omitted elements zero-filled. Non-literal designator expressions, designated
initializers for inline scalar arrays, multidimensional aggregate arrays,
uninitialized incomplete aggregate definitions, and dynamic or non-literal initialization
are not supported. An `extern struct state entries[]` declaration is
supported when bundle linking finds a complete fixed-size definition.
One-dimensional aggregate definitions may infer their bound from non-empty
positional element groups, such as `struct state entries[] = {{1}, {3, 1}};`.
This also applies to file-scope and function-local `static` arrays. Element
designators still require an explicit bound.
Definitions without an initializer are tentative: compatible tentative
declarations coalesce across translation units, and one initialized definition
supersedes them for both aggregate objects and aggregate arrays. Multiple
initialized definitions or incompatible aggregate types remain rejected.

For example, `int32 table[3] = {1, 2};` creates a three-element array whose
third element starts at zero. Contracts name its elements directly and its
memory range with `owns table[0..3]`; the range uses array elements rather
than physical bytes. An `extern int32 table[3];` declaration refers to that
same storage from another source file. A `const int32 table[3] = {1, 2};`
instead creates the same stable table with read-only backing storage. Reads
through `table` are allowed across translation units, and a parameter such as
`const int32 *values` preserves the read-only view: indexing it is a load, but
storing through it is rejected. Qualification-only casts preserve pointer
provenance; they do not grant a writable view.

Const-qualified struct globals and function-local static struct objects and
arrays use the same stable aggregate storage with read-only backing. Their
fields can be read normally, but assigning to a field is rejected. An
`extern const struct state shared;` declaration must match the linked
definition's const qualifier. The exact Linux-style trailing struct attribute
`__attribute__((aligned(sizeof(long))))` (and `__aligned__`) is also modeled as
an LP64 eight-byte alignment requirement, including its effect on nested field
offsets and tail padding.
GNU `aligned` attributes on individual struct and union fields also affect
their offsets, overall alignment, and tail padding. Supported arguments are
positive power-of-two constants, `sizeof` of a modeled type, and `__alignof__`
of a modeled type.

<!-- verified-example: mdtests/file_scope_global_arrays.md -->
<!-- verified-example: mdtests/file_scope_global_arrays_cross_file.md -->
<!-- verified-example: mdtests/file_scope_incomplete_extern_arrays.md -->
<!-- verified-example: mdtests/file_scope_incomplete_tentative_arrays.md -->
<!-- verified-example: mdtests/file_scope_incomplete_tentative_array_link_errors.md -->
<!-- verified-example: mdtests/file_scope_static_incomplete_arrays.md -->
<!-- verified-example: mdtests/file_scope_static_incomplete_array_link_errors.md -->
<!-- verified-example: mdtests/file_scope_multidimensional_arrays.md -->
<!-- verified-example: mdtests/file_scope_multidimensional_array_link_errors.md -->
<!-- verified-example: mdtests/file_scope_incomplete_multidimensional_extern_arrays.md -->
<!-- verified-example: mdtests/file_scope_incomplete_multidimensional_extern_array_link_errors.md -->
<!-- verified-example: mdtests/file_scope_incomplete_multidimensional_tentative_arrays.md -->
<!-- verified-example: mdtests/file_scope_incomplete_multidimensional_tentative_array_link_errors.md -->
<!-- verified-example: mdtests/file_scope_incomplete_multidimensional_tentative_array_shape_errors.md -->
<!-- verified-example: mdtests/file_scope_incomplete_multidimensional_tentative_array_definition_errors.md -->
<!-- verified-example: mdtests/file_scope_inferred_multidimensional_array_bounds.md -->
<!-- verified-example: mdtests/file_scope_inferred_multidimensional_array_rejections.md -->
<!-- verified-example: mdtests/file_scope_static_inferred_multidimensional_array_bounds.md -->
<!-- verified-example: mdtests/file_scope_inferred_scalar_array_bounds.md -->
<!-- verified-example: mdtests/file_scope_tentative_arrays.md -->
<!-- verified-example: mdtests/file_scope_static_arrays.md -->
<!-- verified-example: mdtests/const_global_table.md -->
<!-- verified-example: mdtests/const_global_write_rejected.md -->
<!-- verified-example: mdtests/const_pointer_write_rejected.md -->
<!-- verified-example: mdtests/aggregate_static_objects.md -->
<!-- verified-example: mdtests/file_scope_tentative_aggregates.md -->
<!-- verified-example: mdtests/initialized_aggregate_static_objects.md -->
<!-- verified-example: mdtests/const_aggregate_objects.md -->
<!-- verified-example: mdtests/const_aggregate_write_rejected.md -->
<!-- verified-example: mdtests/gnu_aligned_struct_layout.md -->
<!-- verified-example: mdtests/initialized_aggregate_static_arrays.md -->
<!-- verified-example: mdtests/designated_aggregate_static_objects.md -->
<!-- verified-example: mdtests/designated_scalar_static_arrays.md -->
<!-- verified-example: mdtests/designated_scalar_static_arrays_rejected.md -->
<!-- verified-example: mdtests/static_integer_constant_initializers.md -->
<!-- verified-example: mdtests/static_integer_constant_initializers_rejected.md -->
<!-- verified-example: mdtests/static_integer_constant_expression_control.md -->

## Sequential scalar and pointer-qualified volatile objects

Click supports a deliberately small sequential volatile model for scalar integer
objects, pointers to scalar storage, and pointer-valued objects. A leading
qualifier such as
`volatile int32 status;` qualifies the object, while
`volatile int32 *status_ptr;` qualifies the scalar storage reached through the
pointer. `int32 * volatile slot;` instead qualifies the pointer object itself,
and `int32 * volatile *slot_cell;` qualifies the pointer-valued cell reached
through `slot_cell`. These qualifiers are tracked independently. Each direct
or pointer-derived read or write emits a distinct, ordered kernel-certified
execution fact. Each fact carries a typed read/write kind, nominal event identity,
address, access type, and observed value; no generated predicate name encodes
those fields. The verifier cannot silently cache the access or erase it while
checking the surrounding expression or statement. Completed read values retain
the public `R.read_event(i).result` spelling. The value still comes
from the current symbolic memory state; Click does not model external
agents changing memory between accesses.

Taking the address of a supported volatile object and accessing it through
`*p` or `p[i]` are supported, including sequential stores shaped like Linux
`WRITE_ONCE` pointer-cell updates. Qualifiers below the immediate pointee,
volatile struct or union storage, volatile array objects, volatile struct
fields, and volatile function-pointer objects remain rejected. Threads,
atomics, fences, signals, and device protocols require separate semantic
rules. See the [concurrency model](../../internals/concurrency-contracts-and-diagnostics.md#remaining-gaps).

<!-- verified-example: mdtests/c_volatile_pointer_accesses.md -->
<!-- verified-example: mdtests/c_volatile_pointer_objects.md -->

## Checked sequential kernel access primitives

Click recognizes the Linux-style `READ_ONCE`, `WRITE_ONCE`, `likely`, `unlikely`,
and `rcu_assign_pointer` macros at the source boundary of a source bundle.
A definition becomes the checked operation only when its parameters and body
are exactly one of these forms, up to whitespace between tokens:

- `READ_ONCE(x)`: `({ typeof(x) __value; __value = x; __value; })`
- `WRITE_ONCE(x, value)`:
  `({ typeof(x) __value = (value); (*(volatile typeof(x) *)&(x)) = __value; __value; })`
- `likely(x)`: `__builtin_expect(!!(x), 1)`
- `unlikely(x)`: `__builtin_expect(!!(x), 0)`
- `rcu_assign_pointer(p, v)`:
  `({ typeof(p) __new = (v); WRITE_ONCE(p, __new); })`

`READ_ONCE(x)` may instead be defined as `__READ_ONCE(x)` and `WRITE_ONCE(x,
value)` as `__WRITE_ONCE(x, value)`, with the helper carrying the body above.
The helper, and for `rcu_assign_pointer` the `WRITE_ONCE` it calls, must have
the recognized definition where the macro is used. The body is the evidence
that the checked operation is the macro's meaning, so a macro with one of
these names and any other body is expanded as written, like any macro: a
`likely(x)` defined as `(x)` is its argument. So is a use whose argument names
a local its body declares, `__value`, or `__new` for `rcu_assign_pointer`: the
body's own variable hides the caller's. For the same reason an
`rcu_assign_pointer` body that names its own local `__value` is not recognized:
the `WRITE_ONCE` in it would store its own uninitialized `__value`. A call spelled with one of these
names that no definition expands is refused, including a call to a C function
with that name. Units imported from a compiler's preprocessed output do not
use this projection; their macros arrive already expanded.

<!-- verified-example: mdtests/a_write_once_macro_with_another_body_keeps_its_own_meaning.md -->
<!-- verified-example: mdtests/a_write_once_helper_with_another_body_keeps_its_own_meaning.md -->
<!-- verified-example: mdtests/a_function_named_write_once_is_refused.md -->
<!-- verified-example: mdtests/c_kernel_macro_local_hides_an_argument.md -->
<!-- verified-example: mdtests/c_kernel_macro_local_hides_an_argument_rejected.md -->
<!-- verified-example: mdtests/c_rcu_assign_pointer_storing_its_own_local_rejected.md -->

`READ_ONCE(x)` reads one supported scalar or object-pointer lvalue and
`WRITE_ONCE(x, value)` writes one such cell. Both evaluate their lvalue and
value operands once; the latter is expression-valued and preserves the stored
value. `rcu_assign_pointer(p, value)` is the statement-form pointer-cell store
used by the sequential profile. `likely(x)` and `unlikely(x)` evaluate `x`
once and are 1 when it is nonzero and 0 otherwise, as a `long`, so `likely(5)`
is 1 (`mdtests/c_likely_and_unlikely_are_zero_or_one.md`). The prediction is not
a proof assumption.

Each supported access emits a distinct ordered sequential access event and
updates the checked symbolic memory state. Pointer values retain their C
type and allocation provenance. These events do not assert atomicity,
inter-thread visibility, release/acquire ordering, RCU grace periods, or the
absence of data races, and they cannot discharge a contract requiring any of
those properties. The selected sequential profile rejects atomic, fence,
release/acquire, and other concurrency-only builtins instead of assigning
them sequential meanings.

The primitive projection is limited to the modeled scalar and object-pointer
cells. It does not extend the separate restrictions on volatile pointer-valued
objects, volatile aggregates, or unsupported qualifier depth.

<!-- verified-example: mdtests/sequential_kernel_access_primitives.md -->
<!-- verified-example: mdtests/sequential_kernel_access_primitives_rejected.md -->

## Function-local scalar statics

A function may declare a supported scalar with `static`, for example
`static int32 calls = 0;`, or a scalar array with fixed or inferred bounds, such
as `static int32 values[3] = {1, 2};`. The initializer is applied once at
program startup; ordinary function entry preserves the current state instead of
restoring that value. Later calls and recursive frames reuse the same object.
An omitted initializer means zero,
and explicit integer initializers use the same bounded constant-expression
subset as file-scope globals. Array initializers are applied
element-by-element, and omitted trailing elements are zero-filled.
Adding `const` to a supported static scalar or scalar table gives it the same
stable function-qualified storage with read-only backing memory; mutation of
the object remains rejected.

The owning function's contracts can name a scalar static directly and authorize
its one-cell writes with `owns calls`. Array statics are named by
their elements and authorize their storage with a range such as
`owns values[0..3]`; `old(values[i])` refers to the function-entry value of
that element. A static struct can use a positional or designated compile-time
initializer, such as `static struct state state = {.value = 3, .ready = 1};`;
omitted fields become zero and the object still uses stable function-qualified
storage. A static array of structs can use nested positional groups or literal
element designators, such as `static struct state states[2] = {[1] =
{.value = 5, .ready = 1}};`, and its indexed fields can be named in
ownership clauses such as `owns states[1].value[0..1]`. A later initializer for
the same member or element replaces the earlier one completely
(`mdtests/c_static_repeated_designator.md`). These designated forms apply to
static-storage aggregates. Automatic/local aggregate values and fixed-dimensional
struct arrays also support the designators described in the
[struct subset](#struct-subset). Scalar static arrays support fixed multidimensional shapes
and an omitted outer bound inferred from non-empty nested positional rows.
One-dimensional scalar static arrays may also infer their bound from non-empty
positional initializers. Multidimensional aggregate arrays, uninitialized
incomplete arrays, non-literal
designators, and dynamic or non-literal initialization remain unsupported.

<!-- verified-example: mdtests/static_array_parity_aggregate.md -->
<!-- verified-example: mdtests/static_array_parity_scalar.md -->
<!-- verified-example: mdtests/static_array_parity_multidimensional.md -->
<!-- verified-example: mdtests/static_array_parity_fixed_multidimensional.md -->

<!-- verified-example: mdtests/static_local_arrays.md -->
<!-- verified-example: mdtests/aggregate_static_effect.md -->
<!-- verified-example: mdtests/initialized_aggregate_static_arrays.md -->
<!-- verified-example: mdtests/aggregate_array_static_effect.md -->
<!-- verified-example: mdtests/designated_aggregate_static_objects.md -->

## Automatic declaration references

A C parameter or automatic local has a typed declaration identity. Its ordinary
source name resolves in the current lexical scope; shadowing does not rename
the C variable or create a generated variable.

Use `f.statement(2).local(x)` to name the `x` declared by that source statement.
Nested source statements chain as `f.statement(2).statement(0).local(x)`.
The canonical forms `f.parameter(i)` and `f.local(i)` use separate zero-based
ordinals: signature position for parameters, declaration introduction order for
automatic locals throughout the body. These references remain unambiguous when
the source reuses a name. Qualify an ambiguous function with its source,
for example `"file.c"::f.local(0)`, or a declared source alias.

Diagnostics, traces, and `click expand` write a declaration by its source name
when that name is unambiguous: no other parameter, automatic or `static` local
of the function, and no file-scope object declared before it, has the same
name, and the name is not a Click word such as `result` or `old`. Otherwise
they write the canonical `"file.c"::f.local(i)` or `"file.c"::f.parameter(i)`.

A declaration is distinct from each execution instance of its storage. Loop
re-entry and recursive calls allocate distinct instances. Raised pointer
addresses can name an exact instance with `f.local(i).storage(implicit)`,
`.storage(parameter)`, `.storage(lifetime, n)`, or `.storage(frame, n)`.
These are byte pointers to storage identities, including after a lifetime ends;
forming such a proof term grants no permission to access the storage. Typed
pointer casts and `byte_offset` retain the ordinary pointer syntax.

<!-- verified-example: mdtests/c_declaration_references.md -->
<!-- verified-example: mdtests/c_aggregate_declaration_references.md -->

## Static declaration references

A function's `static` objects use `f.static(i)`, counting static declarations
in source order separately from automatic locals. A file-static object uses
`"file.c"::static(i)` (or a declared source alias); compatible redeclarations
keep the same ordinal. The file owner is the root translation unit, including
for code brought in through a header. Externally linked objects retain their
ordinary C symbol names.

These references preserve scalar types, struct layouts, and array dimensions.
They remain usable from another function after a static object's pointer
escapes. Each static declaration has one storage identity for the whole program,
written `f.static(i).storage()` or `"file.c"::static(i).storage()`. These storage
forms are byte pointers and supply no permission to read or write. Scalar reads
use the surrounding selected memory, including `old(...)`; volatile reads are
subject to the ordinary specification restrictions.

<!-- verified-example: mdtests/c_static_declaration_references.md -->

## String literals

A proof names a function body's literal object with `f.string_literal(i)`.
The zero-based ordinal counts literal objects in source order, after adjacent
string concatenation, including format strings passed to `snprintf`.
`"file.c"::f.string_literal(i)` is the fully qualified form; a declared C source
alias also qualifies the function. Bare `f` requires an unambiguous owner.
Indexing and pointer casts use the ordinary pointer syntax. A qualified native
pointer view is written `f.string_literal(0) as (const uint8 *)`; `volatile`
and `const volatile` pointer targets also retain those qualifiers when raised.
An unqualified byte cast continues to inherit a source const view. The literal has its
own static, read-only storage and introduces no C local. A pointer escaping its
function retains this identity. Equal text in distinct occurrences has distinct
source references without a guarantee that their storage differs: C permits
pooling identical strings. Raising and expansion retain the source reference.

<!-- verified-example: mdtests/string_literal_source_reference.md -->
<!-- verified-example: mdtests/string_literal_source_reference_out_of_range.md -->

Click accepts basic ASCII string literals in expressions, such as `"ok\\n"`.
Adjacent basic literals are concatenated as in C, so `"hello, " "world"`
creates one literal object.
String literals accept the same simple, octal, and hexadecimal escapes as
character literals. An octal escape ends after three digits, so `"\\0012"` is
the byte 1 followed by `2`.
Each literal sequence is represented as a fresh array of plain
`char` with one explicit trailing NUL byte. The expression has the
array-to-pointer behavior of a local byte array, so the result can be returned,
indexed, or passed to a function expecting `uint8*`. Like any character
pointer, the literal may also initialize, be assigned to, or be returned as a
`uint8*` without a cast, which reads its bytes as unsigned on every target
(`mdtests/a_string_literal_returned_as_a_uint8_pointer_reads_its_bytes.md`,
`mdtests/a_string_literal_initializing_a_uint8_pointer_reads_its_bytes.md`,
`mdtests/a_string_literal_assigned_to_a_uint8_pointer_reads_its_bytes.md`).
Separate occurrences can share storage, including a common suffix.
For example, `"hello" + 1` and `"ello"` may compare equal or unequal
(`mdtests/overlapping_string_literals_undecided.md`), and no proof shows two
occurrences `separate` (`mdtests/equal_string_literals_are_not_separate.md`).
A resource that owns bytes of two occurrences is therefore not lent as a view
(`mdtests/two_string_literals_do_not_back_a_view_of_a_pair.md`,
`mdtests/a_folded_pair_of_string_literals_is_not_lent.md`).
Each literal retains its own readable bytes (`mdtests/overlapping_string_literals_read.md`).
A function views its literals, those of the functions it calls directly, and
those the contracts of these functions name
(`mdtests/a_string_literal_returned_through_two_functions_is_read.md`), and never
owns them. It cannot fold one into a resource that owns it, or `produces` it for a
caller (`mdtests/a_returned_string_literal_is_not_owned.md`,
`mdtests/two_folded_string_literals_are_not_separate.md`). A contract returns a
literal by naming it, as in `ensures result == f.string_literal(0);`, and the
caller can then read its bytes (`mdtests/string_literals_call.md`,
`mdtests/a_returned_choice_of_string_literals_is_read_by_the_caller.md`) and pass the
pointer to a function that views them
(`mdtests/a_returned_string_literal_is_passed_to_a_callee_that_views_it.md`).
A view of a literal or of a file-scope constant ends inside the object
(`mdtests/a_callee_does_not_view_a_string_literal_past_its_end.md`,
`mdtests/a_callee_views_constant_storage_up_to_its_end.md`).
The storage is stable across calls and remains
read-only even after the pointer is copied to another local; an indirect store
through that pointer is undefined behavior. A literal is never a local or
`static` object, so a store to one does not change it
(`mdtests/a_string_literal_is_distinct_from_a_local_array.md`). Clang can store
a literal and a `const` object with external linkage once, so Click leaves
undecided whether the two share storage
(`mdtests/a_string_literal_may_be_an_external_constant_array.md`). A pointer
comparison tells a literal from a writable object with external linkage
(`mdtests/a_string_literal_is_not_a_writable_external_array.md`), but a
comparison of their `uint64` addresses does not. The
existing `viewable` byte-range interface can describe reads from the literal.

A literal may also initialize an element of a `static`
pointer table, such as Linux's
`static const char *const units_10[] = { "", "k", "M", ... };`. A table of
such tables, `static const char *const *const units_str[] = { units_10,
units_2 };`, takes each table's first-element address; this array-to-pointer
conversion applies to any static array named in a static pointer initializer
(`mdtests/string_get_size_unit_tables_are_static_string_pointer_tables.md`).
An element read keeps the table's pointee qualification, so initializing a
`char *` from `units_10[i]` is refused
(`mdtests/a_string_pointer_table_element_keeps_its_const_pointee.md`).

A file-scope pointer or pointer table can use a literal initializer.
`"file.c"::static.string_literal(i)` names the literal in the defining
translation unit, including a file with only data declarations. File-scope
ordinals count separately from each function's ordinals. A mutable pointer
can be reassigned while the literal bytes stay read-only.

<!-- verified-example: mdtests/file_scope_string_pointer_table.md -->
<!-- verified-example: mdtests/file_scope_literal_cross_file.md -->

A literal is also a C string by construction. A call whose contract views
`click::c::string::cstr_at(p, n)` for a value parameter `n`, or any composite resource whose every piece is
string-literal bytes, for a pointer `p` into a literal takes that view from
the literal: its bytes decide the resource's body facts and fix the
instance's `len`, and since no path can write them the view is intrinsic read
authority, as a `views` of read-only memory is, never a borrow. `strlen("abc")`
and `strlen("abc" + 1)` take it, in the program entry too
(`mdtests/a_program_entry_string_literal_provides_its_c_string_view.md`). A
length the bytes do not give is refused
(`mdtests/a_string_literal_view_has_only_its_own_length.md`). A pointer a
fact states equal to one literal takes the literal's view too, such as a table
entry at an index the facts fix. A variadic `snprintf` call that reaches
the pointer through `stdio::string_arg` needs an explicit `cstr_at` view of
that pointer; a stated equality alone does not supply the iterated view
(`mdtests/a_stated_pointer_equality_reaches_a_string_literal_view.md`,
`mdtests/a_snprintf_string_arg_needs_an_explicit_view.md`). A
pointer stated equal to two literals takes neither view
(`mdtests/a_pointer_stated_equal_to_two_literals_views_neither.md`). A pointer chosen
by a symbolic table index is not a literal pointer on any one path, so a proof
splits on the index first. Wide literals, non-ASCII
characters, and unsupported escapes remain outside supported C; adjacent basic literals
are supported.

<!-- verified-example: mdtests/string_literals.md -->
<!-- verified-example: mdtests/string_literals_call.md -->
<!-- verified-example: mdtests/string_literals_reject_write.md -->
<!-- verified-example: mdtests/concatenated_string_literals.md -->

## Hosted standard output

The projected `<stdio.h>` links `stdout` to the const pointer declared in
`library/c/stdio.interface.click`. The pointee type is incomplete.
C execution, sidecar contracts and standalone theorems use the same
`stdout` value. A proof can cite `stdout_non_null()` for the non-null
guarantee.

Hosted startup supplies one `click::c::stdio::stream(stdout)` instance
with an empty write history. A `main` contract can name it with a single
`owns` clause. The stream resource carries proof state for the C handle.
Other program-entry preconditions remain unsupported.

<!-- verified-example: mdtests/hosted_stdout_stream_follows_file_pointer_alias.md -->

## Variadic calls

A call to a function declared with `...` passes its variable arguments to
the function's `extern` contract as one value, the contract's last
parameter, written `...args`. Its type is `List<VarArg>`, one element per
variable argument in source order. The [stdarg declarations](../library/index.md#clickcstdarg)
define one constructor, `VarArg::Arg(kind, payload)`. Its first field is
a `CArgType` descriptor and its second is an [`any` package](index.md#packages).
C applies the default argument promotions once (C11 6.5.2.2p6-7).

| Argument type | Descriptor | Payload type |
| --- | --- | --- |
| `_Bool`, `char`, `signed char`, `unsigned char`, `short`, `unsigned short`, `int` | `Int` | `int32` |
| `unsigned int` | `UInt` | `uint32` |
| `long` | `Long` | `int64` |
| `long long` | `LongLong` | `int64` |
| `unsigned long` | `ULong` | `uint64` |
| `unsigned long long` | `ULongLong` | `uint64` |
| `char *`, string literal | `CharPtr` | `uint8*` |
| `const char *` | `ConstCharPtr` | `uint8*` |
| `int *` | `IntPtr` | `int32*` |
| `const int *` | `ConstIntPtr` | `int32*` |

A typedef has its target's descriptor. The suffixes of `7L`, `7LL`,
`7UL` and `7ULL` select four distinct descriptors, including after
unary minus. Arrays decay to pointers to their
first element. A pointer keeps its address, offset and provenance. Plain
`char` uses a byte view on both character ABIs. A null pointer keeps its
declared type. A package conveys no authority to read or write memory.
A pointer to volatile data is outside the supported subset.

**Migration.** Replace the former payload-specific constructors such as
`VarArg::Int(v)` with `VarArg::Arg(CArgType::Int, pack(v))`. Pattern
matches first bind the two fields and then test the package. Check the
descriptor whenever C distinguishes types that have the same Click
representation. The verifier checks a package's tag independently of its
sibling field. A specification can construct a mismatched pair.

Once the contract has checked the promoted C type, a generic helper with
`T: Packable` can use a fallback of type `T` to select the payload. For
example, a fallback of type `int64` matches both `long` and `long long`.

<!-- verified-example: mdtests/variadic_generic.md -->
<!-- verified-example: mdtests/variadic_int_pointer.md -->
<!-- verified-example: mdtests/variable_arguments_are_promoted.md -->

A view of a named parameter can cover a pointer extracted from the list
when the contract relates that pointer to the parameter and bounds its
offset.

A specification function call can also supply a whole argument of a
declared resource in a function contract. For example, if `text(args)`
extracts the first character pointer, `views string::cstr_at(text(args), n);`
requires a string view at that address. Before stepping the call, prove
that the extracted pointer equals the address covered by the caller's
view. The equality alone grants no read permission.

<!-- verified-example: mdtests/variadic_pointer_resource.md -->
<!-- verified-example: mdtests/spec_call_resource_argument.md -->
<!-- verified-example: mdtests/spec_call_resource_missing_view.md -->

<!-- verified-example: mdtests/variadic_char_pointer_read.md -->
<!-- verified-example: mdtests/variadic_pointer_needs_a_view.md -->

The contract states what the function requires and ensures with ordinary
Click functions over that list:

<!-- verified-example: mdtests/a_variadic_contract_reads_its_variable_arguments.md -->
```click
function first_int(args: List<VarArg>) -> int32 {
    match args {
        List::Nil => 0,
        List::Cons(head, tail) => match head {
            VarArg::Arg(kind, payload) => match payload {
                pack<int32>(value) => if kind == CArgType::Int { value } else { 0 },
                _ => 0,
            },
        },
    }
}

extern int32 first(int32 count, ...args) {
    requires first_is_int(args);
    ensures result == first_int(args);
}
```

At the call `first(2, a, b)`, with `int a` and `unsigned int b`, `args` is
`List::Cons(VarArg::Arg(CArgType::Int, pack(a)), List::Cons(VarArg::Arg(CArgType::UInt, pack(b)), List::Nil))`. A
precondition over the list is proved like any other; one that evaluates a
`match` over the list is proved with `close()` in a `have` before the step,
or with `reveal` when the function is recursive
(`mdtests/a_variadic_contract_reads_its_variable_arguments.md`). A call
whose list breaks the precondition is refused with the list spelled out
(`mdtests/a_variable_argument_that_breaks_its_contract_is_refused.md`);
`mdtests/variable_arguments_are_promoted.md` shows each case, and a call
with no variable arguments passes `List::Nil`.

The contract has `...args` exactly when C declares the function with
`...`; either mismatch is refused
(`mdtests/a_variadic_contract_without_variable_arguments_is_refused.md`,
`mdtests/variable_arguments_on_a_fixed_arity_function_are_refused.md`). A
variable argument of another type, such as a `long *` or a `double`, is
refused at the call's line
(`mdtests/a_variable_argument_of_an_unmodeled_type_is_refused.md`).
`printf`, `fprintf`, and `snprintf` have Click contracts over their variable
arguments ([formatted output](#formatted-output)).

## Formatted output

On the hosted target, `printf(format, ...)` writes to `stdout` and
`fprintf(file, format, ...)` to its `FILE *` argument. Both use the
projected `<stdio.h>` and require ownership of the target handle's
`stream`. The model supports formats of ordinary characters, `%%`, and the
integer conversions `%d`, `%i` and `%u` with an optional `0` flag, a field
width of at most four digits, and an `l` or `ll` length modifier. Each
attempt adds the requested characters and the return value to the front of
`write_history`. The return is the character count on success or negative
on error. A failure can produce partial output, and success can leave data
buffered. The [stdio specification library](../library/index.md#clickcstdio)
defines `write_requests` for projecting the history onto just the requests.

The descriptor has to agree with the modifier. For example `%ld`
requires `Long` and `%lld` requires `LongLong`, both with an `int64`
payload. Swapping the arguments fails the format precondition.

<!-- verified-example: mdtests/printf_integer_rank.md -->
<!-- verified-example: mdtests/printf_long_requires_long.md -->
<!-- verified-example: mdtests/printf_long_long_requires_long_long.md -->
<!-- verified-example: mdtests/variadic_malformed_pairs.md -->

`fprintf` has one Click contract, `library/c/fprintf.interface.click`, and
`printf` has the same contract with the stream `stdout`,
`library/c/printf.interface.click`; the C front end's name table selects each
for its projected declaration. Both read the caller's view of the format
as a C string of length `n`. The precondition
`click::c::stdio::format_accepts` checks the promoted C descriptors at
each conversion. The precondition `click::c::stdarg::well_typed` checks
each package tag against its descriptor. A specification that constructs
a pair by hand can check it with `click::c::stdarg::payload_matches`.
The contracts state the characters written as
`click::c::stdio::format_output` and their count as
`click::c::stdio::format_length`. C evaluates any remaining arguments
and ignores their values (C11 7.21.6.1p2). The contract reads any format the caller views,
but a format other than a string literal also needs the stream's write shown
separate from the caller's view of it, which the abstract `stream` resource
cannot yet state; a string literal's storage is separate by construction, so
in practice the format is a literal. For a literal
format, `close()` evaluates these functions one level at a time, so a
caller's proof states the output it expects with no written steps
(`mdtests/printf_and_fprintf_share_the_streams_write_history.md`,
`mdtests/fprintf_ignores_arguments_its_format_does_not_convert.md`,
`mdtests/printf_writes_integer_conversions.md`). A conversion's characters
are `click::c::stdio::argument_output` of its argument, so a postcondition
that names them for a symbolic argument follows from the format's
evaluation (`mdtests/printf_states_the_characters_of_a_conversion.md`, with one `have` for the evaluation). A
conversion Click does not model, or an argument its conversion does not
read, is refused at the precondition
(`mdtests/printf_refuses_a_conversion_it_does_not_model.md`,
`mdtests/fprintf_refuses_an_argument_its_conversion_does_not_read.md`). A string literal's bytes
are known after any call, since no C function may modify them, so a hosted
`main` that prints a literal states its output with no written steps.

`click verify` reports both as C library interfaces. Hosted `main` may use the original K&R
`main() { ... }` spelling, and reaching the end of a hosted parameterless
`int main` returns zero. The original example is in
`examples/hello-world/`.

<!-- verified-example: mdtests/printf_and_fprintf_share_the_streams_write_history.md -->

A call to `snprintf`, declared as `int snprintf(char *s, size_t n, const char
*format, ...)`, uses the variadic contract in `library/c/snprintf.interface.click`.
`click verify` reports it as `C library: snprintf`. The C front end packages
arguments after the format into `List<VarArg>` using the ordinary promotion
rules. The caller may pass a variable format if it can prove the format's
content. The contract accepts ordinary bytes, `%%`, `%c`, `%s` and the
same signed and unsigned decimal conversions as the stream contracts,
including `l` and `ll`. Decimal fields support zero padding and a width
up to 4096. Unsupported conversions and mismatched argument types or
counts create an invalid field, whose length exceeds the result bound.

The C call supplies the format and arguments. A string literal or a
unique matching `cstr_at` view supplies the format's length `n`. A proof
can still specify `n` explicitly. The call map gives `count`, the number
of `%s` fields, `lengths`, their lengths in order, and `fields`, the
complete output plan. Click checks the plan against the format at call
entry. Each `%s` also requires a `click::c::string::cstr_at` view for the
selected pointer and length.

An empty format with no arguments uses
`step(snprintf, { count: 0, lengths: List<uint64>::Nil, fields: List<PrintField>::Nil })`.

<!-- verified-example: mdtests/snprintf_with_a_variable_format.md -->
<!-- verified-example: mdtests/snprintf_integer_rank.md -->
<!-- verified-example: mdtests/snprintf_length_modifiers.md -->
<!-- verified-example: mdtests/snprintf_character_and_percent.md -->
<!-- verified-example: mdtests/snprintf_wrong_rank.md -->

The contract owns `uninitialized(buffer[0..size])`, accepts an unwritten
buffer, and bounds `size` and the output count by `INT_MAX`. It returns the
full output count even when the buffer clips it. It states each byte written
before the terminator through `stdio::output_byte(fields, k)`, and states the
terminator at the output count if it fits or at `size - 1` otherwise. Each
written byte is defined. The `PrintField`, `PrintByte`, and formatting helpers
live in `click::c::stdio`; import that module in proofs that name them.

## Named function contracts

`contract` before a C function declaration names an interface instead of
declaring a function. The declaration's name is the contract's name, and its
signature is the function type the interface applies to. A named contract has
no proof, `decreases`, or `constructs` clause.

A named contract declares a resource handle with a named `owns` or `consumes`
clause, as a verified function does:

<!-- verified-example: mdtests/contract_resource_parameters.md -->
```click
contract int32 Read(int32* p) {
    owns cell: marked_cell(p);
    ensures cell.revision == old(cell.revision);
}
```

The resource is declared in the linked fixture. `owns cell: marked_cell(p);`
declares the handle `cell` and requires and returns ownership of the instance
a call binds to it. In declaration order, the handles are the contract's proof
parameters.

A step binds each handle to an instance by name, as a call step binds a
callee's binders: `step(Read, { cell: first })`. The caller must bind `first`
through named ownership. A missing, unknown, or repeated handle, a wrong
resource family, and one exclusive instance for two handles are rejected.
Explicit callback applications transport opaque instances and check their
resource arguments against the actual C arguments. Returned instances keep
their identities but get fresh symbolic fields; only explicit guarantees
relate those fields to the call-entry values. Unselected instances remain
framed. Concrete function refinement for contracts with handles and ordinary
inline-call instance transport are not supported.

A contract without handles is selected by its name alone:

<!-- verified-example: mdtests/contract_explicit_empty_application.md -->
```click
contract int32 Identity(int32 x) {
    ensures result == x;
}
```

Use `step(Identity)` to select that contract. The C argument `x` comes from
the C call, not from the proof application. The retired forms
`contract Name(handle: R(...)) for T(...)`, `step(Name())`, and
`step(Name(instance))` are refused with their replacements.

An explicit refinement theorem checks the resource and write clauses before
running the proof of the contracts' pure conditions. The target contract must
supply the resources the source requires and cover the writes the source permits.
The resources the source returns, together with any resources it leaves
untouched, must supply the resources the target promises to return.

Framing preserves the resources the source leaves untouched. Explicit
refinement can frame memory, composites, tokens, and owned instances of
supported resources. Owned memory and resource instances must have unit
quantity for this check. Other resource families, access modes, or quantities
needed for framing report `unsupported` and name the first blocking resource
or family. Extending this check requires using the resource family's checked
split and composition rules, then proving that the source returns enough
resources to reconstruct the target's promises with the untouched frame.

A named contract can also take values that are fixed where it is attached to
a function, declared in its body as `let name: type;`, with a scalar type and
no initializer. In declaration order these are its value parameters. They are
not part of the function type the contract applies to:

<!-- verified-example: mdtests/named_contract_value_parameter.md -->
```click
contract int32 Adds(int32 x) {
    let amount: int32;
    requires 0 <= x and x <= 1000;
    requires 0 <= amount and amount <= 1000;
    ensures result == x + amount;
}
```

Attaching the contract names every value parameter once, as a map after the
function: `requires Adds(f, { amount: k });`. A call through `f` then binds
`amount` to `k` beside the call's arguments. Passing `&add3` where
`Adds(f, { amount: 3 })` is needed checks `add3`'s contract against `Adds`
with `amount` fixed to `3`. An unknown, missing, or repeated name is refused.
A refinement theorem may conclude a contract with value parameters, fixing
them as an attachment does: `ensures Adds(&add3, { amount: 3 }) by {
reveal(Adds(&add3, { amount: 3 })); close(); }`, whose `reveal(Adds(&add3, { amount: 3 }))` opens the obligation with
`amount` bound to `3`. An abstract refinement fixes the values of both its
source fact and its conclusion, `requires Adds(f, { amount: 3 }); ensures
Shifts(f, { offset: 3 })`. See
`mdtests/named_contract_value_parameter_refinement_theorem.md` and
`mdtests/named_contract_value_parameter_contract_refinement_theorem.md`. An
execution theorem fixes them the same way, `theorem t() executes add3(int32
x) { ensures Adds(&add3, { amount: 3 }) by { step(); close(); } }` or, from a
source fact, `requires Adds(f, { amount: 3 }); ensures Shifts(f, { offset: 3
})`: its one checked call is proved with the target's value parameters at
the conclusion's values
(`mdtests/named_contract_value_parameter_execution_theorem.md`).

A top-level `contract` block defines a reusable behavioral interface without
declaring a concrete C function:

<!-- verified-example: mdtests/c_named_function_contract.md -->
```click
contract int32 Comparator(int32 left, int32 right) {
    requires 0 <= right;
    requires right <= left;
    ensures result == left - right;
}
```

Applying the contract name as a proposition attaches that interface to one
function-pointer value:

<!-- verified-example: mdtests/c_named_function_contract.md -->
```click
int32 apply(int32 (*callback)(int32, int32), int32 left, int32 right) {
    requires Comparator(callback);
    requires 0 <= right;
    requires right <= left;
    ensures result == left - right;
}
```

At the indirect call, Click looks up contracts indexed by the exact symbolic
pointer. It checks the named preconditions, applies the postconditions,
resource transition, and owned footprint through the ordinary
verified-call rule. It does not enumerate project functions or infer behavior
from a matching C signature. Contract applications are type-checked against
the complete modeled function-pointer signature.

For a callback read through an initialized constant table, a checked equality
such as `cb == &table` and permission to read the slot establish its target.
After applying the target's
contract theorem, `have Invoke(cb->call) by { close(); }` records that
contract for the read pointer. The captured state and complete callback
signature must match.

<!-- verified-example: mdtests/function_pointer_read_uses_checked_address_equality.md -->

When several named contracts are known for the same symbolic pointer, their
preconditions are checked against the same pre-call state. Contracts whose
requirements cannot be established do not contribute guarantees. If none
applies, the call fails with a precondition or resource diagnostic. Argument
evaluation is shared, and applicable resource-free interfaces
constrain one result rather than creating separate execution paths. For
example, a lower bound and an upper bound can jointly establish result equality.
Separate calls still have separate symbolic results.

If exactly one interface applies, it uses the ordinary resource transition and
owned footprint. When several resource interfaces apply, write
`step(Buffered)` to choose the named contract for the function-pointer call at
the current frontier. The contract must be known for that pointer or a checked equal pointer, with
the same call signature, and its requirements must hold; an invalid choice never falls back
to another contract. The choice applies to this step only and is retained in
the checked proof and its expansion. For a direct call, establish the named
contract for the called function's address. A [source alias](../../concepts/sidecars.md)
can select the definition in both `executes first::helper()` and
`ReturnsOne(&first::helper)`. After `apply(first_returns_one())`,
`step(ReturnsOne)` selects that contract for a call to the same definition.
See `mdtests/qualified_inline_function_executes.md`. A non-call statement
cannot use this form of `step`.

The selected contract supplies the single resource transition and owned
footprint. Other applicable interfaces retain their resource-independent scalar
and sequence guarantees over that same result and memory, including supported
`old` memory expressions. Resource-dependent clauses, such as conditions on
`count`, belong to the selected model; they are not interpreted using another
model's ledger. Alternative ownership is never added as a second spendable
copy. Use ordinary `fold` and `unfold` to change representation afterward.

Forming `Comparator(&compare)` checks the verified (or explicit external)
contract of `compare` against the named contract. Parameter names are binders
and need not use the same names, and the formed fact is indexed by the
concrete address `&compare`. The check is behavioral refinement: the named
preconditions must imply the concrete function's preconditions, and the
concrete function's postconditions, together with the named preconditions,
must imply the named postconditions. A contract like `Comparator`, whose
clauses read no memory, needs nothing further. The proposition classes
formation admits and excludes, the extra resource conditions a memory-reading
clause carries, the exactness rule it follows, and the pairing it needs for a
contract with resource handles are in
[Automatic formation at `&f`](index.md#automatic-formation-at-f).

A refinement outside that route is stated as a closed pure theorem, whose proof
spells the step with `all`, `close()`, `intro`, `have`, or `rewrite`. `apply` the theorem
before the call that needs the contract.

When refinement depends on a conditional footprint, state it as a closed pure
theorem. The conclusion applies the named contract to one concrete function
address. `reveal(Contract(callback))` introduces arbitrary values for the contract's
call parameters, after which an ordinary proof can use explicit logical cases:

<!-- verified-example: mdtests/c_named_function_contract_refinement_theorem.md -->
```click
theorem set_one_is_make_positive() {
    ensures MakePositive(&set_one_if_active) by {
        reveal(MakePositive(&set_one_if_active));

        if active != 0 {
            close();
        } else {
            close();
        }
    }
}
```

The theorem is reusable like any other proved theorem; `apply` can introduce
its contract fact before passing the concrete pointer to a higher-order
function. After opening the contracts, the body uses the ordinary
non-execution proof engine: `have`, theorem application, rewriting,
quantifier tactics, and logical cases work as in other proposition proofs.
There is no execution frontier, so execution tactics are unavailable.
The kernel constructs the arbitrary call states and checks resource/effect
compatibility; the proof establishes the requirement and guarantee
implications. It does not inspect unrelated project functions or enumerate
combinations of footprint guards.

<!-- verified-example: mdtests/c_named_contract_ordinary_have_apply.md -->
<!-- verified-example: mdtests/c_named_contract_ordinary_old_rewrite.md -->
<!-- verified-example: mdtests/c_named_contract_ordinary_quantifier.md -->
<!-- verified-example: mdtests/c_named_contract_ordinary_rejects_execution.md -->
<!-- verified-example: mdtests/c_named_contract_ordinary_rejects_missing_premise.md -->

The same proof may explicitly open stateful predicates used by either
interface. After the contract itself is open, `reveal(predicate(args))` opens the
selected application in the local comparison. This remains an explicit proof step: direct function
pointer formation does not unfold a predicate whose opaque interface differs,
and naming an unrelated predicate grants no authority. Ordinary `close()` may
select a needed predicate unfolding and record it in its certificate. The
unfolded body uses the same symbolic entry and post-call memories as ordinary scalar refinement,
including `old` arguments. Predicate unfolding composes with written `if`
cases, helper facts, and other ordinary logical tactics.

Refinement also accepts finite sequence literals, concatenation, equality,
inequality, and membership whose elements use supported scalar expressions
over current or `old` memory. Integer sequence equality supplies its element
equalities to the local proof; concatenation preserves element order. For
example, a callback that reverses a pair refines an interface permitting
either the original pair or its reversal. Entry and post-call values remain
distinct, and the ordinary resource and owned-footprint checks still apply.

<!-- verified-example: mdtests/c_named_contract_sequence_refinement.md -->
<!-- verified-example: mdtests/c_named_contract_sequence_refinement_abstract.md -->
<!-- verified-example: mdtests/c_named_contract_sequence_refinement_concat.md -->
<!-- verified-example: mdtests/c_named_contract_sequence_refinement_membership.md -->
<!-- verified-example: mdtests/c_named_contract_sequence_refinement_precondition.md -->
<!-- verified-example: mdtests/c_named_contract_sequence_refinement_stronger_requirement.md -->
<!-- verified-example: mdtests/c_named_contract_sequence_refinement_wrong_length.md -->
<!-- verified-example: mdtests/c_named_contract_sequence_refinement_wrong_state.md -->
<!-- verified-example: mdtests/c_named_contract_sequence_refinement_wrong_permutation.md -->
<!-- verified-example: mdtests/c_named_contract_sequence_refinement_extra_write.md -->

The same judgment relates two contracts for an arbitrary callback. Pure
theorem parameters write a function-pointer type with a nameless C declarator:

<!-- verified-example: mdtests/c_named_contract_refines_named_contract.md -->
```click
theorem exact_increment_is_progress(
    step: void (*)(int32*)
) {
    requires ExactIncrement(step);
    ensures ProgressPair(step) by {
        reveal(ExactIncrement(step));
        reveal(ProgressPair(step));
        close();
    }
}
```

Both contracts must be revealed, in either order. The target contract's call
parameter names are the arbitrary call-argument binders available to explicit
case splits. The resulting universally quantified implication can be applied
to any exact symbolic callback carrying the source fact. Certification
instantiates only theorem authorities named by the proof; it does not scan
ambient contracts or project functions. Preconditions, postconditions,
resources, and owned footprints use the same refinement rules as a concrete
implementation.

<!-- verified-example: mdtests/c_named_function_contract_refinement.md -->
<!-- verified-example: mdtests/c_named_function_contract_refinement_resources.md -->
<!-- verified-example: mdtests/c_named_function_contract_rejects_stronger_precondition.md -->
<!-- verified-example: mdtests/c_named_function_contract_rejects_weaker_postcondition.md -->
<!-- verified-example: mdtests/c_named_function_contract_rejects_extra_effect.md -->
<!-- verified-example: mdtests/c_named_function_contract_refines_stateful_postcondition.md -->
<!-- verified-example: mdtests/c_named_function_contract_rejects_weaker_stateful_postcondition.md -->
<!-- verified-example: mdtests/c_named_function_contract_accepts_smaller_mutable_footprint.md -->
<!-- verified-example: mdtests/c_named_function_contract_accepts_symbolic_mutable_subrange.md -->
<!-- verified-example: mdtests/c_named_function_contract_rejects_larger_mutable_footprint.md -->
<!-- verified-example: mdtests/c_named_function_contract_frames_concrete_owned_subrange.md -->
<!-- verified-example: mdtests/c_named_function_contract_rejects_extra_owned_requirement.md -->
<!-- verified-example: mdtests/c_named_function_contract_rejects_missing_owned_return.md -->
<!-- verified-example: mdtests/c_named_function_contract_accepts_borrowed_subrange.md -->
<!-- verified-example: mdtests/c_named_function_contract_accepts_symbolic_borrowed_subrange.md -->
<!-- verified-example: mdtests/c_named_function_contract_preserves_ownership_across_borrow.md -->
<!-- verified-example: mdtests/c_named_function_contract_rejects_ownership_from_view.md -->
<!-- verified-example: mdtests/c_named_function_contract_frames_abstract_token.md -->
<!-- verified-example: mdtests/c_named_function_contract_borrows_abstract_token.md -->
<!-- verified-example: mdtests/c_named_function_contract_rejects_different_token.md -->
<!-- verified-example: mdtests/c_named_function_contract_rejects_consumed_token.md -->
<!-- verified-example: mdtests/c_named_function_contract_rejects_token_ownership_from_view.md -->
<!-- verified-example: mdtests/c_named_function_contract_frames_folded_composite.md -->
<!-- verified-example: mdtests/c_named_function_contract_borrows_folded_composite.md -->
<!-- verified-example: mdtests/c_named_function_contract_rejects_different_composite.md -->
<!-- verified-example: mdtests/c_named_function_contract_rejects_consumed_composite.md -->
<!-- verified-example: mdtests/c_named_function_contract_does_not_unfold_composite.md -->
<!-- verified-example: mdtests/c_named_function_contract_frames_guarded_composite.md -->
<!-- verified-example: mdtests/c_named_function_contract_borrows_guarded_composite.md -->
<!-- verified-example: mdtests/c_named_function_contract_rejects_weaker_guarded_footprint.md -->
<!-- verified-example: mdtests/c_named_function_contract_refinement_solve_guarded_postcondition.md -->
<!-- verified-example: mdtests/c_named_function_contract_refinement_theorem_rejects_false_claim.md -->
<!-- verified-example: mdtests/c_named_function_contract_refinement_theorem_requires_unfold.md -->
<!-- verified-example: mdtests/c_named_contract_refinement_rejects_weaker_source_postcondition.md -->
<!-- verified-example: mdtests/c_named_contract_refinement_rejects_extra_effect.md -->
<!-- verified-example: mdtests/c_named_contract_refinement_unfolds_stateful_predicate.md -->
<!-- verified-example: mdtests/c_named_contract_refinement_unfolds_predicates_on_both_sides.md -->
<!-- verified-example: mdtests/c_named_contract_refinement_unfolds_old_current_predicate.md -->
<!-- verified-example: mdtests/c_named_contract_refinement_solve_unfolds_predicate.md -->
<!-- verified-example: mdtests/c_named_contract_refinement_predicate_not_implicit.md -->
<!-- verified-example: mdtests/c_named_contract_refinement_solve_after_unused_unfold.md -->
<!-- verified-example: mdtests/c_named_contract_refinement_unfolded_predicate_rejects_weak_guarantee.md -->
<!-- verified-example: mdtests/c_named_contract_refinement_predicate_unfold_before_cases.md -->
<!-- verified-example: mdtests/c_named_contract_refines_symbolic_resource_quantity.md -->
<!-- verified-example: mdtests/c_named_contract_refines_folded_composite_quantity.md -->
<!-- verified-example: mdtests/c_named_contract_refinement_rejects_insufficient_quantity.md -->
<!-- verified-example: mdtests/c_named_contract_refinement_rejects_unreturned_quantity.md -->

Memory, abstract-token, and folded-composite resource transitions
support framing and scoped borrowing. Click uses
the named input resources to supply the concrete function's requirements,
preserves everything the concrete function only borrows or does not need as
an inferred frame, and requires the concrete guarantees plus that frame to
provide the named guarantees. Thus a concrete callback may own a smaller
constant or symbolic subrange, or borrow a smaller view from named ownership.
It may not require ownership when the named contract supplies only a view, or
omit ownership the named contract promises to return. The same rule frames
unused abstract tokens and lets concrete callbacks borrow tokens that the
named contract owns. Folded composites follow the same rule as opaque
capabilities. Token and composite names and arguments retain exact identity;
refinement does not unfold a composite to search for matching children.
Symbolic owned quantities use the same inferred-frame rule for abstract tokens
and nonrecursive folded composites. If the named preconditions prove that the
named quantity covers the concrete requirement, refinement subtracts the
concrete quantity as one symbolic resource fact, frames the remainder, and
recombines it with the concrete output. It never enumerates individual units.

Each concrete owned range must be provably contained in a named range. When
conditional resources infer guarded ranges, the concrete guard must imply the
named guard under the named preconditions. Thus an unguarded named range
accepts a guarded concrete range, and a concrete callback may omit a guarded
range entirely; an unguarded concrete range does not fit a guarded named range
unless the named preconditions prove that guard. A closed refinement theorem
can handle guarded post-call memory by explicitly splitting until every
concrete owned guard is decided, and can compare stateful user predicates by
explicitly unfolding their definitions. Stateful algebraic,
resource-relation, `at(...)` memory, and general non-memory resource
refinement remain future work.

Named contracts may use ordinary pure `requires` and `ensures`, resource
requirements and guarantees, and `owns`/`views` clauses. They cannot
contain proof scripts, decreases clauses, or resource-construction authority.
Several distinct contract facts can be packaged in one composite resource,
borrowed through verified helper calls, and composed in an outer pipeline.

<!-- verified-example: mdtests/c_named_function_contract_resources.md -->
<!-- verified-example: mdtests/c_named_function_contract_fields.md -->
<!-- verified-example: mdtests/a_table_of_three_named_callback_contracts_calls_one.md -->
<!-- verified-example: mdtests/c_named_function_contract_mismatch.md -->
<!-- verified-example: mdtests/c_named_function_contract_signature_mismatch.md -->

## External function contracts

A `*.interface.click` file can describe a C function whose implementation is
outside the verified source set. For example,
[`external_identity.interface.click`](https://github.com/clicklang/click/blob/master/mdtests/external_identity.interface.click)
requires a nonnegative argument and promises to return it. The calling sidecar
imports the interface:

<!-- verified-example: mdtests/external_function_contract_call.md -->
```click
import "external_identity.interface.click";
verifying "caller.c";
```

The declaration may use the ordinary `requires`, `ensures`, resource, and
`owns`/`views` clauses. It must contain a contract and cannot carry a
proof script. Calls apply the declaration as an explicit opaque assumption;
Click does not execute a synthesized body or treat the declaration as proof
that an implementation was verified. A caller still has to establish every
declared precondition. Existing inline `extern` blocks in sidecars still
describe the same assumption during the migration.

An `extern` contract may name the program's externally linked file-scope
objects, including records and arrays of records. A file-scope `static`
belongs to its own translation unit and remains private. The caller proves
requirements on globals at the call, when the contract reads their values
(`mdtests/extern_record_storage.md`,
`mdtests/an_extern_contract_reads_a_c_global.md`,
`mdtests/an_extern_contract_requirement_on_a_global_is_checked_at_the_call.md`).
A contract that owns the object may state the value the call leaves in it
(`mdtests/an_extern_contract_writes_a_c_global_it_owns.md`).
The hosted `printf` contract names the linked const value `stdout`.

An external allocator can describe storage returned through a supported data
pointer or pointer-array type. For example,
[`external_alloc.interface.click`](https://github.com/clicklang/click/blob/master/mdtests/external_alloc.interface.click)
supplies allocation authority and ownership of the returned bytes:

<!-- verified-example: mdtests/external_allocator_contract.md -->
```click
import "external_alloc.interface.click";
verifying "external_allocator_contract.c";
```

The allocation authority accepts a modeled data pointer, including `void *`,
independently of how the caller views the storage. The owned range uses the
pointer's logical element width. An interface returning `void *` can cast its
result to `uint8 *` in the owned range to describe the bytes
(`mdtests/an_allocates_result_can_be_a_void_pointer.md`). The `allocation` byte count is the block's
size, an `int32` or a `uint64`. An allocator that takes a `size_t` states
its block's 64-bit size with that count, and owns the block with 64-bit
indices:

<!-- verified-example: mdtests/an_extern_allocator_states_a_size_t_allocation_size.md -->
```click
extern uint8_t* external_alloc(size_t bytes) {
    requires 0u64 < bytes;
    ensures result != 0;
    produces allocation(result, bytes);
    produces result[0..bytes];
}
```

A caller assuming the returned token must have facts that make it fit a heap
block, here `1 <= n <= PTRDIFF_MAX` for its argument `n`, and for
`allocation(result, n * 4u64)` `1 <= n <= PTRDIFF_MAX / 4`; otherwise the
call is refused
(`mdtests/an_extern_size_t_allocation_size_whose_product_may_wrap_is_refused.md`;
[Heap allocation](#heap-allocation) has the rule). The form
`allocation(result, bytes as int32)` under a requirement that bounds `bytes`
stays legal and states a 32-bit block
(`mdtests/an_extern_allocator_states_a_bounded_64_bit_size_as_int32.md`).
A signed 64-bit (`long`) count is refused; it is stated through its
`size_t` conversion
(`mdtests/a_signed_64_bit_allocation_byte_count_is_refused.md`).

### Fresh allocations

`produces allocation(result, n)` hands the caller an allocation without
saying where it came from: an arena's `take(p)` may return the pointer it was
given. `allocates(result, n)` says the allocation is new, as `malloc`'s is.
It is `produces allocation(result, n)` of a block the call creates, which no
pointer that existed before the call reaches. Its bytes are whatever the
contract's other clauses say; `allocates` says nothing about them, nor about
the block's alignment, which `ensures aligned(result, n)` states
(`mdtests/an_allocates_contract_states_its_alignment.md`). An
unconditional `allocates` gives a nonnull result. That result takes a heap
identity distinct from every other block, so it differs from any pointer the
caller held, owned or not, and no earlier store, local or parameter reaches it:

<!-- verified-example: mdtests/an_allocates_result_is_no_pointer_the_caller_held.md -->
```click
extern int32* fresh_int() {
    allocates(result, 4);
    produces *result;
    ensures result != 0;
}
```

With `produces allocation` instead, the same caller's `p != held` is not
proved (`mdtests/a_produced_allocation_may_be_a_pointer_the_caller_held.md`).
`allocates` names `result` and appears at most once. A contract that claims
`allocates` for a pointer it may return twice is a false contract, as a
false `ensures` is.

A function with a body proves its `allocates`: the pointer it returns must be
the base of a block that execution created. An allocation the caller handed it,
or one a call merely `produces`, is refused
(`mdtests/an_allocates_claim_for_an_allocation_the_function_was_handed_is_refused.md`).

An external allocator or a named allocator callback can put
`allocates(result, size)` and a matching
`produces uninitialized(...)` for the entire positive-size block under
`if result != 0`. This form takes pure requirements and gives those two
guarded resource clauses as its outputs. A call gives one nullable pointer.
The caller's nonnull branch receives the fresh block and allocation token.
The null branch receives neither.

<!-- verified-example: mdtests/a_fallible_allocates_returns_null_or_fresh_storage.md -->
```click
extern void *try_bytes(uint64 size) {
    requires 0u64 < size and size <= 2147483647u64;
    if result != 0 {
        allocates(result, size);
        produces uninitialized((result as (uint8 *))[0u64..size]);
    }
}
```

## Undefined behavior

Signed overflow is C undefined behavior. Signed division and remainder also
have C undefined behavior for a zero divisor, and for `INT_MIN / -1` or
`INT_MIN % -1`. Shift counts must be in `0..32` for 32-bit operands and
`0..64` for 64-bit operands. Signed left shift is undefined for a negative
left operand or an unrepresentable result in the selected signed width.
Once the count and sign are valid, direct upper bounds on the left operand
and count can establish that the shifted result fits. Proofs involving signed
arithmetic usually need requirements such as:

<!-- verified-example: mdtests/signed_arithmetic_requires_both_bounds.md -->
```click
requires x < 2147483647;
requires x > -2147483648;
```

Out-of-bounds memory accesses become proof obligations or undefined behavior
depending on the symbolic execution path. Prove access safety with viewed or
owned memory resources, `viewable(...)`, index bounds, and loop invariants.
Alignment is not checked: a load or store through a misaligned pointer
verifies, although C leaves it undefined and the compiled program can crash.

Pointer arithmetic must stay inside the pointed-to object or reach the
position one past its end (C11 6.5.6p8). A local array or heap allocation is
checked against its size. A pointer of unknown object size, which is every
pointer parameter and every symbolic or loaded pointer, is checked against
the `owns`, `views`, and `viewable` ranges held for it: the result must lie
in one of them, one-past end included, or the formation is refused as pointer
arithmetic that left the object; an open bound is owed as an obligation.
Displacing by zero, and displacing a pointer whose object has no held range,
owe nothing at formation. Comparing a one-past-the-end pointer with the start
of a different object by `==` or `!=` is refused, since C11 6.5.9p6 leaves
the answer to the objects' placement; see
[Undefined behavior](../../concepts/undefined-behavior.md#pointer-arithmetic-stays-inside-the-object).

After `free(p)`, every pointer into the freed allocation has an
indeterminate value. Loads and stores through it are invalid memory accesses,
and comparing it (with null included), subtracting or offsetting it, testing
its truth, or converting it to an integer or `_Bool` (including implicitly at
an assignment, a `return`, or a call argument) is undefined behavior. Reading,
storing, or reassigning the pointer variable is not a use; `free(p); p = 0;`
is fine. See [Undefined behavior](../../concepts/undefined-behavior.md).

GCC, from `-O2` and at `-Os`, may return null for the address of the function's
own local. Build C that returns one with
`-fno-isolate-erroneous-paths-dereference`
([optimizer promises](../cli/capture.md#optimizer-promises)).

An object may be read or written only through its own type, up to signedness
and qualifiers, or through a character type (C11 6.5p7). GCC at `-O2` assumes
nothing else happens, so Click refuses such an access even when a `void *`
variable hides the conversion from the frontend. A `void *` that a function
returns carries no type, so an access through it is not checked against the
object the pointer came from; optimizing builds pass `-fno-strict-aliasing`
and do not rely on this check
([optimization level](../cli/capture.md#optimization-level)). The object's
type comes from its declaration: a local or local array, or a pointer
parameter's pointee type. A pointer read from memory designates an object of
its own pointee type unless it carries the declaration that formed it. `long` and
`long long` are distinct, and so are pointer types with different pointees,
signedness included: `unsigned long **` may not read a `long *` cell. `void *`
cells may be read through any pointer type and the reverse. The diagnostic
names both types
(`mdtests/a_long_read_through_a_long_long_pointer_is_refused.md`,
`mdtests/a_declared_long_read_through_a_long_long_pointer_is_refused.md`,
`mdtests/a_byte_buffer_read_through_a_uint32_pointer_is_refused.md`,
`mdtests/a_pointer_cell_read_through_a_pointer_of_other_signedness_is_refused.md`,
`mdtests/an_unsigned_read_of_a_signed_object_is_allowed.md`,
`mdtests/a_character_view_of_an_int_is_allowed.md`). Stores are checked
the same way
(`mdtests/a_store_through_a_pointer_of_another_rank_is_refused.md`,
`mdtests/an_indexed_store_through_a_pointer_of_another_rank_is_refused.md`,
`mdtests/stores_through_the_objects_own_type_are_allowed.md`).

Structs are distinct types even when their layouts agree. A member access
such as `p->y` names the struct it goes through, and is refused when the
object is a struct of another type: a declared local struct, the struct a
struct-pointer parameter points to, or the struct a pointer loaded from a
struct-pointer member points to. Partial knowledge is checked only for
consistency: a member access through a struct that embeds the object's
struct, as `container_of` makes, or one the object's struct embeds, is
allowed. A struct object admits a scalar or pointer access of a class one of
its members has at any depth, members of contained unions included, so an
`int *` may read a struct's `int` member and a union member may be read after
a store to another. The check compares types, not offsets: which member lies
at the accessed position is not checked
(`mdtests/a_struct_read_through_a_pointer_to_another_struct_is_refused.md`,
`mdtests/a_declared_struct_read_through_another_struct_is_refused.md`,
`mdtests/a_struct_pointer_loaded_from_a_member_designates_its_struct.md`,
`mdtests/a_long_long_view_of_a_struct_is_refused.md`,
`mdtests/struct_members_read_through_their_own_types_are_allowed.md`,
`mdtests/container_of_reads_the_enclosing_struct.md`,
`mdtests/container_of_into_an_unrelated_struct_is_refused.md`,
`mdtests/a_union_member_read_after_another_member_store_is_allowed.md`).
`int *` and `int **` objects have their own classes, told apart from struct
pointers, and a local `uint8_t` or `int8_t` array is a character object
while a local array of structs is an array of its struct
(`mdtests/an_int_pointer_cell_read_through_a_long_pointer_is_refused.md`,
`mdtests/a_declared_int_pointer_read_through_an_unsigned_pointer_is_refused.md`,
`mdtests/a_local_byte_buffer_read_through_a_uint32_pointer_is_refused.md`,
`mdtests/a_long_long_view_of_a_local_struct_array_is_refused.md`,
`mdtests/int_pointers_byte_arrays_and_struct_arrays_are_read_through_their_own_types.md`).
A load through an `int **` is classed when the pointer is a variable or a
member declared without a struct; through other expressions it is not yet
checked.

Each function is verified separately, so the check holds at calls too. A
call is refused when a pointer argument designates an object of a known type
that the parameter's pointee type cannot designate, because the callee is
verified accessing it through that type; a struct pointer parameter accepts
a struct that embeds its struct, or one its struct embeds. A function may
not return a pointer to a known object as a pointer to an incompatible type,
and its callers take a returned pointer as designating an object of the
declared return type
(`mdtests/a_call_passing_a_long_to_a_long_long_parameter_is_refused.md`,
`mdtests/a_call_passing_one_struct_for_another_is_refused.md`,
`mdtests/returning_a_struct_as_another_struct_is_refused.md`,
`mdtests/a_returned_pointer_designates_its_declared_type.md`,
`mdtests/calls_and_returns_of_matching_pointer_types_are_allowed.md`).
The check applies to the C program's accesses only. A specification reads
memory as a value, so a contract's reads, resource arguments included, are
not checked: a contract may state a Linux augmented rbtree node's cached
count as `(old as (uint8 *) as (struct sized_node *))->size` for a `struct rb_node*`
parameter, while a C read of the same object through an unrelated struct is
still refused
(`mdtests/a_resource_argument_reads_the_containing_struct_as_a_value.md`,
`mdtests/a_resource_argument_does_not_exempt_the_c_read_beside_it.md`).
Globals are covered as locals are: a global scalar, array, struct or array of
structs records its declared type
(`mdtests/a_global_long_read_through_a_long_long_pointer_is_refused.md`,
`mdtests/a_global_byte_buffer_read_through_a_uint32_pointer_is_refused.md`,
`mdtests/a_global_struct_read_through_another_struct_is_refused.md`,
`mdtests/globals_read_through_their_own_types_are_allowed.md`).

Allocated storage has no declared type. A store gives the heap cell it writes
the type of its lvalue (a member store, its struct; a character store, none),
and a later read must be allowed for that type; a store through another type
gives the cell that new type (C11 6.5p6). The type lasts while the cell holds
the value that store wrote. A cell written at a computed index keeps its type
for reads at the same index expression, until another store to its
allocation. A cell written through `memcpy` or by a callee falls back to the
pointer's type
(`mdtests/a_heap_long_read_through_a_long_long_pointer_is_refused.md`,
`mdtests/a_heap_long_written_at_a_computed_index_read_through_a_long_long_pointer_is_refused.md`,
`mdtests/a_heap_struct_read_through_another_struct_is_refused.md`,
`mdtests/heap_cells_take_the_type_of_their_last_store.md`).

Automatic scalar, pointer, and array declarations do not zero-initialize their
storage. Reading a local before a value has been written is undefined behavior.
Declaration initializers such as `int32 i = 0;` are lowered as a declaration
followed by the initializing assignment.

Scalar parameters are callee-owned objects, just like scalar locals. If a
parameter's address is taken, Click gives that parameter a distinct stack slot
for the current call, and stores through the address are visible to later reads
of the parameter by name. The slot is separate from any caller variable with
the same name and from slots in recursive calls. Pointer-to-pointer
parameters use 8-byte pointer cells and can be indexed and dereferenced like
ordinary C pointer arrays.

Declarations in nested compound statements may shadow parameters and locals
from an enclosing scope. Click resolves each use to the innermost declaration
that is live at that source position, and the kernel assigns shadowed objects
distinct local identities. Their addresses and storage therefore remain
separate; after the nested block ends, a use of the outer name resolves to
the enclosing object again. Declarations in sibling blocks may reuse a name as
well. This lexical resolution is an import detail: Click contracts continue to
refer to the source name at the current proof state.

A nested block, and the body of a GNU statement expression, ends the lifetimes
of the arrays, records and address-taken scalars it declares (C11 6.2.4p6). A
pointer into one is an invalid access after the block. Comparing,
offsetting, testing or converting such a pointer is refused like a freed one.

<!-- verified-example: mdtests/a_nested_block_ends_its_scalar_local.md -->
<!-- verified-example: mdtests/a_nested_block_local_is_read_through_its_address.md -->
<!-- verified-example: mdtests/a_statement_expression_ends_its_local.md -->

## Local arrays

Local arrays allocate stack memory blocks:

<!-- verified-example: mdtests/uint8_local_array.md -->
```c
uint8 local_byte_array() {
    uint8 a[2];
    a[0] = 'x';
    a[1] = 'y';
    return a[1];
}
```

An array name decays to a pointer rvalue for indexing and function arguments.
Direct assignment to an array object is rejected. Each modeled scalar array
uses its ABI element width (`int8`/`uint8`: 1 byte, `int16`/`uint16`: 2 bytes,
`int32`/`uint32`: 4 bytes, and `int64`/`uint64`: 8 bytes). A local array
initializer writes each element in declaration order; omitted elements are
zero-initialized, and too many elements are rejected. Automatic `unsigned int`
(`uint32`) arrays accept brace initializers, including nested groups for
multidimensional arrays; each explicit value converts to the unsigned element
type and omitted elements become zero
(`mdtests/c_unsigned_array_initializer.md`).

For supported scalar and pointer local-array initializer types, the outer
bound may be omitted when a non-empty brace initializer determines it:
`int values[] = {10, 20};` completes to two `int` elements. Runtime initializer
expressions remain runtime expressions and execute once; only the bound is
inferred. A completed array's `sizeof` and access bounds use that inferred
length (`mdtests/c_local_array_initializer_infers_length.md`,
`mdtests/c_local_array_initializer_inferred_size.md`,
`mdtests/c_local_array_initializer_inferred_once.md`). Fixed trailing dimensions
are allowed, as in `int values[][3] = {{1}, {2, 3}};`, and omitted elements
within each row remain zero-initialized
(`mdtests/c_local_array_initializer_inferred_nested.md`). An incomplete local
array without a usable initializer, a missing inner bound, and `sizeof` of
the array before its type is complete are rejected. Inferred automatic struct
arrays, string initializers, and designated initializers are not supported.

Scalar local arrays may have multiple fixed dimensions, such as
`int32 matrix[3][4]`. A fixed dimension may also use `sizeof` of a supported
type or object, as in the bit-field representation-copy example. Click
lowers their storage in row-major order while
retaining the declared element width and each declared dimension. An access
such as `matrix[i][j]` therefore carries separate obligations for
`0 <= i < 3` and `0 <= j < 4` before its flattened offset is formed; the
enclosing allocation bound is not a substitute for an inner array bound.

Fixed-dimensional local arrays of copyable structs accept nested positional
element groups. Each element uses the complete ABI-sized struct stride, nested
fields are initialized recursively, and omitted fields or elements are
zero-filled.

## Struct subset

Click supports a struct subset:

<!-- verified-example: mdtests/struct_pointer_field_explicit_permissions.md -->
```c
struct owner {
    int32 len;
    int32* data;
};

int32 set_owned_first(struct owner* owner, int32 data[]) {
    int32* current;
    owner->len = 1;
    owner->data = data;
    current = owner->data;
    current[0] = owner->len;
    return current[0];
}
```

This is intentionally not a full C struct model yet. Struct fields may be
`bool`, `int8`, `int16`, `int32`, `uint8`, `uint16`, `uint32`, `int64`, `uint64`, `float`, `double`, named enum values, fixed-dimensional arrays of the
supported scalar types, or pointer-typed fields such as `int32*`, `uint8*`, `float*`, and
`struct name*`. For example,
`uint8 buf[16]` remains an inline 16-byte field; `p->buf[i]` decays that field
to a byte pointer for indexed access and does not load it as a scalar or as a
pointer-valued field. The standard names for the modeled scalar types are
accepted in the same positions. `struct name*` is accepted for parameters,
local pointers, and fields. Embedded struct fields whose nested declaration
precedes the containing declaration are also supported for member access. An
embedded field such as `p->inner` is an aggregate place carrying its address
and nested layout; `p->inner.value` selects the leaf field by combining the
outer and inner ABI offsets, without loading a runtime aggregate value. The
importer retains the pointee struct name across intermediate field loads, so
`p->child->field` remains typed. Named enum fields use the modeled ABI's
four-byte scalar representation; their enumerator names are resolved to
int32 values while the field metadata retains the enum name. Fields use the
documented LP64 ABI: each field is aligned, pointers occupy eight bytes, and
the struct size includes tail padding. Local arrays and one-dimensional
function parameters of these
supported structs retain that ABI stride for indexed field access. An array
parameter is represented as a byte-addressed pointer internally, while the
source-level index still advances by the complete struct size. Inline arrays of
embedded structs and scalar fields may have multiple fixed dimensions; indexed
leaf-field access uses each declared row-major shape, with scalar fields
advancing by their element width and embedded structs by their complete
nested-struct stride. Signed and unsigned 64-bit scalar arrays retain
eight-byte alignment and stride in field access, resource slices, initializers,
and by-value copies. Scalar and embedded-struct array dimensions accept
supported integer constant expressions, including arithmetic, casts, and
`sizeof(type)`. Each dimension must be positive and fit in 32 bits, and the
complete layout must fit the existing size limits. Runtime-dependent lengths,
division by zero, invalid shifts, and signed overflow are rejected. See
`mdtests/struct_wide_integer_arrays.md` and
`mdtests/struct_constant_array_lengths.md`.
Struct fields may hold pointers to const data, such as `const char *text`.
Field reads, local aggregate initializers, copies, and calls retain the
qualification. The member itself remains assignable, but writes through its
pointer and implicit const removal are rejected. Const qualification does not
freeze the pointed-to memory: writes through an owned mutable alias remain
visible. Resource permissions still govern every load and store.
Top-level const members, const union fields, and nested pointer qualification
remain unsupported; taking the address of a pointer-to-const is rejected
because it requires that nested qualification.

<!-- verified-example: mdtests/const_pointer_fields.md -->
<!-- verified-example: mdtests/const_pointer_fields_reject_write.md -->

Pointer-backed structs may additionally declare modeled function-pointer fields.
The importer preserves each field's structural callback type, nominal struct
tags in its signature metadata, and eight-byte LP64 slot. A compatible concrete
function address can be stored in the field, loaded into a function-pointer
local, and called through that local or directly through the field expression;
an incompatible known target is rejected before lowering. A pointer-backed
field with an explicit named contract fact can be called abstractly; the fact
is associated with that exact loaded pointer rather than all fields of the
same signature.

In a contract or `have`, `&f` for a C function `f` that no parameter or local
in scope shadows has `f`'s declared function-pointer type, the type the
program's own `&f` takes when a typed field receives it. So
`have &compare == table->compare` compares it with the field that holds it.

<!-- verified-example: mdtests/a_contract_function_address_has_its_declared_type.md -->
<!-- verified-example: mdtests/a_contract_function_address_names_only_that_function.md -->

Struct values are supported for a deliberately smaller shape: every field must
be `bool`, `int8`, `int16`, `int32`, `uint8`, `uint16`, `uint32`, `int64`, `uint64`, `float`, `double`, a named enum field, a modeled data
 pointer, a modeled function pointer, a fixed-dimensional array of modeled
scalar or pointer elements, an embedded
struct whose fields satisfy the same rule, a fixed-dimensional array of such
embedded structs, or a named read-only union field. Data-pointer fields are
copied shallowly: the pointer value is duplicated, while the pointed-to
allocation remains shared. A function-pointer field copies the same way and
keeps its declared signature. A file-scope or function-local `static` object
may bind one to a function address in a positional or designated initializer,
as in `static const struct callbacks table = { .add = &add };`. A load through
a provably identified table yields that concrete address, so the indirect call
dispatches exactly that function with no contract, and writes to a `const`
table are rejected.

<!-- verified-example: mdtests/const_callback_table_dispatch.md -->
<!-- verified-example: mdtests/const_callback_table_abstract.md -->
<!-- verified-example: mdtests/const_callback_table_rejects_write.md -->
<!-- verified-example: mdtests/const_callback_table_rejects_signature.md -->

A by-value parameter,
local declaration, assignment, or return is modeled as a fresh address-backed
object and copied recursively field by field and array element by array element;
multidimensional embedded-struct arrays retain their declared shape for indexed
access and are flattened row-major into typed leaf fields for copies. Changing
a callee's ordinary fields therefore cannot mutate the caller's object, while
writes through a copied data pointer can. Direct whole-struct lvalue loads and
copies are supported for copyable structs: `dst = *src`, `*dst = *src`, and
embedded aggregate assignments such as `dst->inner = src->inner` run as one
step that copies every typed leaf and leaves the destination's padding
unspecified (`mdtests/a_struct_assignment_leaves_its_padding_unspecified.md`).
It may write the padding, so the writer must own it with the fields:
`owns *p` does, and an array field's clause leaves out the padding after it
(`mdtests/a_struct_assignment_needs_its_targets_padding.md`).
The two objects must be the same or separate, as C11 6.5.16.1p3 requires; the
step owes that when their addresses do not settle it
(`mdtests/a_struct_assignment_between_overlapping_objects_is_refused.md`). The same address-backed form supports aggregate arguments
and returns without introducing a runtime aggregate value. Positional
aggregate initializers for copyable struct-valued locals and fixed-dimensional
local arrays of those structs use recursive typed leaf stores, preserve nested
and fixed-array shape, and zero-fill omitted members and elements. Designated
field initializers for those locals may select scalar
fields or nested embedded-struct fields in any order; omitted fields are
zero-filled. Conditional expressions over copyable structs require both branches
to have the same struct type and are evaluated lazily: the selected branch is
copied into fresh address-backed storage before assignment, argument passing,
or return. Static-storage designated initializers support scalar fields and
one-dimensional arrays of scalar-field aggregates; designated initializers for
inline scalar arrays, multidimensional arrays, and packed layout are still
unsupported. Address-taking of
modeled scalar leaf fields, including nested embedded-struct leaves and
indexed cells in fixed-dimensional scalar-array fields, preserves the field's
ABI offset and allocation provenance. Indexed inline-array fields retain the
same per-dimension subobject checks, so an index cannot spill into a following
struct field merely because the containing object is large enough. Pointer and
array forms now preserve the declared scalar width; unsupported pointer forms
remain outside the modeled subset.
Direct whole-union values and union-member writes are not supported;
union-containing struct copies preserve the overlapping member views. The [C ABI documentation](../../internals/kernel.md#c-abi-and-memory-layout)
describes the layout assumptions. Fixed multidimensional arrays of embedded
structs are supported through indexed leaf-field access and retain their
bounds in the nested array type. Local arrays of those structs also accept
`[literal] = {...}` element designators, including nested designators for
multidimensional arrays; omitted elements remain zero-filled.

Named tagged unions are supported as embedded, read-only aggregates:

<!-- verified-example: mdtests/struct_tagged_union.md -->
```c
enum packet_kind {
    PACKET_NUMBER = 1,
    PACKET_POINTER = 2,
};

union packet_payload {
    int32 number;
    int32* pointer;
};

struct packet {
    enum packet_kind tag;
    union packet_payload payload;
};

int32 read_number(struct packet* packet) {
    if (packet->tag != PACKET_NUMBER) {
        return 0;
    }
    return packet->payload.number;
}
```

Union members all begin at byte offset zero. The union size and alignment are
the maximum of its modeled members, using the same LP64 ABI as structs. A
member expression is a typed load from the containing union's address, so the
member's pointer or scalar type is retained without inventing a runtime union
value. Taking the address of a scalar or pointer member preserves that same
containing allocation and produces the member's typed pointer (`int32*` for an
`int32` member, or `int32**` for an `int32*` member), so the resulting pointer
can be used for a read without materializing a whole-union value. A fixed
one-dimensional array member with scalar or pointer elements can decay to a
pointer to its first element.
The pointer has the bounds of the array, including when a different member
occupies more bytes. An ordinary C branch or Click precondition relates the
program's tag to the member it uses. Direct union member assignments,
whole-union expressions, union locals
or parameters, and access to struct, union, or multidimensional array members
remain unsupported. All declared members contribute their size and alignment
to the union layout.
Structs containing supported named unions can be copied by value while
preserving the overlapping typed member views.

<!-- verified-example: mdtests/struct_union_by_value_copy.md -->
<!-- verified-example: mdtests/struct_tagged_union_rejects_writes.md -->
<!-- verified-example: mdtests/c_union_array_decay.md -->
<!-- verified-example: mdtests/c_union_array_decay_keeps_member_bounds.md -->

Same-type struct fields may be declared in a comma-separated list, such as
`int32 first, second;`. Each field receives the same ABI layout it would have
received as a separate declaration, in source order.

Click contracts can use scalar field places in resource clauses, such as
`views owner->len`. A fixed array field uses its declared length:
`views packet->buf` covers every element of `buf`, excluding struct padding.
A signed plain-`char` array in a struct or union can be viewed by naming the
whole member or an explicit element range, such as `views p->storage.bytes[1..2]`.
Views of `float` and `double` arrays use four- and eight-byte elements,
respectively.

<!-- verified-example: mdtests/c_char_array_field_views.md -->
<!-- verified-example: mdtests/c_char_array_field_view_cannot_reach_other_union_bytes.md -->
<!-- verified-example: mdtests/c_float_array_field_views.md -->
<!-- verified-example: mdtests/c_double_array_field_view_cannot_reach_other_union_bytes.md -->

A resource clause names a place, and a place written alone is its own
storage: `owns total` for a global, `owns q[i]` for one element,
`owns owner->len` for a field, and `owns owner->data` for the slot that holds
a pointer. `owns *p` is the object `p` points at: the whole struct for a
struct pointer, one element for a scalar pointer. A pointer parameter alone,
as in `owns p`, names the parameter variable, which a contract cannot own;
Click refuses it and suggests `owns *p`. A clause does not take `&`: the
place already names its storage. A range belongs on a pointer or an array;
a scalar field such as `owner->len` takes none. A range on a struct pointer
counts structs: `owns p[0..n]` is `n` whole structs.

A call can assemble whole-object ownership from adjacent owned fields, including
byte fields, when their combined footprint covers every byte of the object.
A scalar field clause covers its ABI slot up to the next field or the end of
the struct, so a final byte field includes its following tail padding.
Viewed fields cannot complete an owned footprint; explicit byte fragments
must cover the complete object, including padding.

<!-- verified-example: mdtests/whole_struct_reassembles_from_byte_fields.md -->
<!-- verified-example: mdtests/whole_struct_reassembles_from_padded_byte_field.md -->

No runtime length is inferred for a pointer field. Use an explicit range,
such as `views owner->data[0..owner->len]`, for pointed-to elements, and
`views owner->data` for the pointer slot itself. These rules also apply to
`owns`, `consumes`, `produces`, `memory(...)`, and `viewable(...)`.
Reading a pointer field to address another resource still requires permission
to read that slot.

`views *p` reads every field of the struct `p` points at and writes none, and
`views p->inner` does the same for an embedded struct. Pointer fields are
never followed: the view covers the slot that holds the pointer, not what it
points at. An embedded struct place expands to its typed scalar and
inline-array leaves.

A by-value struct argument already supplies its copied field values. Its
contract needs no view of the parameter's private storage to read those
values, and that private storage cannot be an input resource. For example,
`consumes input.data[0..n]` can use the copied pointer value directly. Reading
or writing its pointed-to elements still needs the corresponding resource;
the copied value does not extend their lifetime.

### Struct values in contracts

In a contract a struct's value is all its fields. `*p` for a `struct pair *p`
is the value `p` points at, and `*dst == *src` holds exactly when every field
of one equals the same field of the other, so it is checked field by field.
A by-value struct parameter or result compared whole, `value` or
`old(value)`, is its value too. A struct value is written by its fields with a
compound literal, `(struct pair){ .x = a, .y = b }`, each field named once;
Click prints a value as `*p` when its fields are `p`'s own and as a literal
otherwise. An embedded struct field's value is its own struct value: `s->t`
is the fields of `t`, and `&s->t` is its address. It is compared with `==`
and `!=`; it cannot be an element of a list or tuple or be cast. An array
field decays to a pointer to its first element, so `s->t == old(s->t)` on an
array field compares addresses, not contents. A struct
with an array, union, bit field or `long double` field has no value in a
contract yet, and `*p` of one is refused.

<!-- verified-example: mdtests/a_struct_equality_compares_every_field.md -->
<!-- verified-example: mdtests/a_struct_equality_is_not_its_first_field.md -->
<!-- verified-example: mdtests/a_struct_member_equality_compares_its_fields.md -->
<!-- verified-example: mdtests/a_struct_member_equality_is_not_its_address.md -->

## Heap allocation

Click recognizes a deliberately small set of allocation patterns:

<!-- verified-example: mdtests/heap_malloc_struct_null_check_free.md -->
```c
struct item *item = malloc(sizeof(struct item));
if (item == 0) {
    return 0;
}
item->value = 1;
free(item);
```

The assignment target supplies the pointee type. For struct pointers, the size
must be exactly
`sizeof(struct T)` for that same complete, imported struct, using the same LP64
layout calculation as field access and Click's `*item` resource. The
assignment form `item = malloc(sizeof(struct item));` is supported too.

`malloc` returns either null or a fresh base pointer. A normal null check must
refine that outcome before the function returns. Successful storage is
uninitialized: every field must be stored before it is read. `free(NULL)` is a
no-op; nonnull `free` requires the allocation base, complete owned access, and
the matching Click allocation authority.

For an `int32*`, Click also accepts a runtime byte expression such as
`malloc(count * sizeof(int32))` (equivalently `malloc(count * 4)`). Verification
must prove that the resulting byte count is
positive, is an exact number of `int32` elements, and does not overflow signed
`int32`. Click can package the result as
`allocation(data, count * 4)` plus `data[0..count]`; `free(data)` consumes that
same symbolic size. Direct deallocation is a certified heap-lifetime effect
authorized by those resources; it does not need a separate footprint clause or
to be routed through a helper function.

`calloc(count, sizeof(int32))` uses the same runtime size and allocation
authority, but successful cells read as zero until a later store overwrites
them. A matching struct-pointer target may instead use
`calloc(count, sizeof(struct T))`; its supported scalar and pointer fields
read as zero or null until overwritten. Both forms require a positive,
non-overflowing element count, and the struct size must match the target
pointee type.

For a `uint8*`, Click accepts byte-oriented forms such as
`malloc(count * sizeof(uint8))` and `calloc(count, sizeof(uint8))`. The
allocation size is a positive `int32` byte count, and `data[i]` uses a
one-byte logical range element. Successful `malloc` storage is uninitialized;
successful `calloc` storage reads as zero. `free(data)` consumes the complete
one-byte range just as it does for the supported int32 and struct allocations.

For an `int32**` or `uint8**`, Click accepts `malloc(count * sizeof(int32*))` or
`malloc(count * sizeof(uint8*))`. The allocation uses the LP64 eight-byte
pointer stride, so `slots[i]` addresses one pointer-valued cell and `free(slots)`
consumes the complete pointer-array range. Successful `malloc` storage is
uninitialized; each pointer cell must be stored before it is loaded. `calloc`
also accepts the matching `sizeof(int32*)` or `sizeof(uint8*)` form and makes
each successful pointer cell read as null until overwritten. A null cell may
be loaded and compared, but dereferencing it is still invalid.

For a live, nonzero pointer-array allocation, `realloc(slots, bytes)` accepts a
positive byte count that is an exact multiple of the matching eight-byte
pointer cell size. It preserves initialized pointer cells that fit in the new
size and transfers the complete allocation authority to the successful
fresh result. When the source is a pointer-array `calloc`, the retained prefix
remains initialized to null and any grown tail is uninitialized.

For a live, nonzero allocation held by an integer data pointer of 16 to 128
bits, a `uint8*`, or a matching `struct T*`, `realloc(data, bytes)` accepts a
positive byte count, which need not be a whole number of elements
(`mdtests/arbitrary_layout_realloc.md`); `int8*`, `float*`, and `double*`
targets are refused. It returns a pending null-or-success result like `malloc`: failure leaves
`data` and its allocation authority unchanged, while success retires the old
allocation, returns a fresh allocation, and preserves initialized cells whose
complete elements fit in the new size. When the source is a bounded zeroed
`calloc` allocation, the preserved prefix remains zeroed and any grown tail is
uninitialized. Fixtures exercise `int32*`, `uint8*`, `int32**`, `uint8**`, and
struct pointers.

This is a modeled C builtin, not general libc compatibility. Zero-size
allocation, incomplete types, allocator results declared as `void *`,
unmodeled allocator prototypes, and non-concrete zeroed-prefix `realloc` cases
remain unsupported.

A heap block's byte size has the format of its size's C type
(`design/heap-allocation-sizes.md`). A size of 32 bits or narrower is a checked 32-bit
size, and so is a 64-bit (`size_t` or `long`) size that is concrete or that
exact contract facts reduce to a constant that fits `uint32`. Any other 64-bit
`malloc` size makes a 64-bit block: its `allocation` token holds a `uint64`
byte count and its owned range has 64-bit indices, like a `size_t` parameter
range, so `int`, `uint32` and `size_t` indices all address it. Verification
must prove the size at least 1 and at most `PTRDIFF_MAX` bytes; there is no
assumption that `malloc` returns null for a larger size. For
`malloc(n * sizeof(T))` (or `malloc(n * w)`) with a 64-bit `n` it must prove
`1 <= n <= PTRDIFF_MAX / w`; the block is then `n * w` bytes, owned as
`data[0..n]`
(`mdtests/a_bounded_size_t_element_count_allocates_a_64_bit_block.md`,
`mdtests/an_int_count_cast_to_size_t_allocates_a_64_bit_block.md`,
`mdtests/a_size_t_byte_count_plus_one_allocates_a_64_bit_block.md`,
`mdtests/an_int_and_a_size_t_index_address_a_64_bit_block.md`). Otherwise
the size is C's `size_t` product, which wraps without undefined behavior: a
count the facts fix to a constant allocates the wrapped number of bytes
(`n == 2^62 + 1` makes `malloc(n * 4)` a 4-byte block,
`mdtests/a_wrapping_size_t_product_allocates_only_the_wrapped_bytes.md`), and
a symbolic product is refused
(`mdtests/a_size_t_element_count_whose_product_may_wrap_is_refused.md`). A
byte count that is itself a product with a constant, such as
`size_t bytes = n * 4; malloc(bytes)`, needs the same bound on its other
factor; a product of two symbolic sizes is refused. A `long` count is never
taken as a wrapped product. These refusals say
`heap allocation size must be proved to fit a heap block`
(`mdtests/an_unbounded_size_t_malloc_size_is_refused.md`). `free` of a 64-bit
block consumes its `uint64` token and its complete wide range; a double free,
an interior free, and a use after free are refused as for any block.
`calloc(n, sizeof(T))` with a 64-bit `n` makes a zeroed 64-bit block of
`n * w` bytes. `calloc` returns null when `n * w` is not representable, so
its product is never C's wrapping one: verification must prove
`1 <= n <= PTRDIFF_MAX / w`, and otherwise refuses the `calloc` with the same
message, even for a count the facts fix where the product would wrap
(`mdtests/a_bounded_size_t_calloc_count_allocates_a_zeroed_64_bit_block.md`,
`mdtests/a_size_t_calloc_count_with_no_upper_bound_is_refused.md`,
`mdtests/a_calloc_count_whose_product_would_wrap_is_refused.md`). Only the
count is evaluated, so `calloc(count, sizeof(struct T))` has a 32-bit size
for an `int` count
(`mdtests/a_struct_calloc_with_an_int_count_allocates_a_32_bit_block.md`) and
a 64-bit one for a `size_t` count.

A 64-bit struct-array block, from `malloc(n * sizeof(struct T))` with a
`size_t` or `int` `n` (the product is a `size_t`) or from
`calloc(n, sizeof(struct T))` with a `size_t` `n`, is owned as bytes, and
`p[i].field` is checked over the element count: the address of a field of
`p[i]` needs `i < n` (`i <= n` for `&p[i]` itself), so `p[i].field` and
`p[n - 1].field` are read and written where the facts decide that, and a
field of `p[n]` is refused
(`mdtests/a_size_t_struct_array_malloc_block_writes_and_reads_its_fields.md`,
`mdtests/an_int_count_struct_array_malloc_block_writes_and_reads_its_fields.md`,
`mdtests/a_size_t_struct_array_calloc_block_writes_and_reads_its_fields.md`,
`mdtests/a_size_t_struct_array_calloc_block_reads_zero_fields.md`,
`mdtests/a_field_past_a_size_t_struct_array_block_is_refused.md`,
`mdtests/a_field_at_an_unbounded_index_of_a_size_t_struct_array_block_is_refused.md`).
Its `allocation(p, n * 8u64)` token crosses a call as any 64-bit token does
(`mdtests/a_size_t_struct_array_block_is_accessed_after_a_call_taking_its_allocation.md`),
and its memory crosses a clause that counts structs: `owns p[0..n]` for a
struct pointer with a `size_t` `n` is the range `p[0u64..n]` of `k`-byte
structs, and the block's byte range `p[0u64..n * k]` supplies it, and takes
it back at the return, loop exit or `free`, where the facts decide that
`n * k` does not wrap (`n <= UINT64_MAX / k`); the block's own admission
decides that for its count. A callee or loop body holding `p[0..n]` reads
and writes `p->field` and `p[i].field` under the same element rule, and a
field of `p[n]`, a field at an index the facts do not bound by `n`, or a
range longer than the block is refused
(`mdtests/a_callee_owning_a_size_t_struct_range_reads_and_writes_its_fields.md`,
`mdtests/a_callee_writes_fields_of_an_uninitialized_size_t_struct_range.md`,
`mdtests/a_loop_owning_a_size_t_struct_range_writes_its_fields.md`,
`mdtests/a_field_past_a_size_t_struct_range_in_a_callee_is_refused.md`,
`mdtests/a_first_field_one_past_a_size_t_struct_range_in_a_callee_is_refused.md`,
`mdtests/a_field_at_an_unbounded_index_of_a_size_t_struct_range_is_refused.md`,
`mdtests/a_callee_struct_range_longer_than_its_block_is_refused.md`). Where
the facts do not decide the product, a call is refused naming it:
``range `p[0u64..n]` of 8-byte elements needs `n * 8` to not wrap
(`n * 8 <= UINT64_MAX`)``.

`realloc` resizes a 64-bit block, and resizes any block to a 64-bit size,
under the same proof as `malloc`: `realloc(data, n * w)` with a 64-bit `n`
needs `1 <= n <= PTRDIFF_MAX / w` (there is no wrapped-product fallback), and
a 64-bit byte count `1 <= bytes <= PTRDIFF_MAX`
(`mdtests/a_size_t_realloc_size_with_no_upper_bound_is_refused.md`). The old
block's token and complete range are consumed in their own format, and an
initialized cell at a constant offset is kept where the facts place its end
inside the new size; against a size `n * w` that comparison is made over
the element count, so `n >= 1` keeps the first element
(`mdtests/a_realloc_grows_a_64_bit_block_and_keeps_its_prefix.md`,
`mdtests/a_realloc_shrinks_a_64_bit_block_and_keeps_its_prefix.md`,
`mdtests/a_realloc_of_a_32_bit_block_to_a_size_t_size_keeps_its_prefix.md`).
The zeroed prefix of a `calloc` source must be a constant: the smaller of the
old zeroed bytes and the new size where one of them is constant and the facts
decide it is the smaller
(`mdtests/a_zeroed_block_reallocated_to_a_size_t_size_keeps_its_zeroed_prefix.md`,
`mdtests/a_zeroed_block_reallocated_to_an_int_size_keeps_its_zeroed_prefix.md`,
`mdtests/a_zeroed_64_bit_block_reallocated_to_a_constant_size_stays_zeroed.md`);
growing a 64-bit `calloc` block to another symbolic size is not modeled. A
store past the new block, a use of the old pointer after a successful
`realloc`, and a free of it are refused
(`mdtests/a_store_past_a_reallocated_64_bit_block_is_refused.md`,
`mdtests/a_store_through_the_old_pointer_after_a_64_bit_realloc_is_refused.md`,
`mdtests/a_64_bit_block_freed_after_its_realloc_is_refused.md`).
`realloc(NULL, n)` is `malloc(n)`.

A sidecar states a 64-bit block's token with a `uint64` byte count:
`allocation(p, n * 4u64)` for `malloc(n * sizeof(uint32_t))` with a `size_t`
`n`, or `allocation(p, bytes)` for `malloc(bytes)`. So a 64-bit block crosses
calls like any other: a function returns it inside a resource
(`mdtests/a_function_returns_a_bounded_64_bit_malloc_block.md`), a callee that
`consumes` it frees it
(`mdtests/a_callee_frees_a_64_bit_block_it_consumes.md`,
`mdtests/a_store_after_a_callee_frees_a_64_bit_block_is_refused.md`), and a
callee that `owns` it gives it back
(`mdtests/a_callee_keeps_a_64_bit_block_its_caller_frees.md`). A `uint64`
byte count is a 64-bit size only under the decision `malloc` makes: at
least 1 and at most `PTRDIFF_MAX`, and for a product with a constant `k`,
`1 <= n <= PTRDIFF_MAX / k`, because the heap reads `n * k` bytes back as `n`
elements and a `size_t` product may wrap; a product of two symbolic counts
is refused. The facts decide it wherever a token is formed: at a call that
requires one, at a function's exit that produces one, and where a caller
assumes one an opaque or `extern` call returns
(`mdtests/a_call_naming_a_64_bit_size_with_an_unbounded_count_is_refused.md`).
A contract's own entry clause, and the body of a held resource, are assumed
instead: every caller, or the fold, decided them
(`mdtests/a_64_bit_allocation_requirement_is_assumed_at_entry.md`). The
refusal says
``resource `allocation` has a 64-bit byte count not proved to fit a heap block``.
A `uint64` constant that fits a 32-bit size, such as `16u64`, states the
32-bit size `16`, as `malloc` of that constant makes it.

The two formats never name one block: an `allocation` form of the other
format than the block's token, `allocation(p, m * 4)` with an `int32` count
for a 64-bit block or `allocation(p, n * 4u64)` for a 32-bit one, is refused
naming both
(`mdtests/a_32_bit_allocation_spelling_of_a_64_bit_block_is_refused.md`,
`mdtests/a_64_bit_allocation_spelling_of_a_32_bit_block_is_refused.md`). A
call that consumes an allocation of one format and returns one of the other
that may be the same block is refused, since its sizes cannot be compared
(`mdtests/a_returned_allocation_of_the_other_size_format_is_refused.md`).
A `size_t` count the facts fix to a constant makes a 32-bit block, so its
token is stated with that constant, not the `uint64` product.

A 32-bit size is signed: a `uint32` byte count must also be bounded by
`INT32_MAX`, and a `uint32` element count by `INT32_MAX` divided by the
element size. Otherwise `malloc`, `calloc` and `realloc` refuse it with
`heap allocation size must be known to fit the signed 32-bit allocation size`
(`mdtests/a_uint32_malloc_size_above_int32_max_is_refused_at_the_malloc.md`,
`mdtests/a_uint32_malloc_size_bounded_by_int32_max_allocates.md`).
The 64-bit size design is `design/heap-allocation-sizes.md`.

## Loops

`while` loops can be handled in two ways:

- bounded execution for small concrete loops
- loop verification conditions using a frontier-local
  `loop { invariant ... }` proof tactic

`for (i = init; condition; step) { body }` lowers to `i = init; while
(condition) { body; step; }`. The initializer may be a scalar assignment or a
scalar declaration initializer such as `int32 i = 0`, or it may be omitted.
The step may be a scalar assignment or one of the supported scalar
update-statement forms, or it may be omitted. An omitted condition is
equivalent to true. As in C, `continue` executes the step before the next condition check. The step may
contain a comma-separated
sequence such as `i++, j--`; it is lowered in source order. Scalar assignment
initializers such as `i = 0, j = 1` and same-type declaration initializers
such as `int32 i = 0, j = 1` are lowered in the same way. Every declaration
declarator requires its own initializer.
As in C, an `if`, `else`,
`while`, or `for` may instead control one statement without braces; a local
declaration in that position is rejected because declarations require a
compound statement. An `else if` is parsed as an `else` arm containing another
`if`.

A `while`, `for` or `do ... while` condition that calls a function is
checked again on every pass, `continue` included. Its calls and its test are
the loop's own regions, `loop(i).call(f, j)` and `loop(i).test()`: a pass steps
the calls, then the test, whose false side leaves the loop
([a loop's points](../../internals/kernel.md#what-stepping-a-statement-means)).
The call's result is named by its call, `loop(i).call(f, j).result`.
A pure condition has the same `loop(i).test()` decision region. Its pre-test
can share the loop-head step, with a separate state and footprint from the
whole loop's exit.

Symbolic pointer-writing loops should use invariants and explicit loop effects.
Do not expect unconstrained symbolic loops to be unrolled automatically.

## Unsupported or easy-to-forget C

These are not general C features yet:

- full structs, union forms outside the named embedded read-only slice, and enum forms outside the named scalar-field slice
- integer widths and signedness combinations outside the modeled scalar types
- casts beyond the current checked scalar conversions;
  the contextual null-pointer conversion for integer constant `0` is supported
- `interval_narrowed_cast` evidence for a conversion from a 64-bit source;
  relate such a narrowed value to its source with `integer_cast_identity`
- pointer comparisons beyond the supported equality/range patterns
- zero-size allocation, allocators returning `void *` without a contract,
  and reallocation of pointer types outside the `realloc` list in
  [Heap allocation](#heap-allocation)
- `void` objects, named `void` parameters (a sole `(void)` denotes no parameters),
  and untyped pointer
  dereference, indexing, or arithmetic
- extended-precision floating-point values and operations (`long double`);
  only target ABI size, alignment, and aggregate layout are recognized
- variadic function definitions, their addresses, and variadic
  function-pointer signatures; only the body-less prototype is retained.
  A call's variable arguments may be integers or pointers to plain `char` or `int`
  ([variadic calls](#variadic-calls))
- volatile forms outside the sequential scalar model described above
- const-qualified automatic struct objects, and broader qualifier
  conversions beyond scalar globals, scalar tables, const static-storage
  aggregates, pointer-to-const views, and one-level pointee-const casts,
  including explicit casts that drop one-level pointee `const`
- designated initializers for inline scalar arrays and multidimensional scalar
  arrays, unresolved incomplete tentative arrays, other linkage forms, and
  wider string-literal forms;
  supported local and static-storage designated scalar-field aggregates,
  zero-initialized and positional compile-time-initialized scalar-field
  aggregates, scalar function-local and
  file-scope `static` objects, fixed or inferred scalar arrays,
  fixed or inferred one-dimensional arrays of scalar-field aggregates,
  multidimensional file-scope and function-local static scalar arrays,
  file-scope globals with compatible `extern` declarations, and basic ASCII
  read-only string literals are documented above
- `switch` supports selectors promoted to `int32` or `uint32`: narrow integer
  and boolean selectors promote to `int`, while `unsigned int` and compatible
  enums retain their unsigned type. Integer constant expressions in case labels
  are represented as 32-bit patterns and compared in that promoted type, so
  `case -1` matches `UINT_MAX` for an unsigned selector. See
  `mdtests/c_switch.md`, `mdtests/c_unsigned_switch.md`, and
  `mdtests/c_unsigned_switch_negative_label.md`. Labels must be direct
  children of the switch compound body, and duplicate converted labels are
  rejected. Wider selectors, case constants outside the supported 32-bit range,
  and labels nested in another statement remain unsupported. The narrow direct forward-`goto` and natural-cycle slices
  documented above do not extend switch lowering
- calls in conditional-expression branches are lowered through a lazy statement-level
  `if`; multiple calls, or a call combined with a potentially aliased mutable
  read other than the named static-storage reads checked in both orders
  above, in one unsequenced expression are rejected rather than choosing a C
  evaluation order; the same conservative boundary applies between function
  arguments and through a surrounding assignment expression
- expression-valued updates of memory lvalues, such as `j = p[i]++`
- initializers for arrays of structs or other unsupported aggregate objects
  outside the automatic/local and static-storage forms documented above

If you need one of these, add the smallest mdtest that motivates it before
expanding the parser or kernel.
