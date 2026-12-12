# Supported C++

Click checks selected C++20 functions and their reachable callees against
sidecar contracts. See [language coverage](../coverage.md) for a comparison
with C and Rust. Configure the [C++ unit](../cli/capture.md#project-units)
and its [compiler profile](../cli/capture.md#preliminary-c-semantic-artifact)
before capturing the source.

## Source selection

Each selected C++20 translation unit needs one matching compilation database
entry. Click exports the selected free function or ordinary method and the
uniquely named definitions reachable through supported direct calls.
An unsupported statement in an unrelated function is harmless. If a selected
function calls it, the exporter reports the statement at its source location
(`cpp_function_root_checks_an_unsupported_sibling_only_when_called` in
`tests/cpp_import.rs`).

## Exceptions and RTTI

With exceptions disabled, every reachable function must declare `noexcept`.
For a build with exceptions enabled, set `"exceptions": true` in the unit.
The observed Clang profile must match. The artifact records
`exception_behavior: "normal_only"` separately from each function's
`declared_noexcept` flag.

Under `normal_only`, free functions and ordinary methods may omit
`noexcept`. Click checks the entire reachable graph for normal returns
and rejects `throw`, `try`/`catch`, unresolved calls, and local object
construction. Borrowed references to supported trivially destructible
records may use checked fields and ordinary methods. Enabling RTTI also
permits those borrows but adds no `typeid` or `dynamic_cast` semantics.

A source may instead select `"exception_behavior": "ios_failure"`, with
`"exceptions": true`, for propagation of an opaque
`std::ios_base::failure`. It accepts the exact external narrow-string
constructor with its default `std::error_code` argument, using an ordinary
nonzero ASCII string literal of at most 4096 bytes. Configure a
`library_assertions` entry with `kind: "opaque_exception_constructor"`,
`function: "std::ios_base::failure::failure"`, and the declaration header's
relative `header` and `sha256`. The artifact records the resolved constructor,
canonical declaration file, literal and source span; loading checks them
against that configured pin and the locked input closure.

The constructor model returns a fresh opaque value, with no observable memory
effects. Exception storage and destruction belong to the C++ runtime.
**This profile assumes allocation failure terminates**, as with Bitcoin's
installed new-handler; it does not model propagation of `std::bad_alloc`
([trust](../../concepts/trust.md#library-interfaces)). Direct `throws` contracts
may borrow memory with `owns` and `views`, and must establish their footprint
and exceptional guarantees after a throw. The pinned `SpanReader::ignore`
fixture verifies the real `streams.h` through this boundary. Nontrivial
opaque-exception unwinding, typed class catches, base-class matching,
rethrow, message inspection and general class exceptions remain refused.
The existing `normal_only` and `scalar_int32` profiles retain their rules.

A source may select `"exception_behavior": "typed"`, with `"exceptions": true`,
for ordinary user-defined exception aggregates. `throw Error{code}` constructs
an opaque value of that exact imported class; `throws Error` (including a
qualified name such as `errors::ParseError`) names it in the sidecar. The
class must be a trivially copyable aggregate with trivial destruction, no
bases, and supported scalar fields. Empty tags such as `struct End {};` are
also supported. Every field must have an explicit initializer; its reads and
arithmetic definedness are checked in source order even though the payload
fields cannot be inspected. Construction and copying need no user-constructor
axiom. Scalar `int32` throws also work in this profile. A pinned
`std::ios_base::failure` construction still requires its library assertion.
User exception constructors, lvalue throws, nontrivial exception objects, class catches
and rethrow remain refused.

Exception-enabled profiles also admit user `noexcept` definitions, including
`noexcept(true)`, ordinary methods and supported constructors/destructors.
Their sidecars omit `throws`: the imported declaration requires a nonthrowing
contract, and the ordinary body proof must establish that no exception escapes.
The declaration is not an assumption that a throwing body is safe. The
exporter defers Clang's specific explicit-throw-in-noexcept warning to this
proof check; other compiler diagnostics retain their admission policy. A call to
a potentially throwing function is valid when the caller's preconditions and
the callee's exceptional guarantees exclude that outcome. Scalar exceptions
caught inside a `noexcept` function may also be verified. `noexcept(false)`
retains the ordinary potentially throwing interface. No additional sidecar
syntax is needed.

Normal cleanup stays checked in `noexcept` functions. `typed` and
`ios_failure` still refuse potentially throwing functions with automatic
destruction; general class unwinding and `std::terminate` paths are not
modeled. An escaping exception remains a proof refusal, even if a sidecar
tries to admit it with `throws`.

A source's separate `"exception_behavior": "scalar_int32"` requires
`"exceptions": true`. Its locked artifact may contain a source `throw` of a
typed `int` payload in an object-free function; the importer lowers that node
to Click's checked exceptional statement outcome. The contract uses
`throws int32` when it permits an escaping exception; a nonthrowing contract
must prove that outcome unreachable. Normal and exceptional postconditions
are proved separately. Reachable direct calls can propagate that exception
while normal scalar statements continue. One object-free
`try` with exactly one named by-value `catch (int name)` is also supported.
The handler binds the thrown payload and resumes from the thrown state, so a
caller can catch a verified helper's exception without declaring `throws`.
One narrow unwinding case is also supported: a `try` block may first
construct destructible automatic guards, then call a potentially throwing
helper. Each guard's public, non-virtual constructor and destructor must be explicitly
`noexcept`; the destructor runs on both normal and exceptional exits before
the handler observes state. The constructor's Click contract must establish
any object invariant required by the destructor that is not already available
from the checked execution state. The `cpp_one_guard_unwind` and
`cpp_two_guard_unwind` mdtests verify both outcomes with one and two guards;
the guards are destroyed in reverse construction order.
The importer still rejects nested handlers, catch-all or non-`int` handlers,
other local declarations inside either block, guards constructed after the call, returns
from a guarded `try`, and consuming or producing exceptional resources. This is not general
C++ unwinding support or an exception-ABI proof. Clang's typed
source semantics and the compiler/runtime implementation remain the trust
boundary. The config, artifact, and lock keep
it distinct from both the exception-disabled baseline and exception-enabled
`normal_only` profile.

## References and sidecar signatures

The following function increments its argument through a mutable reference.

```cpp
int increment(int& value) noexcept {
    value = value + 1;
    return value;
}
```

Click lowers the captured artifact directly to the kernel execution
vocabulary without generating C text or invoking the C parser. An `int&` or
`const int&` becomes an address-valued parameter with its pointee qualification
preserved. Reads become typed loads, while only the mutable reference permits a
typed store; signed addition retains the kernel's existing overflow check. The
lowered value remains paired with the immutable semantic artifact so Clang
declaration identities and source spans are not discarded.

The sidecar declares a reference as a reference, and its name is the object
it refers to:

<!-- verified-example: examples/basic-cpp/increment.click -->
```click
verifying "increment.cpp";

int32 increment(int32& value) {
    requires value < 2147483647;
    owns value;
    ensures value == old(value) + 1;
    ensures result == value;
}
```

`owns value` owns the referent, `value` reads it, and `&value` is its address,
for a contract that says two references alias (`requires &a == &b;`) or that a
stored pointer points at one. A struct reference names its fields as
`state.field`. Writing `int32* value` for an `int&` is a signature mismatch
that names both types; a C++ `int*` parameter stays a pointer. A member
function's receiver is the pointer `this`, as in C++: `this->fee`,
`owns *this`.

A pointer to a simple record, `Node*`, is a parameter, a local, a field and a
result, its value the record's address or null. `p->field` reads and writes
the record when `p` is a parameter or local. An arrow through a field or a
call result, `p->next->value`, is refused. `nullptr` initializes and assigns
one, and `==` and `!=` compare two of one record type. The sidecar writes the
type as the source does, in a head and in a specification's binder: a
resource over `p: Node*` describes a list by its nodes
(`mdtests/cpp_record_pointers.md`). A pointer to a polymorphic class is
refused.

`target = new Node{v, n};` allocates one such record with the global
`operator new`, its brace initializer naming one value per field in
declaration order, and assigns its address to a local or field. It is
admitted in a `noexcept` function: a failed allocation throws
`std::bad_alloc`, which there ends the program, so the result is never null
and the caller holds `allocation(p, sizeof(Node))` and `*p`, as after a
successful `malloc`. A contract writes `sizeof(Node)` for the record's size
and `aligned(p, 8)` where a callee needs the pointer's alignment. `delete p;`
ends a record with trivial destruction through the global `operator delete`,
needing the same resources as `free`; deleting null does nothing
(`mdtests/cpp_new_delete.md`). Array `new` and `delete[]`, placement `new`,
class-specific allocation functions and `new` in a declaration are refused.

A field may have a constant default member initializer, `Node* head =
nullptr;` or `unsigned long count = 0;`. A local built by the record's implicit
or defaulted default constructor, `Stack<int> stack;`, where every field has
one, is initialized from them in declaration order, as the constructor does.
Such a record may have its own written `noexcept` destructor, which runs at
each of the local's scope exits as a constructed object's does: `~Stack()`
deletes the remaining nodes in a `while` loop, and its sidecar contract
consumes the list (`Stack<int>::~Stack() { owns *this; consumes list:
nodes(this->head); }`). A class template's destructor is verified once for
every `T` as its methods are, `template<class T> Stack<T>::~Stack() { ... }`,
each instance's destructor taking that contract. A call made while such an
object lives runs inside its unwind cleanup; a `noexcept` callee's call still
has one successor, so `step()`, `step_until`, and the implicit tail pass it
as any call.
A scalar local may be passed for a native reference parameter, `int out = 0;
stack.pop(out);`: the callee receives its address. These and record pointers
and `new` verify the class template `Stack<T>` at its `int` instance
(`examples/cpp-stack/`), and once for every `T`
([`mdtests/cpp_generic_resource_checked_once.md`](https://github.com/clicklang/click/blob/master/mdtests/cpp_generic_resource_checked_once.md)).

Native `int&` and `const int&` results use `int32&` and `const int32&`
sidecar results. `result` reads the returned referent; `&result` identifies its
address. For example, a helper returning an existing reference parameter can
state `ensures &result == &value;` without reading backing storage. A value
claim such as `ensures result == old(value);` additionally needs a resource
for that storage. Returning an alias grants no new ownership or write authority.
Reference and pointer results remain distinct during signature checking, and
const qualification is preserved through modular calls and result temporaries.

The result profile returns existing integer reference parameters, including
direct call forwarding, and binds references through supported integer pointer
dereferences. New bindings use the shared kernel's checked object address:
the complete referent must occupy live storage, excluding null, expired and
one-past addresses. This check neither reads nor initializes the referent and
grants no access authority. Automatic `int&` and `const int&` locals can bind
existing references, supported pointer dereferences, and direct calls with
matching native reference results. Assignment through a mutable reference local
writes its referent; it does not rebind the alias.

Native element references are `int&`, `unsigned int&`, `unsigned char&` and
`std::byte&`, each possibly `const`, written `int32&`, `uint32&` and `uint8&`
in the sidecar. A C++ sidecar may also write `std::byte` itself, in a head,
contract or `sizeof`: it is `uint8`, and `const std::byte` is `const uint8`. They are admitted as parameters, results and locals. A call
that returns one can also be read or written directly, as in `return s[0];`
and `s[0] = v;`. A read is a typed load of the returned address and needs a
resource for the referent. A write needs a mutable referent and owns it; its
value must be free of calls and is read before the call, as C++17 sequences
an assignment's right operand first. Compound assignment through a returned
reference remains unsupported. Ending the local binding does
not end the backing object's lifetime. Scalar references to local objects,
temporary lifetime extension, rvalue references and nested reference
declarations remain unsupported.

Struct/class reference locals also bind existing objects: a record reference
parameter or alias, a local record object, a nested record member, or a
record-pointer dereference. `auto&` and `const auto&` retain Clang's resolved
record identity and const qualification. A proof reads `ref.field` and names
its address as `&ref`; the alias grants no memory permissions. Writes through
a mutable alias need ownership, and const aliases continue to observe writes
through a separately authorized mutable alias. Ending a reference binding does
not destroy its backing object. Pointer-based binding checks the complete
record's live byte footprint without reading or initializing its fields.

Struct/class lvalue-reference results use `Widget&` or `const Widget&` in
sidecar heads. `result.field` reads the returned record and `&result` names
its address. Functions may return an existing reference or supported object
lvalue, a nested record member, a record-pointer dereference, or forward a
matching reference-result call. Reference locals bind matching direct call
results as well as existing object lvalues. These calls preserve record
identity, const qualification, subobject bounds and backing authority; the
returned address grants no ownership or initialization. A dangling address
under an alias-only claim does not promise live backing; later accesses still
check storage lifetime and permissions.

A direct integer field read such as `return outer.get().value;` uses the
expression observer rules, including a nonthrowing getter with a read-only
contract. A simple assignment such as `outer.get().value = outer.first;`
evaluates the right operand before calling the getter. The store requires
writable authority for the selected field and a mutable record reference.
Both forms evaluate the getter once. Compound assignments with `+=` and
`-=` also support direct same-width signed integer fields on a returned
record reference. Click reads the selected field after the call, checks
signed overflow, and stores through the same returned reference. Rvalue
references and temporary lifetime extension are unsupported.

A record-reference name shared with a
different record layout or a non-reference object in another scope is refused,
rather than assigning its proof fields an ambiguous layout.

A proof names a reference local as it names a reference parameter. For
`int& r = value;`, `r` is the referent, as in `have r == 1;`, and `&r` is its
address, as in `have &r == &value;`. `r[0]` is refused with the form to
write. Binding a reference is not an assignment, so `assignment(r, N)` is
refused; a store through `r` is selected by its statement.

A reference argument bound to a native scalar field keeps that field's selected
bounds, matching the complete pointer value of `&object.field` in a contract.
An access beyond the member remains invalid even when a sibling field is also
available. See the checked
[member-reference equality](https://github.com/clicklang/click/blob/master/mdtests/cpp_a_member_reference_parameter_retains_its_member_equality.md)
and [sibling-access refusal](https://github.com/clicklang/click/blob/master/mdtests/cpp_a_member_reference_parameter_keeps_its_subobject.md).

Click checks each sidecar signature against the typed Clang declaration.
`click verify`, `click profile`, `click expand`, and `click audit` reuse the
same captured input offline. A braced `if` with a by-value `bool` can return
early or fall through (`branch-return`).

C++ `const` restricts access through that reference. It grants no `views`
resource and permits writes through mutable aliases. For example,
`const-reference-alias` writes through an `int&` and reads through an
aliased `const int&` with one `owns` resource.

### Parameter and result types

Supported parameters are by-value `bool` or signed/unsigned 32/64/128-bit integers, native element references,
`int*`, `unsigned int*` or `unsigned char*` (also pointers to const elements), one `const` signed-64 reference, and mutable or const references
to supported simple record types with distinct proof-facing names. Selected functions return `int`,
signed/unsigned 64/128-bit integers, `unsigned int`, `unsigned char`, `bool`, mutable `int*`, `unsigned int*` or `unsigned char*`,
native element references, supported record references, or `void`.

Free and ordinary member functions also admit mutable by-value simple-record
parameters with trivial copying and destruction, without base subobjects.
Clang-resolved trivial copy arguments retain a distinct `record_copy` artifact
node, nominal type, lvalue projection, and span. The shared aggregate model
copies the descriptor into separately owned parameter storage; pointer fields
keep their original backing allocation and do not grant access to it. Moves,
prvalue arguments, user-defined copy bodies, and nontrivial destruction remain
refused.

For a direct nonthrowing statement call or a direct call supplying a scalar
initializer or return, an opaque trivial copy constructor can initialize the
by-value parameter through its Click contract. The constructor's destination
and the callee's parameter are the same private object. The call can select the
constructor's produced resource using its parameter's address, with no raw
field reads or new authority over backing memory. Logical resources keyed by
the parameter's address must be discharged by the end of the full expression,
such as through a callee's `consumes` clause. Click then retires the parameter's
storage. Refresh an existing capture to retain this constructor call.

Contracts cannot observe a modified private parameter object as though it were
the caller's original object. Entry-state pointer values can still name
backing effects: `load<int32>(old(value.data))` reads current memory through the
entry pointer, while `old(load<int32>(value.data))` reads entry memory.

In `int64-predicate`, Clang retains the declaration identity and source span for a
direct `typedef long CAmount`, lowers `const CAmount&` as a const `int64*`,
retains the implicit `int`-to-signed-64 conversion of zero, and returns the
Boolean result of signed `>=`. Its exact all-input contract states the result
with a conditional expression and verifies offline:

<!-- verified-example: tests/fixtures/cpp-verification/int64-predicate/money_nonnegative.click -->
```click
verifying "money_nonnegative.cpp";

bool money_nonnegative(const int64& nValue) {
    owns nValue;
    ensures result == (if old(nValue) >= 0i64 { true } else { false });
} by {
    if nValue >= 0i64 {
        step_until(function.exit);
        close();
    } else {
        step_until(function.exit);
        close();
    }
}
```

The `constexpr-coin` fixture includes a pinned fixture-owned `<cstdint>`,
retains the ordered `CAmount` to `int64_t` alias chain across that locked
dependency, and imports one namespace-scope `static constexpr CAmount COIN =
100000000`. A reference to `COIN` carries its Clang declaration identity while
direct lowering uses its checked signed-64 evaluated value. The artifact also
retains the literal initializer and rejects disagreement between it and the
evaluated value. Offline loading needs neither Clang nor the exporter, but it
does rehash the declared header dependency.

The `constexpr-max-money` fixture extends that boundary to exactly one ordered
constant dependency: `MAX_MONEY = 21000000 * COIN`. The artifact retains both
declaration identities and the signed-64 multiplication tree, requires `COIN`
to precede `MAX_MONEY`, recomputes the result with checked multiplication, and
compares it with Clang's evaluated value. Direct lowering still substitutes the
validated `MAX_MONEY` value; it does not add runtime multiplication to the
kernel boundary. A second selected function in that fixture imports signed
64-bit `value <= MAX_MONEY`, retains the distinct Clang `<=` operator, and
lowers it directly to the kernel's inclusive signed comparison.
The third selection has the synthetic `value >= 0 && value <= MAX_MONEY`
shape. It retains Clang's built-in logical-and node and both comparisons,
then lowers to the kernel's left-to-right short-circuit operation with a
`bool` result. Its exact inclusive-range contract verifies offline; a false
upper-boundary contract fails.

These fixtures do not claim the host C++ standard library: their header is a
pinned input containing only the needed `int64_t` typedef. Mutable or
non-`constexpr` globals, undeclared header dependencies, broader or unordered
constant graphs, other constant expressions, mutable signed-64 references,
`!=`, `||`, and overloaded logical operators remain
outside the boundary. Signed integer operands in a Boolean context use the
checked nonzero conversion; they are not truncated to 32 bits first.

Selected or locked dependency headers also admit namespace-scope inline
`constexpr` 64-bit integer constants. Unsigned constants retain a uint64 literal
or a checked uint64 conversion of a signed int32 literal, optionally negated;
the importer independently recomputes the modulo-2^64 conversion and checks
Clang's evaluated value. Thus the pinned `std::dynamic_extent` remains
`18446744073709551615`, without a host-width or low-word substitution. Constant
declarations and initializer spans must belong to the locked source closure;
arbitrary constexpr calls and broader unsigned constant graphs remain refused.

Composed nonthrowing read-only observers can also supply scalar assignment
values. The shared scalar normalizer evaluates the RHS once before changing the
parameter, local, or supported int32 referent. Observer contracts still cannot
write, and each source read still requires caller-held authority.

The `direct-call` fixture selects a caller and captures the transitive closure
of definitions reached by discarded-result direct call statements. Each call
node records the declaration identity resolved by Clang, reference arguments
retain their parameter identity, and all captured functions lower into the
ordinary modular call environment. Each definition has its own sidecar
contract and proof. The artifact rejects recursion, ambiguous reachable names,
and missing definitions. Reachable functions that omit `noexcept` are accepted
only in an exception-enabled normal-only profile (including borrowed trivial records); the baseline profile
continues to reject them. Omitting `noexcept` does not itself declare a Click
exception.

The `return-call` fixtures add direct `return helper(...)` for matching signed
or unsigned 32/64/128-bit and Boolean return types, including concrete function and
method template instances. The typed `return_call` node retains the callee's
Clang identity, typed arguments, result type, source span, and cleanup chain.
Implicit calls on `this` retain the existing checked receiver interface; virtual
dispatch remains unsupported. Lowering captures the result in a
fresh local of its actual type before destroying automatic objects, then returns
that captured value. The synthetic fee wrappers keep Bitcoin's direct method
return-call shape and signed fast-path results; the full upstream wide fallback
is still unsupported.

Regressions prove arbitrary scalar forwarding, branch results, memory framing,
Boolean and wide results before normal cleanup, and object-free normal/exceptional
propagation. Caller proofs agree across verification, expansion/reverification,
and retained audit. Artifact checks reject return-type mismatches, invalid call
graphs, and missing or misordered cleanups. Uncaught return-call cleanup edges
reuse the existing scalar exception lowering and have structural coverage;
resource-bearing exceptional contracts and returns from guarded `try` regions
remain outside the supported surface slice.

## Callbacks and nested calls

A function-pointer parameter is a callback, as in C. Its type is a pointer to a
`noexcept`, non-variadic function whose parameters and result are bools,
supported integers or mutable native element pointers, `int (*f)(int) noexcept`;
a pointer to a function that may throw is refused, since a call through it would
need an exceptional contract. A call through it, `f(x)` or `(*f)(x)`, is a
`through_pointer` callee in the artifact naming the variable, and lowers to the
kernel's indirect call, so the sidecar's `requires Doubling(f)` supplies its
contract exactly as for C. The call may be a statement, a local's initializer or
a returned value, with value arguments and no nested call. `&f`, or `f` decayed
to a pointer, passed for such a parameter is a `function_address` value: the
importer exports `f` and checks that it is a `noexcept` free or static member
function of exactly the pointer's type, and the caller's proof shows that `f`
meets the required contract, from `f`'s own contract or an `executes` theorem.
A function-pointer local, `int (*g)(int) noexcept = f;` or `= &twice;`, is
initialized once with `&f` or another pointer of the same type, and calls go
through it as through a parameter. A parameter or local passed on as it is to
a function-pointer parameter of the same type is a `load` argument, so a
function that forwards a pointer requires the contract its callee requires.
Reassigning a pointer, storing one in memory, and any other read of its value
are refused (`tests/cpp_import.rs`, `*function_pointer*`).

A lambda that captures nothing, passed for such a parameter,
`apply([](int y) noexcept { return y + y; }, x)`, is its call operator's
address: the importer reads Clang's conversion of the closure to the pointer
type as a `function_address` of the call operator, which it exports as a free
function of the lambda's parameters. The sidecar selects it by its expression path in the enclosing function: `int caller.statement(0).call(0).argument(0)(int y) { ... } by { ... }`. A lambda in a member function, a capturing or
generic lambda, and a lambda used other than converted to a function pointer
are refused (`mdtests/cpp_lambda_named_contract.md`,
`tests/cpp_import.rs`, `cpp_lambdas_*`).

A `std::function<R(A...)>` parameter, by value or by `const` reference, is a
callable value of its signature, as a function pointer is; the sidecar head
writes it as the source does, `int apply(const std::function<int(int)>& f,
int x)`. Click models it as the callable it holds, never the library's
record, so its layout is not read, and a contract on it, `requires
Doubling(f)`, implies it is not empty: a call through it cannot throw
`std::bad_function_call`. `f(x)` is a call through the value. The exporter
reads the construction of a `std::function` argument from what it is made
of: a function is its address; another `std::function` parameter or local
is a load of the callable it holds; and a lambda is made from the values it
captures by copy, a closure creation the importer evaluates before the call
into a fresh local, by the lambda's instance function. The lambda's call
operator is exported with its captures as leading parameters, named for the
captured variables, and its sidecar contract reads them by name,
`int caller.statement(0).call(0).argument(0)(int y) { requires 0 <= k and k <= 1000; ensures
result == y + k; }`. A callee requiring a parameterized contract of the
value, `requires Adds(f, { amount: k })`, is met by refinement from the
lambda's contract fixed to its captured values, as for a Rust closure (see
[Rust closures](../rust.md#function-pointers-and-named-contracts)). A
capture by reference is refused, since C++ does not keep the variable from
changing while the closure lives, and so are captures of non-scalars,
`std::function` locals, and calls through a `std::function` that is not a
parameter or local (`tests/libcxx_functional.rs`, against the pinned closure
in `tests/fixtures/libcxx-functional`).

A direct free-function return call accepts one nested call argument, including
chains such as `return echo(echo(echo(value)));`. Other arguments must be stable
scalars: literals, locked compiler/constexpr constants, by-value scalar parameters
or scalar locals, and supported integer/Boolean casts of these values. Their
value cannot change across the nested call, and their evaluation is total, so
all C++ argument orders agree. Namespace-scope signed-64 `constexpr` constants
with internal linkage are accepted with or without explicit `static`, under the
existing bounded constant-graph checks. Concrete Boolean template substitutions
also retain their resolved constant value. Field reads and supported casts of
field reads are also admitted when the one nested call has only scalar value
inputs, with no reference/pointer arguments or further input calls. In this
closed profile, mutable globals and external calls are rejected, so such a
callee cannot acquire an alias to the caller's storage. Its field siblings are
checked and captured before the call; their values agree in every argument
order, and a throwing call cannot skip a read's authority check. This covers
`Div(Mul(fee, at_size), size, RoundDown)` with field-backed `fee` and `size`.
Reference reads, dereferences, arithmetic and side effects in siblings
remain outside this ordinary nested-call rule.

An argument list can also contain several direct, nonvirtual
`const noexcept` getters with no explicit parameters, as in
`sink(dst.data(), src.data(), dst.size())`. Each getter must have a checked
read-only, terminating contract. The argument types must match the getter results and
any other arguments must be stable scalars. The same rule permits a
projected receiver in a call such as `cursor.remaining.subspan(dst.size())`.
Click evaluates each getter once in argument order after establishing
that the evaluations are read-only and nonthrowing. The surrounding
function may itself throw.

An omitted argument of a supported integer type can come from a direct,
non-`constexpr`, `noexcept` helper with no arguments, such as `limit()` for
`int limit(int n = default_limit())`. The helper follows the ordinary
nested-call sequencing checks and runs once before `limit` is entered.
The import tracks the source supplying the default and records the nested
call at the omission site. An explicit argument uses the ordinary call path.
Integral constant defaults continue to use Clang's evaluated value.

Each nested result has a checked typed capture. An inner exception skips the
outer call and uses the return's cleanup edge. The validator checks each
nested callee, capture type, and sibling storage type and rejects recursive
graphs. Integer-local initializers and discarded calls follow the same
ordering rules as return calls. General value expressions, converted
arguments, and returned references or objects remain unsupported.
Converted integer-local initializers and scalar returns use the ordered
conversion chain described below.

Scalar evaluation is normalized within the C++ frontend into explicit
statements followed by a typed value. Initializer and return artifact wrappers
retain source context; they do not select separate evaluation semantics.
The same ordering policy applies to integer-local initializer, return,
and discarded call arguments. Constructor arguments remain outside nested-call
support. Regressions cover scalar widths/signedness, initializer capture before
cleanup, exception propagation, unsafe siblings in each source position, and
verification/expansion/reverification/audit agreement.

The frontend also prepares contract-facing signatures, Clang layouts, and
local-object metadata alongside kernel execution. C++ and Rust feed the same
prepared execution package to the verifier, using the signature/layout
vocabulary shared with plain C. The shared verifier does not reinterpret C++
artifacts or re-traverse C++ bodies; the original source and locked semantic
identity remain attached to the prepared input.

The synthetic fee fixture preserves `Div(Mul(fee, at_size), divisor, round_down)`
and verifies concrete positive/negative rounding and exact division with
64-bit helpers. It rejects hostile rounding claims, zero divisors, and unproved
product bounds. This does not import upstream Bitcoin fee evaluation: its
`__int128`, `Assume` annotations, and field-reading sibling
arguments still need support.

The `scalar-local` and `signed-arithmetic` fixtures add mutable automatic signed/unsigned
32/64-bit integer locals declared directly
in the function body. An integer local may omit its initializer: declaration
creates uninitialized storage, and a read is refused until execution establishes
initialization. Explicit initialization may use an already-supported integer
expression or a supported direct call. Reference and record locals retain their
initialization requirements. Local
declaration identity comes from Clang; direct-call initialization lowers to the
kernel's ordinary `Declare`, `CallResult`, and `Assign` statements. The call
retains its result before a separate assignment updates the local; both program
points can be named in proofs. Construction-return calls instead use
`CallConstruct` to initialize the supplied destination directly, without a copy.
Later reads and assignments use the existing scalar rules. This makes call results usable
without treating a compiler-resolved C++ expression as C source text.

Native `unsigned char` values use `uint8` contracts, preserving Clang's
resolved promotions and modulo narrowing conversions. Parameters, returns,
call captures, automatic locals and byte fields share the existing scalar
lowering. Byte fields retain their one-byte layout and independent authority.
Signed/plain character types and `char8_t` remain outside this admission.

Scoped enums with fixed unsigned-char backing also use `uint8` contracts.
Their artifact types retain declaration identity, qualified name, backing type,
scoped/fixed properties and a locked declaration span. Source loads, assignments
and calls require the same nominal type; explicit enum numeric casts preserve
Clang's conversion and use the ordinary native scalar model. An empty fixed
enum still permits all 256 backing values. The actual pinned `std::byte`
declaration has ordinary, expanded and retained offline coverage. Other enum
backings, unscoped enums, named-enumerator references and enum pointers remain
outside this profile. Enum values grant no character alias access; that privilege
is a separate boundary for checked byte pointers.

The `pointer` fixture distinguishes a mutable `int*` parameter from an `int&`
in the Clang artifact. A caller may take the address of its mutable reference
parameter and pass that pointer to a direct call. Pointer lvalue-to-rvalue
conversion, `*pointer` reads, and `*pointer = value` writes lower to the
kernel's existing address, typed-load, and typed-store operations, so the
sidecar must provide ordinary memory authority. Removing that authority or
claiming the wrong pointer-mediated memory effect fails verification.

Native pointer parameters, local aliases, returned pointers and callback
signatures retain pointee const qualification. `const int*`, `const unsigned
int*` and `const unsigned char*` use `const int32*`, `const uint32*` and
`const uint8*` sidecar types. Reads require `views` or `owns`; const does not
create permission or freeze a mutable alias. Implicit qualification and
`static_cast<const T*>(p)` add const without changing the address or native
element type, including converted call results. Null returns retain the
same qualification. Source and artifact checks refuse const removal,
mutable sidecar substitutions and stores through const pointers. Volatile
pointees, other character types and top-level const pointer variables remain
outside this profile.

The bounded native object-pointer profile also admits mutable `unsigned int*`
and `unsigned char*`, using `uint32*` and `uint8*` contracts. Loads, stores,
resolved calls and pointer fields retain their exact pointee type; pointer
arithmetic uses its native element stride. Addresses of automatic `int`,
`unsigned int` and `unsigned char` objects can be formed before initialization,
but reads still require an initialized object. Arbitrary enum pointers do not
acquire character byte-alias permission. Pointer locals, reinterpretation and
other pointee kinds are unsupported.

The `struct-member` fixture accepts one named, public, non-inheriting aggregate
`struct` whose fields are mutable `int`, signed 64-bit integers, or mutable `int*`. Clang supplies the
record and field declaration identities plus the exact LP64 size, alignment,
field offsets, and field widths. A function may receive an existing object by
mutable reference and read or write those fields with `object.field`; a pointer
loaded from a field may use the already-supported checked dereference rules.
The proof interface writes that reference as `struct Name*` and uses ordinary
field resources such as `owns state->saved`. Click does not reconstruct the
layout from C++ source or create a synthetic C body.

## Record returns and initialization

C++ record returns from live record lvalues admit Clang-resolved trivial copy
construction with trivial destruction and no base subobjects. Sidecars retain
`struct View` result types and `result.field` contracts, including embedded scalar
leaves, through the shared aggregate return model and checked nominal layouts.
Each copied leaf needs initialized read authority. Copying a pointer field does
not transfer ownership of its pointees or grant permission to read them. Copies
complete before automatic cleanup. User-defined copies, moves and named returns
of automatic records remain outside the copy-return slice.

Bounded prvalue construction returns, aggregate-call forwarding and initialization
from such a call use the shared construction mode. The importer recomputes an
eligibility restriction over constructor and helper bodies: their stored values
depend on evaluated by-value arguments and constants, without aliasable memory
reads, storage-address escape or runtime effects. Embedded constructors and pure
helpers satisfy the same restriction. Ordinary checked helper contracts remain
required. This establishes field-value equivalence across C++20's permitted
trivial result copies; a prvalue category alone is not a no-copy guarantee.
Native result types and contracts are unchanged, and incomplete construction is
refused. Address-sensitive returned constructors, nontrivial destruction, NRVO
and mixed copy/construction return branches remain outside this profile.

Returned-constructor arguments also admit composed nonthrowing expression
observers when every argument is a value expression. The existing observer
contract check requires read-only effects, and the shared scalar normalizer
evaluates each call once before construction. Mixing these expressions with
ordinary nested calls or reference arguments remains refused. Constructor-body
eligibility still applies independently to the already evaluated arguments.

Assignment from an admitted construction-return call requires Clang-resolved
trivial copy assignment and an exact nominal RHS temporary lasting for the full
expression. Click constructs into distinct raw RHS storage, copies into the live
LHS and retires the RHS. References into separate backing remain usable only
under the caller's existing authority. Move assignment, user-defined assignment
and other materialization shapes remain refused.

Taking the address of a supported int32 record field uses its checked Clang
projection and the shared storage-lifetime checks. It preserves const
qualification inherited from the root object and does not read the field or
grant permission to dereference the resulting pointer. Constructor initializers
can therefore store a pointer to a field of the destination object. This differs
from copying an existing descriptor, which preserves pointer values rather than
rebasing them to a new object. Returned constructors use the narrower eligibility restriction above.

Native int32 reference results and locals can also bind supported record fields
through that same checked field-address path. Const qualification is preserved;
a returned alias grants no backing authority. An external backing reference
can remain readable and writable after a descriptor's destructor clears its
pointer field, when the caller retains the corresponding backing authority.
A reference into a destroyed automatic object's own field cannot be read.

Literal `nullptr` and integer zero converted to mutable native `int*`,
`unsigned int*` or `unsigned char*`, implicitly or
through an explicit cast, lower to the shared C null pointer value. Returning
or storing that value needs no pointee authority and grants none. Dereferencing
it remains subject to the shared live-storage and access checks. Same-type
explicit pointer casts preserve identity. Other pointee types, nonliteral
`nullptr_t` expressions, and nonzero integer-to-pointer casts remain refused.

Mutable pointers to the pinned libstdc++ `std::byte` declaration also use native
`uint8*` contracts, with one-byte loads, stores, offsets and field layout.
The importer checks the enum identity and declaration span against the locked
libstdc++ header hash, including offline artifacts. Other enums retain their
native scalar values but do not gain byte pointer or alias permission. The
current standard-byte profile is limited to that pinned header; other standard
library versions require a separately checked declaration pin. Taking an
uninitialized automatic byte object's address does not read or initialize it;
a checked store does. Initialized mutable native pointer locals retain their
pointee types through direct values, captured calls and same-type assignment.
Their initializer remains mandatory.

Explicit `reinterpret_cast` to the authenticated `std::byte*` is admitted from
mutable native int32, uint32 and unsigned-byte pointers. It changes the access
type and byte stride without granting ownership or initialization, and retains
an explicit artifact node or call-result conversion. Reverse typed casts,
nonstandard enum targets, const removal and general character-pointer
reinterpretation remain refused. Concrete byte stores use the shared byte
representation rules; on the selected target, four checked stores can initialize
an unwritten declared uint32, while partial stores cannot. Output transfer
also composes with this view: a body-checked helper that consumes
four unwritten bytes and produces them initialized can specify each output byte;
the caller can prove the exact little-endian uint32 when reading its declared
object. Builtin native scalar pointer subscripts `p[i]` and `i[p]` with 32/64-bit
integer indices use the same checked pointer-add/load/store forms as `*(p + i)`.

Native contract casts such as `result == p as (uint8 *)` express pointer identity across access
types without granting authority. Dynamic-extent `std::span<std::byte>`
retains authenticated standard-byte template arguments, including their
positions and locked declaration metadata even when fields do not mention
the enum. Other enum template arguments remain refused. A class template
also takes `unsigned char` as a type argument, as in `std::span<unsigned char>`;
integral template values remain 32/64-bit. The library contract
for dynamic-extent `std::as_writable_bytes(std::span<int>)` and
`std::as_writable_bytes(std::span<unsigned int>)` preserves the backing address and
returns four times the native element count, without granting backing authority.
Supported `const` and `constexpr` native integer locals use shared scalar
construction: allocate, initialize once, and freeze the object while retaining
its address and lifetime. Ordinary assignment and alias writes cannot mutate
read-only storage. Helper-result initializers use checked mutable captures and
then initialize the distinct source object. Const aggregate and array locals
and general constant evaluation are unsupported.

Static scalar methods use a distinct `static_method` artifact kind with their
class and declaration identities, without an implicit receiver or object-layout
requirement. Select an ordinary declaration with `Class::helper`; reachable
concrete function-template instances retain their existing distinct names.
Class-qualified and unqualified calls support the existing scalar initializer
and return-call positions, including one nested call with stable scalar siblings.
Parameters and results must be supported by-value integer or Boolean scalars.
Object-qualified static calls are rejected, including calls whose receiver has
side effects. Virtual dispatch and reference/pointer helper signatures are
unsupported. An unrelated unsupported field does not block a static
helper that never accesses object storage.

### Method signatures

For non-static, non-virtual methods on a supported record, select the
qualified name, such as `FeeFrac::IsEmpty`, `FeeFrac::operator+=` or
`FeeFrac::operator-=`.

A C++ sidecar writes each head as C++ declares the function:
`bool FeeFrac::IsEmpty() const`, `void FeeFrac::operator+=(const FeeFrac& other)`,
`Restore::Restore(int* slot)`, `Restore::~Restore()`, a static member as
`static int64 FeeFrac::Div(int128 n, int32 d, bool round_down)`, and a function
template instance as `choose<true>(int a, int b)`. A record is named by its own
name, without `struct`. A member function's receiver `this` is implicit, and
the head's trailing `const` makes it `const FeeFrac* this`; a contract clause
names it `this`. Const record reference parameters retain the same
qualification. This restricts writes through that parameter without
forbidding an alias through a mutable parameter. Diagnostics, claim owners and proof steps name the function as the head
does: `FeeFrac::IsEmpty`, `FeeFrac::operator+=`, `Restore::Restore`,
`choose<true>`. A member of a class template instance is written with the
instance as Clang prints it against its template's parameters, which
leaves out trailing arguments equal to their defaults and integer
suffixes: `Stored<long long>::Stored(int64 next)`,
`int32 Box<SizeTag, true>::Read() const`, `std::span<int>::size`,
`std::span<int, 4>::size`;
so are `extern` and named-contract heads, a proof step's callee,
`step(FeeFrac::IsEmpty)`, the target of an
`executes` theorem, and a function's address, `&FeeFrac::EvaluateFeeDown`.
The importer names each function by its C++ path, which the artifact
records, as the Rust importer names an item by its path: `__cpp_q` and each
segment with its length, an identifier as written and any other segment,
such as `operator+=`, `~Restore` or `Stored<long long>`, as its bytes in hex.
The encoding is self-delimiting, so a diagnostic decodes it without the
import; a claim argument may name a label either way. A free function with
a one-word path keeps that name. An artifact locked before paths were
exported is refused with a request to run `click capture` again. Direct nonvirtual `operator[]`
methods also use this method-call path, with `Class::operator[]` both as the
selector and as the head's declarator. The receiver must be a live record lvalue; argument and result types,
const qualification and reference authority follow the ordinary method rules.
This does not admit other overloaded operators or temporary receivers.

Unused member functions, constructors, templates, and nested declarations are
not imported into the execution graph. Reachable definitions and the record's
complete supported field layout are still checked. Overloaded proof names and
reachable unsupported bodies fail import.

Direct `object.method(...)`, explicit `operator+=`/`operator-=`, and
`object += other`/`object -= other` calls bind that receiver to the selected declaration identity. Call arguments
must be direct supported references or the existing value arguments; pointer
receivers other than `this`, other overloaded operators, and call results
outside the scalar-local initializer and direct scalar return-call slices remain unsupported.
Same-width signed field `+=` and `-=` use checked loads, arithmetic, and
stores. Compound updates with side effects or mixed-width conversions remain
unsupported. Overflow obligations apply to each field's
width. The fixtures prove disjoint-object addition, self-addition with one set
of field resources, and preservation of unrelated caller memory; they reject
false claims and missing authority or overflow bounds.

The [Bitcoin Core integration](https://github.com/clicklang/click/blob/master/integrations/bitcoin-core-money-range/README.md#fee-frac-value-methods)
verifies these same properties for unchanged upstream `FeeFrac` methods under
the real project profile. This does not prove the class's other methods or
its documented application invariant.

## Artifact validation and limits

The offline checker validates recursive function metadata before checking the
supported semantic profile. It checks source spans, declaration metadata, and
type-alias origins and cycles throughout both branch arms, scopes, handlers,
initializers, calls, and cleanup lists. A malformed node inside an unsupported
lifetime arrangement reports a metadata error first. Supported widths, operand
types, lexical visibility, and cleanup ordering are checked separately; valid
metadata alone does not make a construct supported.

Artifact resource limits are independent of the supported C++ semantic profile:

| Budget | Limit |
| --- | ---: |
| Record declarations | 256 |
| Constant declarations | 1,024 |
| Function declarations, including the selected root | 1,024 |
| Call graph depth, including the selected root | 64 |
| Local declarations per function, including catch bindings | 1,024 |
| Cleanup scopes per function | 256 |
| Serialized JSON object/array nesting | 96 |
| Serialized JSON objects and arrays | 65,536 |
| Preprocessor files | 4,096 |

Exhaustion names the budget. Serialized bounds are checked before decoding;
the pinned exporter also bounds declaration discovery. Structural checks still
reject duplicate IDs, missing or mismatched references, invalid layouts, and
declarations outside the selected graph. Recursive calls remain unsupported
semantics. Acyclic constant forests may have multiple leaves and longer chains;
each initializer retains the supported literal-leaf or literal-times-prior-constant
form, and the checker independently recomputes every evaluated value. Multiple
record layouts reuse the existing field-type, explicit ABI, and ownership rules.
Local and scope budgets count both branch arms; parameters do not count as
local declarations. The exporter and checker enforce these counts independently.
Lifetime combination restrictions described below remain semantic-profile rules.

C++ graph validation indexes each function's parameter, local, and catch-binding
identities once. Reference arguments and destructor edges use borrowed type
lookups. Reusing a declaration ID anywhere in the function is rejected, including
across sibling scopes. Equal local names in disjoint scopes remain distinct
when their declaration IDs differ. Separate lexical and lifetime validation
checks visibility, construction, and cleanup order.

## Declaration identity and overloads

C++ calls and contracts bind through Clang declaration IDs. A proof names a
declaration by its C++ path, such as `A::Nested::echo` or
`(anonymous namespace)::same`. For declarations that share a path, the
importer keeps the path and the checked Clang identity distinct. Diagnostics
render the path. The lowered-import API exposes the verifier key through
`contract_name(declaration_id)`.
Reachable overloads are supported. A head at their shared path selects the
overload whose receiver constness and parameter types it writes,
`int& Box::get()` or `const int& Box::get() const`; a head that matches none,
or more than one, is refused. Selecting an overloaded declaration as a
`click verify` target, a proof step's callee or an address still fails.

## Assumptions and scalar operations

A direct statement `__builtin_assume(condition)` creates a checked proof
obligation at its source location. The condition must be proved from contracts
or preceding control flow; the importer never inserts it as a trusted fact.
Lowering uses the common kernel's labeled assertion operation. A missing or
false condition fails verification even when the function's result claim would
otherwise hold. Normal returns and destructor cleanup remain unchanged.

Clang identifies the intrinsic by builtin declaration identity. An ordinary
function named `Assume` has ordinary call semantics. The builtin does not
evaluate its operand, so Click accepts only total predicates over by-value
scalar parameters/locals and locked constants: supported casts, comparisons,
and logical conjunction. Reference/pointer/field reads, runtime calls, arithmetic,
and side effects are rejected. Compiler-folded constants retain the existing
pinned-Clang constant policy. Bitcoin's library `Assume` macro and general
assertion/abort behavior remain unsupported.

Scalar interpretation is shared by the artifact validator, execution lowering,
and proof-facing signatures. It distinguishes mutable and const qualification
from the seven supported value kinds: Boolean, int32, int64, uint32, uint64,
int128, and uint128.
Integer literals use one checked parser in validation and lowering. Source
aliases preserve their origin without changing the value kind. Reference and
record-field restrictions remain specific to their positions in the profile.
Explicit integral casts use one C++ conversion policy over the common kernel;
the frontend does not re-infer promotions from source syntax.

The `signed-arithmetic` fixture lowers signed 32/64-bit `+`, `-`, `*`, `/`,
`%`, unary negation, and `==`, `!=`, `<`, `>`, `<=`, `>=` into the common checked
kernel. Clang's integral promotions and signed casts are explicit artifact
nodes; mixed-width operands require those conversions. Signed 64-to-32
narrowing follows C++20's modulo semantics using the kernel's unsigned bit
conversion and signed reinterpretation. Boolean conversion preserves the
nonzero meaning of all 64 bits: a C++ `bool` is Click's logical `Bool`, a
conversion to it is the test `x != 0`, and a `bool` promoted to an integer is
its value `b as int32`, 1 when it holds and 0 otherwise. Division truncates towards zero, and remainder
has the dividend's sign. Zero divisors and the `MIN / -1` and `MIN % -1`
overflow pair fail verification. Addition, subtraction, multiplication, and
negation retain their signed-overflow obligations. Scalar local call initializers
also accept an ordered chain of Clang-resolved integral and Boolean conversions,
including explicit same-type alias casts. Each conversion retains its exact
cast kind, explicit/implicit origin, source and result types, alias origin,
and executable source span. The shared scalar normalizer calls the helper once
into a temporary of its original return type, then converts that captured value
into the declared local. Direct matching-type calls keep their existing lowering.
C++20 narrowing uses the same modulo policy as pure casts; it does not establish
a mathematical result-fit claim or remove overflow obligations in the callee.
Modular contracts, memory authority and exception cleanup still apply.

Scalar returns use the same conversion-chain exporter, metadata validator and
normalizer. This admits implicit return widening and explicit integral/Boolean
casts around a whole direct call, including same-type alias wrappers. Callee
contracts keep the original return type; the return node records the final
converted type, and graph validation checks both ends of the chain. Lowering
evaluates the call once, converts its capture, then captures the converted
result before any active destructor runs. Throwing calls use the existing
exception cleanup edge. Normal and scalar exceptional contracts have offline
ordinary/expanded/retained proof coverage; resource-bearing exceptional
contracts remain outside the proof surface.

Both contexts bound a chain to 256 Clang conversion steps in the exporter and
artifact validator, so a flat artifact cannot build unbounded nested kernel
casts. Converted arguments, arithmetic around calls and call-based brace
initializers are unsupported. Original 128-bit callee results retain their typed capture through conversion.
For a value-preserving narrowing proof, name the captured result, transport both
destination bounds from its modular contract, and apply the existing checked
cast certificate to that value. This also checks initializer and return proofs
offline; no automatic observer normalization or range inference is implied.

The pinned unchanged Bitcoin `CFeeRate::GetFeePerK` separately composes the
unified Down contract at 1000 bytes, with positive size and explicit result fit.
It has no empty-rate branch or minimum correction.

The pinned unchanged Bitcoin `CFeeRate::GetFee` integration composes the
read-only `IsEmpty` contract and the unified Up result-fit contract through
these calls and conversions. It proves zero for an empty rate without fee or
fit premises, ceiling rounding on the nonempty profile, the negative minimum
correction, int64 result bounds and both field frames. See the
[integration proof and explicit assumptions](https://github.com/clicklang/click/blob/master/integrations/bitcoin-core-money-range/README.md#getfee-composition).

## Wide integers and conversions

Click supports signed and unsigned `__int128` locals, compiler constants,
by-value parameters, results and matching-width call captures. Sidecars
use `int128` and `uint128`. The following rules apply even when the
postcondition is trivial.

- **Conversions.** `to_integer(value)` observes all 128 bits.
  `to_int128(z)` and `to_uint128(z)` require both destination bounds.
  C++20 integral casts use modulo conversion. Conversion to Boolean tests
  the full value. Bounded `close()` recognizes direct observer equalities
  but cannot chain two of them through nested calls.
- **Initialization.** A single integer or Boolean brace initializer such as
  `__int128{a}` or `long value{n}` preserves Clang's resolved conversion,
  argument stability and compiler-`known` checks. Clang rejects narrowing.
  Click rejects empty lists, unsupported widths and unsupported effects.
- **Multiplication.** Both signed range guards must hold. The kernel then
  certifies the exact Integer product, which a proof can use without an
  extra assumption. Widening a narrow product after multiplication leaves
  its original overflow obligation intact. See the
  [`FeeFrac::Mul` proof](https://github.com/clicklang/click/blob/master/integrations/bitcoin-core-money-range/README.md#wide-fee-product).
- **Division and remainder.** Both require a nonzero divisor. Signed operations
  also exclude `MIN / -1` and `MIN % -1`. State that guard as
  `to_integer(a) != MIN or to_integer(b) != -1`, replacing `MIN` with the
  full Integer literal. Division truncates toward zero. A nonzero remainder
  has the dividend's sign. Use `truncating_quotient(to_integer(a), to_integer(b))`
  and `truncating_remainder(to_integer(a), to_integer(b))` for exact results.
- **Comparisons.** All six comparisons use full-width values with their
  resolved signedness. Clang's promotions are explicit, including conversion
  of a negative narrow operand to unsigned 128 bits. Contracts relate the
  Boolean result (`0` or `1`) to comparisons of the operands' `to_integer`
  values. Exact or complementary premises settle known results. The 32/64-bit
  scalar profile also supports `!=`.

Wide pointers, references, record fields, arrays, negation, addition,
subtraction and unsigned multiplication are unsupported.

### Narrowing wide integers

Narrowing to a signed or unsigned 32/64-bit result wraps out-of-range values.
To prove a cast preserves the mathematical value, use `integer_cast_identity`
with two named constant-endpoint bounds on the source observation. Both
bounds must fit the destination. Quotient and remainder casts also require
the native definedness guards.

Use `integer_division_bounds` to derive bounds from operand intervals and
`integer_relation_transport` to transfer them along the native observation
equality before applying the cast identity. These steps are explicit. See
[Integer cast identities](../../internals/mathematical-integers.md#range-checked-modulo-cast-identities).

### Unsigned 32-bit and 64-bit arithmetic

Unsigned 32/64-bit scalar parameters, returns, locals, direct captures, and
same-type arithmetic/comparisons use the common unsigned kernel types.
Addition, subtraction, multiplication and negation wrap modulo the width;
division and remainder require a nonzero divisor. Clang exports the usual
arithmetic conversions explicitly, so mixed signed/unsigned source expressions
retain their C++ meaning. Signed-to-unsigned conversion is modulo the target
width; unsigned-to-int32 narrowing reinterprets the low 32 bits. Uint32-to-int64
is an exact widening. C++20 uint64-to-int64 conversion preserves all 64 bits:
values through `INT64_MAX` retain their value, and higher values denote the
congruent signed value modulo 2^64. The importer selects the explicit kernel
`UInt64BitsToInt64` cast mode; ordinary C casts retain their existing checks and
supported slice. Subsequent signed operations retain overflow obligations.
Unsigned references and record fields, runtime narrow/wide integer types,
bitwise operations, and general templates are unsupported.

The `unsigned-arithmetic` and `signed-conversion` fixtures exercise
wraparound, sign-bit boundaries, casts and fee rounding examples. These
cases establish neither the full `EvaluateFee` implementation nor a general
rounding theorem.

## Compiler constants and layout

The pinned Clang exporter evaluates constant `sizeof` expressions and static
zero-argument constexpr `std::numeric_limits::max()` calls in selected expression
positions. These produce distinct `compiler_constant` nodes with a checked
32/64/128-bit value/type and the original source span. The exporter preserves runtime
expression semantics under the pinned target and locked preprocessor input
closure. Standard-library semantics remain part of the trusted compiler input.
Runtime calls are never folded by this allowlist. General constexpr calls in
runtime expression positions, unsigned namespace constants, and local
call-capture initializer forms outside the ordinary call slice remain unsupported. The unchanged Bitcoin `GetSizeOfCompactSize` proof covers every
uint64 input in four disjoint ranges, checks expansion and retained audit, and
rejects false encoded-length claims. It proves encoded length, not serialized
bytes or a round trip.

Concrete function-template instances are supported when reached through an
ordinary selected caller and their instantiated operations fit the existing
profile. Boolean value arguments and unqualified builtin `bool`, `int`,
`unsigned int`, `long`, `unsigned long`, `long long`, and `unsigned long long`
type arguments are accepted. Each instance keeps its distinct Clang USR.
A sidecar names an instance as Clang prints it, `choose<true>`,
`identity<unsigned long>` or `Value::select<false>`; type aliases print as
their canonical type, and equal-width types such as `long` and `long long`
remain distinct. Callable name collisions use the existing injective
Clang-declaration identity names.

Concrete class-template instances reached through ordinary selected callers
are written as Clang prints them, including
named empty trivial tag types declared in the locked import root:
`Box<int, false>` and `Box<SizeTag, true>`. A type in a head or clause
writes a record by its C++ path, `Box<int, false>&`, `ns::Rec*` or
`std::span<int>&`, or by the layout name the importer records,
`struct Box__int__bool_false`, from ordered builtin/Boolean argument tokens
and `__tag_Name` for a tag type. Diagnostics print the C++ path,
`Box<int, false>`, for a layout name.
Qualified tag names include their namespace components. Clang's canonical USR
keeps each record, field and method nominally distinct even when layouts match;
aliases share the canonical instance. Method, constructor and destructor names
use the concrete record name. Record-name collisions are import errors. At most
32 class arguments are supported. Clang completes reachable specializations
before layout export, including unused reference parameter types.
Instances with a layout must satisfy
the ordinary record and executable-body profile, including the bounded single-base layout profile below, supported fields and
destruction, and no virtual dispatch. Empty tags serve only as type arguments;
this does not add empty runtime objects. Click verifies the
resolved layout and bodies without performing template substitution itself.

### Layout-free class addresses

References and mutable pointer parameters to named forward-declared classes
can be passed to contracted calls. The C++ artifact retains the class's
nominal declaration. A reference also retains its constness. These addresses
carry no access to object bytes. Field projections,
by-value operations, and automatic storage require a modeled layout.

The catalog can select this boundary for a complete system class as well. An
existing `const std::vector<unsigned char>&` can call `size()`, `empty()`,
`data()`, and bounded `operator[]` under Click contracts that read a
`vector_state` resource keyed by the receiver. The
[vector reference](../library/index.md#stdvectorunsigned-char) shows how
a caller supplies backing bytes when it passes a span to a reader.
The importer retains the class and method identities from Clang. The artifact
contains no allocator layout, object fields, or library body
(`tests/cpp_import.rs::byte_vector_size_uses_a_layout_free_catalog_contract`).

### Class templates verified once

A class template a source lists in `templates`, `Cell<T>`, is also exported at
an abstract type argument for each of its type parameters: a record that
the exporter declares ahead of the translation unit and prints as the
parameter's name, whose size Click reads as `sizeof(T)`. A written method of an instance a caller
reaches, `Cell<int>::set`, is exported with its signature only and the method
it is an instance of, `Cell<T>::set`, whose body is exported at the abstract
argument. In that body a value of `T` is a value of the type parameter `T`:
it is passed, returned, copied into locals and fields, and read and written
through `T&`, and nothing else. A sidecar states and proves the generic method
once, with `T` an abstract type in its head, contract and proof:

```text
template<class T> void Cell<T>::set(T v) {
    owns *this;
    ensures this->value == v;
}
```

Each instance has that contract at its types, written out from the generic
block and read at the instance's own Clang layout: `Cell<int>`'s `value` is a
4-byte `int`, `Cell<T>`'s `sizeof(T)` bytes. The sidecar does not write an instance's
contract; `void Cell<int>::set(int v) { ... }` is refused. An instance's
parameters take the instance's own names, by position: if Clang names
`Cell<int>::set`'s parameter `value`, the written-out contract reads `value`
where the template wrote `v`, so a template need not write an implementation's
reserved names (libstdc++'s `__count`). A non-template head restates its one
declaration and keeps its names exactly.

A value of `T` takes `sizeof(T)` bytes, a size Click does not know, so a
record holding one, `Node<T>`, has a symbolic layout. Its fields before the
first that depends on `T` (a `T` value or an embedded record that holds
one) keep their fixed ABI offsets, after the vtable pointer of a polymorphic
class; that field and each after it lie at `offsetof(Node<T>, value)`, and
the record's size is `sizeof(Node<T>)`, terms that are each instance's own
numbers. Two fields of one object are apart by the layout, whatever their
offsets, and each lies inside the object's `sizeof(Node<T>)` bytes. So
`*p` for a `Node<T>* p` is `p[0u64..sizeof(Node<T>)]`, `new Node<T>`
allocates `sizeof(Node<T>)` bytes, `owns allocation(p, sizeof(Node<T>))`
states that allocation, and a `T&` parameter owns `sizeof(T)` bytes. A claim
that a size is one number, `sizeof(Pair<T>) == 16`, does not hold for every
`T` and fails
([`mdtests/cpp_class_template_size_depends_on_its_arguments.md`](https://github.com/clicklang/click/blob/master/mdtests/cpp_class_template_size_depends_on_its_arguments.md)).

A resource takes type parameters as a method does, `resource nodes<T>(p:
Node<T>*) { field items: List<T>; ... }`, and each use names its arguments,
`nodes<T>(this->head)` in a generic method and `nodes<int>(stack.head)` in a
caller. The sidecar writes the resource out at its own parameters, checked
once for every `T`, and at each argument list a use names, the written
instance methods' included, each laid out at its types. A generic spec
function, `function length<T>(xs: List<T>) -> Integer`, may compute with
Integer, and a contract or proof unfolds it at a list of abstract values
([`mdtests/cpp_generic_resource_checked_once.md`](https://github.com/clicklang/click/blob/master/mdtests/cpp_generic_resource_checked_once.md)).
A method that reads a value of `T` out of a node the resource owns, as the
stack's `pop` does, is proved once too: a read of a node's `T` field whose
bytes no store changed since the resource stated its value is that value,
whether the read is the C body's (`out = node->value`) or a `fold`'s
(`fact p->value == value` at a later point).

The exporter keeps the body the same at every type argument. It refuses a
listed template, or a template its generic bodies use at abstract arguments,
`Node<T>`, that has an explicit or partial specialization, or an explicitly
specialized member; a generic body whose template pattern has `if constexpr`,
a size, alignment, type trait or `noexcept` test of a template argument, a name
in a template argument's scope, a cast or conversion involving a template
argument, a concept or `requires` test, or a static data member of a template;
and a value of `T` passed to anything but a method of a template at abstract
arguments, which could be another overload or specialization at each type. A
listed template takes exactly the type parameters it is named with, without
defaults, packs or non-type parameters, and its written constructors are
unsupported.

A sidecar template also takes a non-type parameter, an extent written
`std::size_t N`, `size_t N` or `unsigned long N`:
`template<class T, std::size_t N> unsigned long Buf<T, N>::size() const {
ensures result == N; }`. Each instance writes the extent as a `uint64`
literal in its contract, `4u64`, and as Clang prints it in its path,
`Buf<int, 4>::size`. The exporter does not yet export a template with a
non-type parameter at abstract arguments, so only the Click library's
templates, whose instances are imported axioms, are written out this way
today (`std::span<T, N>`, `std::array<T, N>`). An
instance's type arguments are the scalars of a concrete instance above
([`mdtests/cpp_class_template_verified_once.md`](https://github.com/clicklang/click/blob/master/mdtests/cpp_class_template_verified_once.md)).

A method with a `const` and a mutable overload, `T& get()` and `const T&
get() const`, is two template methods at one path, each stated once. A head
at a path that overloads share names the overload whose receiver constness
and parameter types it writes, as any C++ head does, and each instance is
written out from the template method whose head has its receiver's
constness: `Cell<int>::get` called through a `const` reference from `const T&
Cell<T>::get() const`
([`mdtests/cpp_class_template_const_overloads.md`](https://github.com/clicklang/click/blob/master/mdtests/cpp_class_template_const_overloads.md)).
Overloads of a template method that differ otherwise are refused.

A `do { ... } while (false)` or `do { ... } while (0)` wrapper executes its checked body
once through the shared conditional model. Only literal false conditions are
admitted for `do`; break/continue and nested automatic locals in it remain
refused. This admits the wrapper shape used by assertion macros without
assuming their bodies or conditions.

A `while (condition) { ... }` loop lowers to the kernel's loop, and the
sidecar proves it with the `loop { ... }` tactic as for C. The condition is an
expression evaluated before each iteration, not a call; the body may declare
scalar and pointer locals, which live for one iteration, and may return. A
condition variable, `break`, `continue`, a record object declared in the body
and `for` loops are refused
([`mdtests/cpp_while_loop_deletes_a_list.md`](https://github.com/clicklang/click/blob/master/mdtests/cpp_while_loop_deletes_a_list.md),
[`mdtests/cpp_while_loop_that_leaks_a_node_is_refused.md`](https://github.com/clicklang/click/blob/master/mdtests/cpp_while_loop_that_leaks_a_node_is_refused.md)).

Return values and ordinary `if` conditions may contain direct, nonthrowing
scalar observer calls inside supported arithmetic, comparisons, pointer offsets
and reference-address formation. The normal-only profile requires every such
callee, including nested argument calls, to verify with `views` permissions
only. Ownership transfer and resource construction are refused. A final
unchanged-value claim alone does not qualify an observer: writes followed by
restoration still fail under views. Native `const` is not a substitute for this
proof.

These calls reuse the scalar-call normalizer and modular contracts. Read-only
permissions establish that unsequenced operands cannot interfere; short-circuit
`&&` places the right operand's call prefix inside the conditional branch, so
an unevaluated operand needs no read permission. Assignment, local initialization,
constructor arguments and other expression-call contexts remain unsupported.
Ordinary, expanded and retained proofs cover symbolic field reads, nested
arguments, signed widening and short-circuit permissions; false claims, writes,
owning contracts and forged call identities/types/spans are refused.

Integral logical negation also uses shared C truth conversion and returns a
native Boolean, including full-width unsigned values and observer results.
In selected runtime function bodies, `__builtin_is_constant_evaluated()`
returns false. Clang still selects manifestly constant `if constexpr` branches;
this operation does not replace compile-time evaluation. Supported read-only
scalar locals retain initialized storage, but their initializers cannot observe
constant-evaluation context directly or through reachable callees. This checked
boundary prevents a runtime `false` from standing in for a constant evaluation;
unrelated runtime observers remain supported.
`__builtin_unreachable()` becomes a checked false assertion: its execution
path must be proved unreachable.

Macros from declared dependency headers retain their locked definitions and
use Clang's expansion locations within the executable function. Missing macro
dependencies are refused, and changing a definition invalidates the offline
artifact. Reference typedefs compare their resolved pointee types, retaining
width and const qualification. Function-directed proof expansion prints a
reference result's address as `&result` and its referent as `result`.

## Control flow and object lifetimes

An ordinary `if` can use a direct Boolean free-function or method call as its
whole condition. The artifact keeps this effectful call separate from pure
expressions. The shared scalar-call normalizer evaluates its bounded arguments
and captures its result once before branching; callee contracts preserve memory
authority and sibling frames. Supported inherited receivers and the existing
single nested, order-independent scalar argument profile also apply. Calls
propagate scalar-int32 exceptional outcomes and unwind active objects under the
existing lifetime restrictions. The conditional guarded-try shape remains
pure-only because its lowering moves the condition outside the catch.
Compositions such as `!call()`, `call() && other`,
comparisons of call results and integer-to-Boolean call conversions remain
unsupported. Reachable ordinary method/free-function definitions can come from explicitly
locked dependencies as well as the selected file. The selected function stays
in its configured logical source. Each reachable function owns one source:
parameters, statements, expressions, call sites and projected uses must stay
within it, while type-alias declarations may come from any locked declaration
source. Every reachable body outside a system header is exported, validated
and verified through its ordinary sidecar contract. The bounded nonthrowing constructor profile also
admits locked headers. Dependency-header destructors, constant definitions and
executable spans crossing source files remain unsupported.

For `if constexpr`, pinned Clang chooses the instantiated arm in constant
evaluation context. The artifact retains an ordinary constant Boolean `if`,
the selected arm, an empty discarded arm, and the original statement and
condition spans. The condition uses a distinct `compiler_constant` under a
Boolean conversion. Discarded code contributes no runtime calls, accesses,
or cleanup. A selected unsupported arm fails import. Ordinary `if` statements
continue to import both arms. Return validation checks the reachable arm of a
closed constant Boolean condition and both arms of an unknown condition.
Empty statements and successful nondependent `static_assert` declarations
contribute no runtime operations. Pinned Clang checks the assertions, and their
source remains in the locked import closure; dependent or failed assertions
are never discarded by this rule.

Click rejects dependent template patterns, packs, other non-type arguments,
qualified type arguments, non-scalar function-template arguments, nontrivial
class tag types and calls in unsupported expression positions.
Template substitution and constexpr
selection are trusted compiler operations under the locked input profile;
selected function implementations still require verified sidecar contracts.

The shared signed-64 reasoning rules also verify `x + z` and `x - z` across
the full signed range when a modular helper establishes `z == 0`. They retain
the equality's proof lineage, read only the queried operands' fact indexes,
and strip chains of zero additions through borrowed operands. Deterministic
regressions check unrelated fact populations and increasing expression depth;
the C `int64_returned_zero_identity` fixture covers the common kernel path.

Named standard-layout structs and classes may include private or protected
fields; Clang checks source access control, while sidecar views and ownership
provide memory authority. Reachable record and field declarations may originate
in explicitly locked project headers. Their spans retain that header's identity;
each function body and its field-use spans belong to that function's definition source.

Embedded mutable records with trivial destruction retain nominal child
identities and exact ABI sizes, offsets and alignment. Contracts can describe
nested fields using C's existing struct metadata, as the `nested-record` fixture
shows when an outer scalar update preserves fields in two separate child
objects. Declaration validation follows embedded-field reachability and rejects
by-value cycles without expanding shared layouts. Physical leaf layouts used
by contract preparation have a 65,536-leaf budget across the import. Nested
source field reads, writes and signed compound updates retain ordered
owner/field declaration paths from the root object. Validation and lowering
share an indexed resolver and exact accumulated byte offsets. Root constness
applies to the full path; ownership and views apply to the accessed leaf, with
separate sibling objects retaining separate authority. A const object's pointer
field may still reference mutable memory; pointee authority is checked separately.
Projection use spans belong to their enclosing function's source. Methods and helpers can
receive an embedded record by reference, and helpers can receive a signed-32
field by reference. These calls use the same checked field path and exact byte
address. The root's constness controls binding to mutable references, including
implicit method receivers; it cannot be discarded by projecting a mutable field.
Callee contracts require authority at the selected subobject or scalar leaf and
preserve sibling frames. Plain scalar locals, temporary objects, arbitrary record
pointers and inherited subobjects remain outside this reference-call slice.
Automatic embedded construction uses the constructor profile below.

The `local-aggregate` fixture declares one automatic object of that same record
kind directly in a function body. It must use direct braces with exactly one
initializer for every field in declaration order. The artifact binds those
expressions to Clang field identities, and direct lowering allocates the exact
Clang layout as kernel stack memory before applying typed field stores. Later
`object.field` reads use the same checked offsets as an existing object passed
by reference; trivial scope exit needs no destructor action.

The `constructor-local` fixture permits that one automatic object to use one
public, non-default `noexcept` constructor. The selected constructor may be
explicit, non-explicit, or conditionally explicit: Clang has already resolved
the direct invocation. Its member-initializer
list must initialize every field in declaration order; the constructor body
and its implicit call at the declaration are both lowered and verified through
the ordinary modular call rules. Embedded record fields with trivial destruction
can use their own resolved constructors in that same ordered initializer prefix.
Each child call uses its exact field address and native contract; it neither
resizes the parent allocation nor initializes siblings. Repeated initialization
outside the prefix, mismatched nominal constructor targets, base construction,
and nontrivial embedded destruction remain refused. Constructor proof entries
describe unwritten object footprints without fixing their containing allocation's
size. Ordinary, expanded and retained checks cover an automatic descriptor
with a pointer field and a nested uint64 extent while preserving backing memory.
A nested self-pointer regression also constructs a child at a nonzero parent
offset and reads through the pointer to that child's own field.

Constructor bodies may come from declared, locked header dependencies. Scalar
member initializers can call nonthrowing observers through their checked
read-only contracts; lowering captures the call result before storing the
field. Exception-enabled normal-only imports permit these local objects when
destruction is trivial. Throwing construction, header destructor bodies, and
nested calls in constructor arguments are unsupported.

An ordinary `void` function may use a bare `return;` to leave an
execution path early. The importer records it as a return edge and runs
the live locals' supported destructors before exiting.

The `terminal-destructor` fixture adds one public, non-virtual, non-deleted,
explicitly `noexcept` destructor with a nonempty supported body. The artifact
records its declaration identity on the record and records its implicit call
as cleanup on the function's single final return. Direct lowering first
captures the return expression in an internal scalar local, then calls the
checked destructor, then returns the captured value. The fixture proves that
the destructor restores caller memory while the result retains the value seen
before cleanup; missing and false destructor contracts are rejected.

Lifetime planning derives each destructor from the typed local and record
identity, independently of the artifact's cleanup lists. A scoped construction
stack supplies cleanup for returns, lexical fallthrough, and exceptional exits;
validation checks that exported lists match the live objects in reverse order.
An initializer's exceptional continuation never activates its destination.
Catch boundaries delimit unwinding, while returning captures the result before
destruction. This replaces arrangement-specific lowering and final-return-based
destructor discovery. Constructors remain nonthrowing in this profile; partial
construction, temporaries, copy/move, and wider exceptions remain unsupported.

The `early-return-destructor` fixture permits structured `if` statements after
one destructible object has been constructed directly in the function body.
Every return edge captures its result and then invokes that same checked
destructor. It verifies the original two-path `Restore` example: the early path
returns 7, the final path returns 9, and both restore the referenced integer to
its entry value. Returns before construction carry no cleanup for the future
object. The `construction_prefix` fixture also returns between two constructions;
each return destroys only its successfully constructed prefix.
The `examples/basic-cpp/` project also selects a modular caller starting with
41: either captured result is retained while the referenced cell is 41 after
the call.

Multiple top-level objects are supported when all require destruction and use
the supported constructor and destructor, within the local declaration budget.
The `reverse-destructor-order` fixture demonstrates two objects. Both objects
are activated individually after successful initialization. A return after both
constructions records the second object's
destructor before the first object's destructor, and lowering checks those
calls in that order. The fixture makes the ordering observable: the second
guard restores 7 before the first guard restores the caller's entry value.

The `nested-scope-destructor` fixture alternatively permits one explicit block
directly in a free-function body. Such a block may contain multiple directly
constructed destructible objects, within the declaration budget, and no other
block locals. The fixture demonstrates one object. A return from the block captures
its value before running the destructor, while normal fallthrough runs the
same checked cleanup before the next outer statement. The artifact retains
that lexical boundary as a `scope` statement; the outer return consequently
has no cleanup for the already-destroyed object.

Sibling blocks are supported within the cleanup-scope and declaration budgets
when their object lifetimes do not overlap. The `sibling-scope-destructors`
fixture demonstrates two such blocks. Each sibling carries its own return and
fallthrough cleanup, and the next block begins only after the preceding
destructor. The fixture deliberately reuses the source name `guard`; distinct
Clang declaration identities and the kernel's sequential local-lifetime rule
keep those objects separate.

The `overlapping-scope-destructors` fixture instead composes exactly one outer
destructible object with exactly one inner cleanup scope. A return from the
inner scope records the inner destructor before the outer destructor. Normal
fallthrough destroys only the inner object, and the final function return then
destroys the still-live outer object. The proof makes the order observable by
checking that both paths return the value restored by the inner guard while the
outer guard ultimately restores caller memory. Conditional construction,
deeper blocks, shadowing between the two live objects, a second inner scope,
and broader overlapping lifetimes remain rejected.

The `conditional-construction` fixture permits exactly one top-level `if` to
contain one cleanup scope in one otherwise-empty arm. The object's constructor
and destructor occur only on that arm: an early return destroys the object,
normal arm fallthrough destroys it before the outer continuation, and the
skipped arm plus final return carry no cleanup. The destructor contract has a
precondition established by construction, so verification would reject a
destructor synthesized on the path where no object exists. Objects in both
arms, combination with another aggregate or cleanup scope, and deeper
conditional construction remain rejected.

## Inheritance and virtual methods

A record may have one public, non-virtual base when it has no fields of its
own, remains standard-layout and trivially copyable/destructible, and preserves
the complete base's size and alignment at offset zero. The artifact stores an
explicit nominal `base` edge with its own layout and source span; inherited
fields are not copied into the derived declaration. The base must itself belong
to the locked, reachable record graph. The proof interface exposes its storage
under `base`, for example `state->left.base.fee`, retaining ordinary field
authority and sibling frames. Base chains use the bounded record-layout walk
and leaf-materialization budget. Forged edges, layouts and cycles are rejected.
Inherited field reads/writes and method calls, and implicit derived-to-base
record-reference arguments, use ordered paths that may mix fields and bases.
Each base projection records its derived owner, nominal base target and use
span in a distinct `base` wrapper; ordinary field projections retain their
existing encoding. Validation checks each declared edge and the final field or
callee identity, and lowering uses the accumulated byte offset. Constness
propagates from the complete root object across both kinds of edge. Clang still
checks source access control. Offline ordinary, expanded and retained proofs
cover base chains, mixed-width leaves, const/mutable calls and sibling frames;
recomputed artifacts reject wrong nominal targets even with equal layouts,
reordered/incomplete paths, forged spans and mutable binding through const roots.
Explicit casts, automatic derived objects and base constructor/destructor
execution remain unsupported. Multiple or virtual bases, empty bases, own
derived fields and tail-padding reuse remain outside this profile; polymorphic
classes have their own, below.

A virtual method's contract is its interface. A call through it, on a
reference or through `this`, is checked against the contract of the method
the receiver's static type names, whichever override the dynamic type
selects. Declare a pure virtual method's contract in an imported
`.interface.click` file, for example `int Shape::area(int scale) const { ... }`.
Each override inherits the interface of the method it overrides, as a Rust
trait implementation does
([Rust reference](../rust.md#trait-method-interfaces)): the interface's
`ensures` join its own in the contract proof of `Square::area`, and its
proof establishes them; an override that writes no `requires` takes the
interface's, and written ones must follow from the interface's, each clause
read exactly or decided as a bare comparison. The inherited clauses are read
with the override's own names for its parameters
(`mdtests/cpp_virtual_override_renames_its_parameters.md`). An override whose `requires` do not follow, or that the
sidecar does not state, is refused naming both methods:

<!-- verified-example: mdtests/cpp_virtual_method_interface.md -->
```click
import "interfaces/cpp_virtual_method.interface.click";
int Square::area(int scale) const {
    ensures result == scale + 1;
}
```

Without object state the interface reads nothing through `this` and holds
none of its resources, so an override whose contract needs its fields does
not refine it. A
reachable virtual method brings every method of the translation unit that
overrides it into the artifact, each checked, and refuses one outside the
selected and dependency sources; a call through a virtual
method reaches its overrides, so a call back through the interface from an
override is refused as recursion. Overrides in other translation units are
not seen, and are trusted to keep the interface, as any unverified code is.
A qualified call, `shape.Shape::area(scale)`, does not dispatch, and is
refused for a pure virtual method. A polymorphic class has at most one
public, non-virtual, polymorphic base at offset zero, whose whole layout its
own fields follow; its leading vtable pointer is named by no field and read
by no contract. A defaulted, implicit or empty destructor, virtual or not
and of any access, over fields with trivial destruction and a base of the
same kind, `virtual ~Shape() = default;`, only resets the vtable pointer and
runs no code a proof sees (`mdtests/cpp_polymorphic_virtual_destructor.md`).
A class may write its own destructor with a body, virtual or not, verified
against its contract as any destructor is, when its fields have trivial
destruction. A local's destructor is called directly, so its contract is the
class's own (`mdtests/cpp_polymorphic_destructor_runs_its_body.md`,
`mdtests/cpp_polymorphic_destructor_rejects_overclaim.md`). A base whose own
written destructor runs code is destroyed by the class's written destructor,
which may then have an empty body: after the body the importer calls the
base's destructor on the base subobject, as C++ destroys an object, and the
class's destructor contract owns the base's fields as `this->base.log` and
ensures what the base destructor ensures. A class over such a base that
writes no destructor of its own is refused
(`mdtests/cpp_polymorphic_base_destructor_runs_after.md`,
`mdtests/cpp_polymorphic_base_destructor_runs_after_rejects_overclaim.md`). It is reached by
reference or built in a local by its explicit constructor, `Square sq(3);`,
or by its implicit default constructor, `Stack<int> stack;`, when every field
has a constant default member initializer and its base, if any, has no
fields, base or constructor of its own: its fields are initialized from the
initializers, as for any record.
The compiler's setting of the vtable pointer is trusted; the constructor's
contract owns and establishes the object's fields. While the object
constructs its dynamic type changes, so such a constructor initializes its
members without reading `this` and has an empty body. Its base, if any, has
no base of its own, and is built first: by its own non-default constructor,
named first in the initializer list, `Square(int s) : Shape(7), side(s)`,
which the importer calls on the base subobject before the members, or, for a
base with no fields and no constructor, implicitly. The derived
constructor's contract owns the base's fields as `this->base.tag` and lends
them to the base's constructor
(`mdtests/cpp_polymorphic_base_construction.md`,
`mdtests/cpp_polymorphic_base_construction_rejects_overclaim.md`). Copies, objects returned by
value, covariant results and a pure
virtual method with a definition remain unsupported
(`mdtests/cpp_virtual_override_rejects_narrower_requires.md`,
`mdtests/cpp_virtual_override_keeps_the_inherited_guarantee.md`,
`mdtests/cpp_polymorphic_local_construction.md`,
`mdtests/cpp_polymorphic_local_construction_rejects_overclaim.md`,
`tests/cpp_import.rs::virtual_dispatch_refuses_construction_recursion_and_other_class_shapes`).

A polymorphic class's object may carry state, as a Rust trait's does
([Rust reference](../rust.md#trait-object-state)). A `class` block declares
model functions of the object. An interface file can provide that block
with the base method contracts. Each direct subclass defines the functions
on its own memory in the sidecar:

<!-- verified-example: mdtests/cpp_class_object_state.md -->
```click
import "interfaces/cpp_class_object_state.interface.click";
class Square : Shape {
    function size(this) -> int32 { this->side }
}
int Square::area(int scale) const {
}
```

The object is the sealed abstract resource `Shape::object`, with a field for
each function. A method of `Shape`, and a function's `Shape&` parameter,
hold it with no clause written and read `size(this)` or `size(shape)` as its
field. A `const` method or `const Shape&` keeps it, so an `ensures` reads it
as it was at entry; a mutable one may change it, which its `ensures` reads as
new and `old(size(this))` as at entry
(`mdtests/cpp_class_object_state_mutable.md`). A method of `Square` is stated on `Square`'s memory, `owns *this`, with
`size(this)` read as the definition; a `const` one only views it, `views
*this`, so a caller of it keeps every field of the object, not only the
definitions (`mdtests/cpp_class_const_method_keeps_fields.md`,
`mdtests/cpp_class_const_method_keeps_fields_rejects_overclaim.md`). An override of a `Shape` method
proves that method's clauses on its own memory in
the contract proof of `Square::area`. Click checks refinement against the
interface translated to `Square::area`'s concrete memory.

A call that binds a `Square` to a `Shape&` transfers its memory to the abstract
object before the call and restores the memory afterward. The binding reads
the class definitions as the object's fields. The release restores memory
with the definitions equal to those fields. Proofs can name the binding by
the written argument or receiver. For example, the first argument of
`total(sq)` is `call(total, 0).argument(0).binding`. Use `.entry` to select
the point before the binding and `.release` to select the matching region
after the call. These regions execute checked resource transitions. A caller
passing a `Square` therefore knows the object's `size` is its `side`, and
after lending it as a `Shape&` that its `side` is the object's new `size`
and nothing of the `side` it lent
(`mdtests/cpp_class_object_state_mutable_reference_returns_new_state.md`).
A binding to `const Shape&` views the memory and produces both the object and
a resource that keeps the memory lent until the release consumes both. Nothing
can change the memory meanwhile, so the caller keeps every field, and the same object
cannot also be handed over in that call as a mutable reference
(`mdtests/cpp_class_const_reference_keeps_fields.md`,
`mdtests/cpp_class_const_reference_lends_the_object.md`).

A polymorphic class template listed in `templates` carries object state
through a generic `class` block, as a Rust generic trait does
([Rust reference](../rust.md#trait-object-state)):

<!-- verified-example: mdtests/cpp_class_template_object_state.md -->
```click
import "interfaces/cpp_class_template_object_state.interface.click";
template<class T> class Wrap<T> : Holder<T> {
    function held(this) -> T { this->value }
}
template<class T> void Wrap<T>::put(T x) {
}
```

The object is the generic resource `Holder<T>::object`, and each instance
the import has, `Holder<int>`, holds it at its type arguments,
`Holder<int>::object`. A pure virtual method can be declared with
`template<class T>` in the interface file. Each instance uses the contract
at its types. `Wrap<T>`'s overrides are verified once, with `T`
abstract, against the inherited interface translated through their
definitions. An override that does not keep it is refused there
(`mdtests/cpp_class_template_object_state_rejects_overclaim.md`). Each
instance of `Wrap` the import has, such as `Wrap<int>`, uses the definitions
at its types. A generic block names its template at
its own parameters, and its base at them or at concrete types. Classes
deriving from a generic defining class, and dispatches through one, are
unsupported.
A class template instance behind a record pointer field, `Node<int>` for
`Node<T>* head`, is completed for its layout though no use in the translation
unit completed it.

A defining class whose object's state is not in its fields, a stack whose
items are in nodes on the heap, names the resource holding it in its
`class` block and defines the functions from that resource's fields:

<!-- verified-example: mdtests/cpp_generic_class_state_in_a_resource.md -->
```click
template<class T> class Stack<T> : Container<T> {
    resource state: nodes<T>(this->head);
    function items(this) -> List<T> { state.items }
}
```

Each override of an object class method holds `owns state:
nodes<T>(this->head)` beside its memory, read where the clause is, so `push`
leaves `state` at the new head. The class's other methods state what they
hold, as a Rust type's own methods do beside its `impl` block's: an override
may call one that consumes and produces the resource itself,
`consumes before: nodes<T>(this->head); produces after:
nodes<T>(this->head);`, handing it `state` and taking back the instance it
produces (`mdtests/cpp_class_resource_state_override_calls_a_helper.md`).
The issue's stack implements `Container<T>` so, its `put` and `take` calling
its own `push` and `pop` (`mdtests/cpp_generic_stack_is_a_container.md`).
The pack consumes the resource with the memory, and the unpack produces a
new instance holding the object's final state, which a caller that lent its
own, `owns state: nodes<int>(stack.head)`, holds under `state` at its exit.
A `const` pack consumes it too, and the `const` unpack returns it with the
definitions equal to the object's kept fields, at the arguments it had at
entry, `cell(old(object->slot))`: the caller's view of the memory they read
is the lent resource's, which the unpack consumes, and an argument read at
entry is read with the authority held at entry
(`mdtests/cpp_class_resource_state_lent_as_const.md`,
`mdtests/cpp_class_resource_state_lent_as_const_rejects_overclaim.md`). The resource is named in a
class block whose base is its object's class; a class deriving from a
defining class does not hold one. A definition that ignores the resource is
refused at the override
(`mdtests/cpp_generic_class_state_ignored_is_refused.md`). A method's proof
folds a new instance of the resource under its name only once the old one is
consumed: `push` unfolds `state`, folds the old list back as the new node's
tail, then folds `state`.

An object function may also be a field's machine value, `function size(this)
-> uint64 { this->count }`, and the interface may compare it as an `Integer`
with the resource's state, `requires to_integer(size(this)) ==
length(items(this));`, as a Rust trait's clauses do: each override's
interface check decides that clause by exact match, and its proof restores
it, `push` applying `integer::uint64_add_to_integer` to the incremented count.

A generic body may pass a value of its abstract type argument to a method of
the same template at the same argument, `assign(x)` from `Wrap<T>::put`, as
it was read, and a class template's written destructor is its record's own,
exported and verified once for every `T`, even where no local runs it
(`mdtests/cpp_class_template_override_calls_its_own_method.md`). A
function's proof names a parameter's object state as its clauses do,
`apply(rest_cons(x, old(items(container))))`
(`mdtests/cpp_class_object_state_named_in_a_proof.md`).

The stack's destructor deletes its remaining nodes, its contract naming what
it destroys, `template<class T> Stack<T>::~Stack() { owns *this; consumes
list: nodes<T>(this->head); }`. A local `Stack<int> stack;` built from its
default member initializers is passed as a `Container<int>&` after its
caller folds `state: nodes<int>(stack.head)`, which the pack consumes and the
unpack gives back; the destructor consumes it at the local's scope exit
(`local_round_trip` in `mdtests/cpp_generic_class_state_in_a_resource.md`).

A class may derive from a defining class, and override its methods, when
its own `class` block names that class as its base. It defines the object's
functions on its own memory, or inherits each it does not write, read
through its base part:

<!-- verified-example: mdtests/cpp_class_subclass_override_keeps_the_interface.md -->
```click
class BigSquare : Square {
    function size(this) -> int32 { this->base.side + this->extra }
}
int BigSquare::area(int scale) const {
}
```

Each of its overrides keeps the object class's interface read with its own
definitions, in the contract proof of `BigSquare::area`. Click checks
refinement against the object class's interface translated through those
definitions
(`mdtests/cpp_class_subclass_override_rejects_overclaim.md`). A reference to
a class another `class` block derives from, `const Square& square`, may
refer to an object of the derived class, so it holds the object class's
object as a `Shape&` does, and reads `size(square)` as its field; a contract
on it cannot read `square.side`. Where such a reference becomes a reference
to a base, nothing is packed. A call through it, or through `this`, to a
method that overrides one of the object class's methods uses that interface
on the object, whichever override runs. A proof names the call using
`call(Square::area, 0)`. Without a defining sidecar `class` block, the
virtual interface is the method's own contract
(`mdtests/cpp_virtual_call_through_a_derived_class_reference.md`). A qualified
call, `square.Square::area(scale)`, and a call on a complete object, a
local or by-value parameter, run the method named, against its own
contract. A binding uses the definitions of the class of the complete
object or reference it starts from. Passing a `BigSquare&` as a
`const Square&` uses the `BigSquare` definitions, and passing a complete
`Square` as one uses the `Square` definitions
(`mdtests/cpp_class_subclass_local_object_packs_itself.md`).

Limits:
- An override in a class without a defining `class` block is refused.
- A class deriving from a defining class may inherit a method the sidecar
  states on an ancestor's memory only where each function the object
  class's interface for it reads is defined alike, read through the base
  parts; otherwise it overrides the method. The inherited method runs on
  the ancestor's part of the object, as its proof read it, and is not
  verified again
  (`mdtests/cpp_class_subclass_inherits_a_method_it_keeps.md`,
  `mdtests/cpp_class_subclass_inherited_method_rejects_redefined_state.md`).
- A method of a class another derives from holds its memory, not the
  object, so its call through `this` to a method that may dispatch to an
  override is refused, naming what each holds; a qualified call runs the
  method named. A reference to such a class holds the object, so a call
  through it of a method stated on the class's memory, one that overrides
  none of the object class's, is refused the same way
  (`mdtests/cpp_class_subclass_override_call_through_this_is_refused.md`,
  `mdtests/cpp_class_subclass_memory_method_through_a_reference_is_refused.md`).
  Supporting these calls requires a checked conversion between the object
  resource and the class memory or dispatch resource the callee needs,
  with evidence that the conversion is valid for the receiver's dynamic type.
- A class whose own fields reuse its base's tail padding is refused by the
  layout profile.
- A call through the interface inside a larger expression is an expression
  observer, whose contract must be read-only, so the object's call is
  written as its own statement
  (`mdtests/cpp_class_object_state_override_keeps_the_interface.md`,
  `tests/cpp_import.rs::class_object_state_refuses_undefined_overrides_and_inherited_methods`).

For discarded-result copy assignment between live lvalues, a resolved
`operator=` from a system header or declared in another translation unit is
checked as a call. An `extern` contract can describe the destination's
updated logical state, the source's state, and the returned reference.

A C++ function taking a record by value can declare contract value parameters
with `let`. For example, `let count: uint64;` and
`requires value.count == count;` give the contract a name for the entry
count independently of later writes to the parameter. A caller can relate
its record's entry count to a resource field in a precondition and pass
the count with `step(shorten, { count: old(source.count) });`. The call
checks the equality on the copied record. The copy's storage is local
to the callee, and copying pointer fields grants no backing authority.

Discarded-result trivial copy assignment between live lvalues of the same
nominal record lowers to shared C aggregate field copies. Clang must resolve a
non-deleted, non-virtual trivial copy assignment; the record and embedded
records require trivial destruction and no base subobjects. Const sources and
nested record projections are supported. The destination requires write
authority and the source requires read authority for every scalar leaf. Checked
Clang layouts preserve native pointer and unsigned extent values; copying a
descriptor transfers no backing-storage authority. Self-assignment preserves
the fields. User-defined assignment bodies and move assignment remain refused.

Copy-initializing a local from a live lvalue, as in `auto copy = source;`,
can use a resolved trivial copy constructor declared in a system header.
The constructor call takes the destination's address and a reference to the
source. Its `extern` contract can establish the destination's logical state
independently of the object's fields. The pinned libc++ test
`libcxx_span_copy_initialization_uses_an_opaque_contract` checks this with a
logical pointer and count.

Other copy construction and moves, default or partial aggregate initialization, multiple
non-destructible aggregate locals, broader nested lifetime combinations,
general inheritance, bit-fields, nested record construction,
and same-named record layouts remain explicit errors.
Nested scalar locals outside a `while` body, references to scalar locals, shadowing,
broader address-taking, pointer locals, pointer arithmetic outside the supported
indexed native object-pointer slice, nonliteral null-pointer conversions, multiple
indirection, call results outside the supported initializer, return-call and direct Boolean
condition slices,
indirect calls, loops other than `while`,
external specifications other than the [standard-library
contracts](#c-standard-library), and broader C++ syntax also remain outside
this end-to-end subset.

## Calls into another translation unit

A selected or reachable function may call a project function that its
translation unit declares but does not define, such as one declared in a
header and defined in another `.cpp` of the project. The exporter records
that callee as `"external": true` with its kind, receiver, parameters, return
type and declaration span, and no body; its declaration's file is a
dependency like any other. The callee must be a `noexcept` free function,
static method or ordinary non-virtual method with external linkage that names
its parameters; a constructor, destructor or virtual method defined elsewhere
is refused, and so is a compiler builtin.

A sidecar that verifies the defining source too links the sources:
`verifying "client.cpp"; verifying "counter.cpp";` in
`examples/multifile-cpp`. Each
source is exported and lowered on its own, then the functions are joined by
name. A definition binds every other source's declaration of the function
whose interface matches it (parameter names may differ), so a call is checked
against the contract the sidecar proves of that body. The one-definition rule
is checked: two sources whose definitions of a function differ, whose
declarations of it differ, or whose layouts of a record differ are refused,
naming both sources. An inline function a shared header defines is the same
definition in every source that uses it.

A callee no linked source defines is checked against a contract the sidecar
states as an `extern` declaration, an assumption like any other external
contract; without one the call is refused, naming the callee
(`a_call_into_another_translation_unit_is_checked_against_a_contract` and
`linked_cpp_sources_refuse_an_unproved_callee_and_differing_definitions` in
`tests/cpp_import.rs`).

## C++ standard library

### The standard-library contract boundary

Clang parses the standard headers and resolves each call to a declaration.
Click selects a library contract using the resolved specialization and
overload, then checks the caller against that contract. Click assumes the
library contract and reports it as a standard-library assumption. The same
contract applies across standard-library implementations.

Each C++ standard-library interface follows
[library interfaces](../../concepts/library-interfaces.md): it describes
observable state and effects, such as a span's borrowed range, never the
library's private fields or method bodies.

### Current catalog and layout-backed accessors

The existing `std::span` and `std::array` interfaces still use layout-backed
state accessors, as described below. This is an implementation dependency, listed
among the [departures](../../concepts/library-interfaces.md#where-the-implementation-departs-from-this);
the contract boundary above is the target for replacing it.
When a caller uses these layouts from system headers, keep those headers
inside the C++ unit root and list them as dependencies. A project with a
separate sysroot can place it under that root and use its build's `--sysroot`
and `-isystem` arguments.

The pinned libc++ tests `libcxx_span_empty_checks_abstract_state` and
`libcxx_span_assignment_carries_abstract_state` exercise this boundary with
explicit `extern` contracts. The observers use state in a Click abstract
resource, and the assignment contract updates the destination's resource
with the source's pointer and count. A caller without the required state is
refused. The built-in span contracts still use the layout to establish
descriptor state for constructed and returned spans.

A function declared in a system header (one reached through `-isystem`, a
system include path, or `#pragma clang system_header`) is an axiom. The
exporter records its kind, receiver, parameters and return type, keyed by its
qualified name and canonical signature, and never exports its body. Click
prepares it as an opaque function, and each call is checked against a
contract:

- Click supplies contracts for the standard functions in its catalog, keyed on
  the standard name and signature. The sidecar is parsed with them appended; the
  catalog itself is never written into a sidecar by expansion.
- The catalog's contracts are Click text, written as a sidecar writes a
  class template's methods ([class templates verified once](#class-templates-verified-once)):
  `library/cpp/span.interface.click` states the dynamic-extent `std::span<T>` methods
  as `template<class T> unsigned long std::span<T>::size() const { ... }`
  and the static-extent ones as `template<class T, std::size_t N>
  unsigned long std::span<T, N>::size() const { ensures result == N; }`.
  The dynamic pointer/count constructor is also a library interface,
  `template<class T> std::span<T>::span<T *>(T* first, unsigned long count)`.
  Its Click contract has no exceptional outcome, including on standard
  libraries that omit `noexcept` on this overload. It consumes unwritten
  descriptor storage, produces it initialized and
  establishes the data pointer and count, without granting backing authority.
  Static-extent constructors and iterator-pair overloads are outside that model.
  `library/cpp/array.interface.click` states `std::array<T, N>`, whose element
  accessors are each a mutable and a `const` overload written as two
  template methods, `T& std::array<T, N>::front()` and `const T&
  std::array<T, N>::front() const`.
  The importer keeps only a name table
  (`src/languages/cpp/standard_library.rs`): which qualified names and
  signatures are instances of which library method, at which element types
  and extents. The table maps `std::span<int, 4>::size` to
  `std::span<T, N>::size` and `std::span<int>::size` to `std::span<T>::size`;
  it maps no static extent that is `std::dynamic_extent` or whose byte size
  overflows a `uint64`, and no `std::array` of `const` elements, so such a
  call is refused.
  Each called instance is written out from its template, and a library
  template no call instantiates is dropped. A sidecar does not restate a
  library interface: an `extern` for `std::span<int>::size` is refused, naming
  the library. `library/cpp/as_writable_bytes.interface.click` states the function
  template `std::as_writable_bytes<T, N>`, named in its own segment by its
  element and extent as Clang names the instance,
  `std::as_writable_bytes<int, 18446744073709551615>`; the table maps it
  at `std::span<int>` only. A user's function template outside a class is
  written out the same way, at the arguments its instance's segment names.
- A call to a standard function with no catalog contract is refused, naming
  the function. A sidecar may state its own `extern` contract instead, which is
  an assumption like any other external contract. Its head matches the C++
  declaration's parameter types in order and provides names for the contract.
  For example, `extern int* ministd::identity(int* p)` names its parameter
  `p`, and `extern int ministd::Box::get() const` has an implicit `this`
  (`tests/cpp_import.rs`, `axiomatic_*`).
- Click accepts a standard function when its declaration is `noexcept`
  or a matching Click catalog contract establishes that it cannot throw.
  One returning a record by value constructs it in the caller's destination.

A sidecar writes a standard type as C++ does,
`int32 probe(std::span<int>& s)`, `uint64 probe(std::span<const unsigned char, 32>& s)`
or `std::array<int, 4>& a`.
Contracts state a standard type's state through model accessors, never
through a library's private fields. `std_span_data(s)` and `std_span_size(s)`
name the data pointer and size of a `std::span`, the view of
`[data, data + size)`, and `std_array_data(a)` names the elements a
`std::array` holds. The parser rewrites an accessor into the one field path
of the library that was parsed (libstdc++'s `_M_ptr`,
`_M_extent._M_extent_value` and `_M_elems`, or libc++'s `__data_`, `__size_`
and `__elems_`), and checks it like a written field access; an argument of
another type is refused there. A layout that matches neither library, or
matches both, binds no accessor, so an accessor is never misbound. A libc++
program verifies with the same proofs as a libstdc++ one
(`tests/libcxx_span.rs`, against the pinned closure in
`tests/fixtures/libcxx-span`). An accessor works wherever a field
does, as in `owns std_span_data(s);`. Diagnostics and expanded proofs print the
accessor for its field path, so an expanded proof names no private field
either.

A contract that views a span's backing range reads the descriptor to name
that range. For a borrowed dynamic span, grant `views std_span_data(s);`
and `views std_span_size(s);` before the backing-range clause.

A refused catalog precondition reached after execution also names reads by
these accessors. Historical reads keep their `at(...)` qualification, for
example `at(<state A>, std_span_size(s))`, rather than a carrier-cell index.

The `std::span<T>` entries are generic over the element type `T`, which may
be `int`, `unsigned int`, `unsigned char` or `std::byte`, each possibly
`const`; a `std::span<const T>` holds a `const T*`, and its element accessors
return `const` references. They cover a
dynamic-extent span's `size`, `size_bytes`, `data`, `front`, `back`,
`operator[]`, `first`, `last` and `subspan(offset, count)`:

A dynamic-extent `subspan` retains the catalog's implication-shaped count
precondition. Before recovering its returned view, the implicit closer proves
any pending call requirement at the caller's pre-state, including a count
implication with a false antecedent. Expansion retains that proof as an
explicit step requirement; recovery still refuses unproved requirements.

| Member | Requires | Ensures |
| --- | --- | --- |
| `size()` | | `result == std_span_size(s)` |
| `size_bytes()` | | `result == std_span_size(s) * sizeof(T)` |
| `data()` | | `result == std_span_data(s)` |
| `front()`, `back()` | `1 <= size` | the first or last element's address |
| `operator[]`, index `i` | `i < size` | `&result == std_span_data(s) + i` |
| `first(n)` | `n <= size` | data unchanged, size `n` |
| `last(n)` | `n <= size` | data `+ (size - n)`, size `n` |
| `subspan(o, n)` | `o <= size`; `n != std::dynamic_extent implies n <= size - o` | data `+ o`; size `n`, or `size - o` for `std::dynamic_extent` |

An element type outside that list matches no entry, so its calls are refused
by name. Element accessors (`front`, `back`, `operator[]`) return native
element references. A caller can bind one and use it for reads or, for a
mutable reference, writes. A caller can also read it as a direct scalar
initializer or return value, or read it inside an expression such as
`return s[0] == 67;` using the read-only observer contract. A read on the
right of `&&` runs only when the left operand is true.
A defaulted argument is imported as the constant Clang evaluates for it, so
`subspan(1)` passes `std::dynamic_extent` as its count and verifies as the
subview to the end.

A static-extent `std::span<T, N>` keeps its extent in its type. libstdc++'s
extent member is `[[no_unique_address]]` and empty, so the importer leaves it
out and the record holds only the data pointer; any such stateless member of
an empty, trivially copyable class is left out the same way. Its library
methods state the size as the extent, which an instance writes as a literal,
`4u64`: `size()` is `N`, `size_bytes()` is
`N * sizeof(T)`, and `front`, `back` and `operator[]` require an index below
`N`. `first`, `last` and `subspan` take a runtime count and return
dynamic-extent spans.

`std::array<T, N>` holds its elements in an inline array field, which the
record profile admits for native element types. Its `size()` is `N`; `data()`
is `&std_array_data(a)[0]`; and `front`, `back` and `operator[]`, in their
const and mutable overloads, require an index below `N` and return
`&std_array_data(a)[i]`. A read can name just the selected element with
`views std_array_data(a)[1];`, and a write requires
`owns std_array_data(a)[1];`. Owning a neighboring element or viewing the
written element does not authorize the write. Resource clauses also accept
the imported field name, such as `views a._M_elems[1];`, on a record
reference. Expansion retains the field and its subscripts, and a failed
resource-clause evaluation names that place.

The library also states dynamic-extent
`std::as_writable_bytes(std::span<int>)` and
`std::as_writable_bytes(std::span<unsigned int>)`. Both return a byte view of the
same storage: its data is `std_span_data(input) as (uint8 *)` and its native uint64
length is `std_span_size(input) * 4u64` on the pinned ABI. The conversion copies no backing bytes, requires no
backing ownership, and establishes no backing initialization or write permission.
The integer-to-byte pointer cast preserves allocation identity and lifetime.
Both const-reference and by-value callers have ordinary, expanded and retained
proof coverage for the pointer and length relations. The by-value proof preserves
the result pointer relation when private parameter storage is retired.
Element accessors require an index inside the view,
as the standard does, and form an address without reading it. Bitcoin Core's
unchanged `SpanPopBack` verifies against these contracts
(`tests/bitcoin_core_money_range.rs`). Proofs assume a C++ standard library
that implements Click's contracts.

## Library assertions

C++ imports may explicitly assume a narrow external library assertion contract
with the optional `library_assertions` field of a unit source. For example (replace the
hash with the SHA-256 of the actual header bytes):

```json
"library_assertions": [{
  "kind": "checked_boolean_statement",
  "function": "library::check",
  "header": "gate.h",
  "sha256": "<64 lowercase hexadecimal digits>"
}]
```

The header must be in the explicit `dependencies` inventory and the locked
preprocessor closure. Entries have unique, sorted qualified function names;
the inventory is limited to 64. Header hashes are checked during refresh and
offline loading. The resolved callee declaration, and its definition when
present, must belong to that header. Definitions in the selected logical
source still require ordinary verified contracts, including recursive calls.
The unit description, artifact, compiler command, and input closure are part of the import identity. A changed pin requires an
explicit edit of the project file and a lock refresh.

This is an **assumed library contract**, not verification of its implementation.
It states that, when its Boolean argument is true, the call returns normally with defined behavior
without changing caller-visible memory. Each admitted call evaluates that
argument and generates an obligation to prove it true. It neither adds an
unproved condition to the proof context nor admits the library's false-input,
abort, or exception behavior. The diagnostic names the contract and header
hash; normal cleanup still runs. A function merely named `Assume` retains
ordinary call semantics without a matching explicit contract.

The `checked_boolean_statement` kind accepts a direct standalone discarded-result
call to a free, non-template, non-variadic function with one Boolean value
parameter and a void or Boolean value return type. Its argument may compare
supported scalar values and nonvolatile data fields, and combine those conditions
with `&&`. Field reads are evaluated with ordinary memory authority and
initialized-value obligations; the library contract does not grant access to
them. Mutation, calls, general pointer dereferences, and partial arithmetic are
refused. This kind does not admit metadata, references, or templates.

The separate `checked_boolean_statement_with_consteval_metadata` kind adds
resolved templates using the existing Boolean/scalar template-argument profile,
a Boolean rvalue-reference parameter, and a discarded Boolean rvalue-reference
return. A reference condition must bind a Boolean prvalue, rather than a caller
lvalue or cast-to-reference expression. The same checked-condition proof obligation
applies, including memory authority for evaluated field reads. The assumed library behavior must hold for every admitted specialization
and metadata value; metadata contents are not proved or used to establish the
condition.

Up to eight further arguments may be direct, forced `consteval` call results of
the exact parameter type. Integer metadata binds by value or const reference.
Record metadata binds only by const reference and must have a trivial destructor.
No runtime conversion, record value parameter, nontrivial temporary cleanup, or
use of the library return is admitted. A `constexpr` function being eligible for
constant evaluation is insufficient: its runtime execution may have effects.
Forced compile-time evaluation and harmless materialization are compiler
semantics under the locked profile, not an assumption that arbitrary metadata
functions are pure at runtime.

The artifact retains the resolved specialization and each metadata factory's
qualified name and canonical declaration file. Offline validation checks the
contract kind, bounded metadata inventory, and declaration-file membership in
the locked preprocessor closure.

The separate `checked_boolean_statement_with_literal_metadata` kind adds a
single, independently pinned `literal_constructor` contract, for example:

```json
{
  "kind": "checked_boolean_statement_with_literal_metadata",
  "function": "library::check",
  "header": "gate.h",
  "sha256": "<SHA-256 of gate.h>",
  "literal_constructor": {
    "function": "library::Text::Text",
    "header": "text.h",
    "sha256": "<SHA-256 of text.h>"
  }
}
```

Both headers must be explicit dependencies and belong to the locked preprocessor
closure. The constructor contract separately assumes that construction from an
admitted literal returns normally with defined behavior and no caller-visible
memory effects. Its implementation is not verified. The qualified constructor
family names the class and constructor, without template arguments; the assumption
covers every admitted specialization, whose resolved record type remains in the
artifact. Selected-source constructor definitions cannot use this boundary.

Each runtime metadata construction must initialize the exact record parameter
type from one direct narrow string literal, via a single `const char*` parameter.
The literal is limited to 4,096 ASCII bytes without embedded NULs; its compiler
provided terminating NUL and static lifetime remain available during the call.
Runtime pointers, conversions, default arguments, additional constructor
arguments, and argument effects are rejected. A record binds by value or const
reference, requires trivial destruction, and by-value parameters additionally
require a trivial copy constructor. C++20 direct initialization from a prvalue
constructs the parameter without executing a user-defined copy or move. The
exporter checks the actual constructor and harmless materialization; it does not
treat a runtime `constexpr` constructor as a forced compile-time operation.

The artifact distinguishes `consteval` and `literal` metadata and retains the
literal bytes, resolved record type, binding, constructor pin, and canonical
declaration file. Offline validation binds that file to the exact pinned
constructor dependency as well as the preprocessor closure. Proof diagnostics
expose both the assertion and constructor assumptions. Metadata supplies no
proof facts; all calls still require the same proven Boolean condition.

## Statement attributes

C++ statement attributes `[[likely]]` and `[[unlikely]]` affect optimization
weights only and preserve the checked branch or statement behavior. The exporter
unwraps those attributes before lowering the original statement or branch body;
other statement attributes, including `[[clang::musttail]]`, are rejected.
The unevaluated `__builtin_assume` continues to require a total scalar condition
without memory reads. Evaluated, explicitly pinned library assertions use the
separate field-reading boundary described above.
