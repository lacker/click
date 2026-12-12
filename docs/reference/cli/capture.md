# `click capture`

Use `click capture` to prepare C, C++, or Rust sources for verification
with the toolchain configured in `click.project.json`. Plain C projects
using Click's built-in preprocessor need no capture. See
[language coverage](../coverage.md) for the supported subsets.

```text
usage: click capture [<project-dir> | <source>... | <sidecar.click>]
```

With no path, or a directory or `click.project.json`, the command captures
all units in the nearest project. A source path selects its configured
compilation. A sidecar selects the configured compilations named by its
`verifying` declarations, whose paths are relative to the sidecar. Proofs
can sit beside sources or in a separate tree under the project.

The manifest is `.click/captures/manifest.json`. Captures live beside it,
grouped by unit, with their source paths preserved.

Ordinary `click verify` refreshes the missing or stale captures it needs.
Use `click capture` to force a fresh capture or to produce files for later
compiler-free verification with `click verify --locked`.

## Interface boundary

Verification runs against interfaces that Click defines; it needs no compiler,
system headers, or frontend toolchain.

- **Standard library interfaces live in Click.** A header such as
  `<pthread.h>`, `<stdatomic.h>`, `<limits.h>`, `<string.h>`, or `<stdlib.h>`
  describes a library the program calls. Click supplies its own declarations
  and a specification of each call; see the
  [C system headers](../language/c.md#system-headers). Proofs assume a C
  library that implements Click's interfaces as specified. Click does not
  import or verify a platform's library headers or bodies to supply an
  interface. A compiler import searches the same headers; see
  [Click's system headers](#clicks-system-headers).
- **Compiler import is for the program's own code.** Use it when the build
  selects that code: its `-I` and `-D` flags, or headers that carry code
  under verification, such as Linux's own headers with their structs, inline
  helpers, macros, and `CONFIG_*` selection. Calls that code makes to
  anything outside it still use Click-side contracts.
- **A language frontend is a separate case.** Click uses the pinned
  Clang 19 exporter for C++ and Charon for Rust. They run when Click
  captures source. Verification reuses current captures offline.
- **The C++ standard library is axiomatic.** It is mostly header code that
  Clang must parse to type-check a program, so the real headers are parsed,
  but none of their code is trusted or verified: a call into a system header
  is checked against Click's contract for it. See
  [the C++ standard library](../language/cpp.md#c-standard-library).
- **The default workflow needs none of it.** `click verify` on plain C needs
  no compiler or system headers.

## Project units

A project's root `click.project.json` can declare C compiler-import units, C++
units and Rust crate units. The
project file is found from a sidecar as the nearest ancestor directory that
contains one, so sidecars may live in any subdirectory beneath it; their Click
imports stay inside the project ([imports](../../concepts/sidecars.md#local-specification-imports)).
The units' sources need not: a unit names
a source root, which may be the project directory or any external tree the user
manages (a git submodule, a sibling checkout, copied files), and Click's own
description of how its sources are built. Click reads the tree in place,
requires no layout or file names in it, and never writes into it.

```json
{
  "target": "x86_64-unknown-linux-gnu",
  "units": {
    "label": {
      "language": "c",
      "root": "../vendor/label-1.0",
      "compiler": "/usr/bin/gcc",
      "env": {"PATH": "/usr/bin:/bin", "LC_ALL": "C"},
      "args": ["-Isrc/include", "-DLABEL_CAPACITY=32"],
      "sources": {
        "src/label_fit.c": {},
        "src/label_copy.c": {"args": ["-DCOPY_CHECKS=1"]}
      }
    }
  }
}
```

- A unit name is 1 to 64 ASCII letters, digits, `_` or `-`. `"language"` is
  `"c"`, `"c++"` or `"rust"`.
- `root` is relative to the project directory and defaults to `.`. It is the
  compiler's working directory, so `-I` paths and source keys are relative to
  it. Source keys are relative paths inside the root, without `..`.
- `compiler` is required, relative to the project directory or absolute. Plain
  C that Click preprocesses itself needs no unit.
- `env` holds the only variables the compiler runs with; every other
  variable is cleared. `option_profile` names an
  [option profile](#option-profile-linux-68-x86_64-kbuild) that admits more
  than the preprocessor flags, and a source's `projection` selects the
  [dependency-closure projection](#dependency-closure-projection).
- Unit `args` precede each source's own `args`; together they are validated
  as [Validation and supported profile](#validation-and-supported-profile)
  describes.
- The project's top-level `target` and `mode` select the C target for
  every C unit: `x86_64-unknown-linux-gnu`, the only target, in the
  `userspace` (default) or `kernel` mode; see
  [Selecting a target](../language/c.md#selecting-a-target). A unit that still names its variables `environment` is refused with the
  new name, `env`. A retired single-name target such as `x86_64-linux-kernel` is
  refused with its replacement.
- The project's top-level `optimization` is the one optimization level every
  C unit is prepared and verified for: `-O2` (default) or `-O0`. Click's
  checks cover what GCC's optimizer assumes at `-O2`, so a claim holds for
  the optimized build; see
  [Optimization level](#optimization-level). A unit argument that names
  another level, or defines `__OPTIMIZE__`, is refused.

A Rust unit is one crate or one single-file program; it takes no `compiler`,
`env`, `option_profile` or `args`, and `sources` lists exactly one
source with no arguments. Without a `crate` object the source is a lone Rust
2024 file read from its own directory, as `examples/basic-rust` does. With
one, the source is the crate root and `crate` gives the crate description (see
the [Rust reference](../rust.md#locked-crates-and-qualified-declarations)):

```json
"adler2": {
  "language": "rust",
  "root": "../vendor/adler2-2.0.1",
  "crate": {"name": "adler2", "edition": "2021", "features": ["std"],
            "roots": ["adler2::adler32_slice", "adler2::Adler32::from_checksum"],
            "files": ["src/lib.rs", "src/algo.rs"]},
  "sources": {"src/lib.rs": {}}
}
```

`roots` lists every entry point the project's sidecars verify; one extraction
serves every sidecar that verifies the crate root, and such a sidecar verifies
no other source. `click capture` runs the pinned Charon named by the
`CLICK_CHARON` environment variable, writes `.click/captures/<unit>/<crate root>.ullbc`,
and records each crate file's digest so that a changed file is refused by name.
Verification needs neither Charon nor `CLICK_CHARON`.

The Rust compiler still checks the crate. Click lowers the configured roots
and their reachable dependencies. An unsupported body in an unrelated
same-file function can stay outside this slice. A call to that function
brings its body into the slice and reports the unsupported construct at
its source location, as checked by
`charon_function_root_checks_an_unsupported_sibling_only_when_called` in
`tests/rust_import.rs`.

A C++ unit specifies its Clang `args` and optional `exceptions` and `rtti`
flags (both default to `false`). Click creates the compilation database for
[C++20 on `x86_64-unknown-linux-gnu`](#preliminary-c-semantic-artifact).
Omit `compiler`, `env` and `option_profile`.

Each source lists the `functions` to verify. For a header, set
`translation_unit` to the including file. It defaults to the source itself.
A source can also set `args`, `dependencies`,
[`library_assertions`](../language/cpp.md#library-assertions) and
[`exception_behavior`](../language/cpp.md#exceptions-and-rtti).
List [class templates](../language/cpp.md#class-templates-verified-once)
with their parameters, as in `"templates": ["Stack<T>"]`.

```json
"basic": {
  "language": "c++",
  "root": "../vendor/basic",
  "args": ["-ffreestanding", "-nostdinc", "-nostdinc++", "-funsigned-char"],
  "sources": {"src/pair.cpp": {"functions": ["increment", "add_two"]}}
}
```

### C++ exporter identity

Before its first export, `click capture` runs the exporter with
`--identity`. The exporter answers with its own version, the artifact schema
it emits and its Clang version. Click compares that line with the pinned front
end in `src/languages/cpp/frontend-profile.json`, the one definition the
exporter build also reads, and refuses any other exporter with
`C++ exporter version mismatch; expected click-cpp-exporter …`. An exporter
that does not answer `--identity`, such as one built before this check, is
refused with an instruction to rebuild it.

The lock records the pinned front end, not the build that ran: its front-end
`identity` is the SHA-256 of the pinned profile, and each artifact's
`frontend_version` is the pinned `clang version 19.1.7`, however that Clang
was packaged. Every exporter that passes the handshake therefore writes the
same lock and artifacts for the same inputs, on any machine.

### C++ unit arguments

Click sets the standard, target, exception and RTTI modes, the project's
[optimization level](#optimization-level), and at an optimizing level
`-fno-strict-aliasing`, as for C. A unit's or source's `args` may not name
them, except that, as for C, they may repeat the project's level. Each other argument must be one of these, and any other is refused with
its position and text:

| Arguments | Class | Reason |
| --- | --- | --- |
| `-D`, `-U`, `-I`, `-iquote`, `-isystem`, `-include` (joined or separate value), `--sysroot`, `-nostdinc`, `-nostdinc++` | Preprocessor input | Inventoried by the lock like every file the exporter reads. A `-D` or `-U` of `__OPTIMIZE__` is refused: the level sets it. |
| `-funsigned-char`, `-fsigned-char` | Checked semantic setting | The exporter records each type's signedness as Clang resolves it. |
| `-ffreestanding` | Checked semantic setting | Removes Clang's knowledge of hosted library functions; a call still needs a declaration the exporter accepts. |
| `-g`, `-W…` (not `-Wa,`, `-Wl,`, `-Wp,`), `-w`, `-fmacro-prefix-map=…` | Diagnostics or debug information | No effect on the semantics. |
| `-fstack-protector`, `-fstack-protector-strong`, `-fstack-protector-all`, `-fstack-clash-protection`, `-fcf-protection`, `-fcf-protection=full` | Hardening code generation | Adds checks that abort only where the program already has undefined behavior, which Click refuses to prove. |

`-D_FORTIFY_SOURCE` is an ordinary define: glibc's fortified wrappers live in
system headers, and the program reaches library functions only through the
axiomatic boundary of the [C++ standard library](../language/cpp.md#c-standard-library).

`click capture` runs the pinned exporter: the one `CLICK_CPP_EXPORTER`
names, else the one installed for this Click version by
[`click add cpp`](versions.md#click-version-add)
([`CLICK_CPP_EXPORTER`](environment.md#click_cpp_exporter)). It supplies its pinned Clang's resource directory (the builtin headers such
as `<stddef.h>`; an installed exporter's `clang-resource/` beside it) to a command that names none, so `args` never states a
machine-specific `-resource-dir`. It exports every listed function of a
source into one artifact,
`.click/captures/<unit>/<source>.click-cpp.json`; a sidecar that verifies the source
sees all of them. A sidecar may verify several sources of one C++ unit, which
are linked ([calls into another translation unit](../language/cpp.md#calls-into-another-translation-unit)),
but no source of another unit. Preprocessor inputs under the
unit root or the project directory are rechecked relative to those roots;
inputs outside them, such as system, sysroot and Clang resource headers, are
pinned by the digest the lock records and are not read when loading, so the
lock verifies on another machine and after the checkout moves. The lock and
the artifact name the unit root, the project directory and the pinned Clang's
resource directory by the labels `$unit`, `$project` and `$clang-resource`,
never by the preparing checkout's path, and the import identity covers the
labelled form: preparing the project again from another checkout writes the
same lock and artifacts (`cpp_project_locks_are_portable` in
`tests/cpp_import.rs`).

A sidecar selects a unit source with an ordinary `verifying` path, relative to
the sidecar, that resolves to a file the unit lists; for example a sidecar in
`proofs/checks/` above writes `verifying "../../vendor/label-1.0/src/label_fit.c";`.
Either every `verifying` source of a sidecar is a unit source or none is. A
sidecar's own `<sidecar>.import.json`, the configuration of earlier releases,
is refused with a diagnostic naming its replacement: declare its sources as a
unit, remove the config and its lock, and run `click capture`.

The project manifest has one entry per captured unit. For C, the
captures live at `.click/captures/<unit>/<source>.i`. Keep the manifest
and output together to verify without the toolchain. Every language's entry has one shape:

```json
{
  "envelope": 1,
  "unit": "<SHA-256 of the unit's description>",
  "frontend": {"name": "gcc", "identity": "<SHA-256 pinning the front end>"},
  "sources": {
    "src/label.c": {
      "inputs": {"src/label.c": "<SHA-256>", "$unit/include/label.h": "<SHA-256>"},
      "artifact": {"path": ".click/captures/main/src/label.c.i", "sha256": "<SHA-256>", "bytes": 1234},
      "identity": "<SHA-256>"
    }
  },
  "c": {"target": "x86_64-unknown-linux-gnu", "...": "..."}
}
```

`sources` is keyed by logical source. `inputs` are the digests of the files the
source was prepared from, `artifact` the prepared output, and the one section
named for the unit's language (`c`, `c++` or `rust`) holds what only that
language records. A source's `identity` is the SHA-256 of all of it: the
envelope schema, the language, the unit digest, the front end, the source's
inputs and artifact, and the whole language section, so a change to any
recorded field changes it. It is the import identity proofs and caches key on.
An entry without `envelope`, written by an earlier release, is refused with
``run `click capture` to prepare it again``. Editing the description or
the project target refuses the lock until it is prepared again.
Loading rechecks the unit's sources and every header the compiler opened under
the project directory or the unit root, so the lock still loads after the whole
checkout moves, and a changed input is refused with the file named. The lock
names those roots `$project` and `$unit` rather than by the preparing
checkout's path, and its front-end and source identities cover that form, so
preparing the project at another path writes the same lock
(`compiler_import_project_locks_are_portable` in `tests/compiler_import.rs`).
The selected compiler and its backend are named by path and pinned by digest.

## The prepared state

Verification loads a unit's recorded artifacts without executing or locating
its compiler or front end. The artifacts and lock move with the project: loading
checks their hashes, the artifact bytes and size, the target, the recorded
toolchain and front-end identity, and each source's import identity. System
headers used during preparation are identified in the lock but need not be
installed on the verification host. A C unit's sources and project-local
headers are rechecked in the unit root, so a changed one is refused by name.

This verifies the **prepared state**. A change to the C source or an opened
project-local header is rejected during loading. A change to external headers,
or the appearance of a previously absent header selected by `__has_include`,
does not silently change that state; run `click capture` in the selected
toolchain environment to prepare a new one. The lock is a consistency record,
so publication and origin of a native platform artifact still need a
trusted preparation process.

Lock creation is source preparation, not proof verification. The C parser can
still reject an unsupported construct when a proof tool loads the prepared
translation unit. No C declarations, function bodies, storage, attributes, or
assembly are silently deleted to make an import pass.

## Preliminary C++ semantic artifact

Each source selects definitions from a single logical file, either a `.cpp`
translation unit or a configured `.h` file it includes. All lowered declarations
and spans must come from that file. List external declaration dependencies
relative to the unit root, which can include both the project and its sysroot.

Click synthesizes a compilation database for the pinned Clang 19.1.7 exporter.
The baseline is C++20 on `x86_64-unknown-linux-gnu` with exceptions and RTTI
disabled. The configured driver, target, exception and RTTI settings must match
the observed profile. Missing or ambiguous entries fail capture.

The capture records the database bytes, parsed command, working directory,
source, declared dependencies, exporter, semantic profile, configuration
and artifact identities. It tracks the accessed path, resolved target and
content hash of every file Clang opens, including project, sysroot and
resource headers outside the unit root. A selected header is hashed separately
from its translation unit. Refresh repeats export with a bounded inventory.
Response files, precompiled headers, modules, VFS overlays and arbitrary Clang
pass-through options are refused because they can hide inputs.

Offline loading validates the recorded project inputs and typed artifact
without Clang. Changes to tracked local files, their symlink targets or the
command invalidate the capture, even if the AST stays the same. Refresh captures made with
an incompatible artifact schema using `click capture`.

See [supported C++](../language/cpp.md) for source selection, contracts,
[exception behavior](../language/cpp.md#exceptions-and-rtti),
[linked translation units](../language/cpp.md#calls-into-another-translation-unit)
and [library assertions](../language/cpp.md#library-assertions).

## Validation and supported profile

C capture controls the preprocessor arguments and environment and refuses
inputs that change during preparation. See [the prepared state](#the-prepared-state)
for validation and refresh rules.

Compiler-backed C imports accept the target `x86_64-unknown-linux-gnu` in two
modes. A C unit is prepared for the project's `target` and
`mode`, which a sidecar's `target` and `mode` directives must
match; without them the project uses the default mode, `userspace`. A
capture records both, so changing either triggers a refresh.
Prepared imports retain their target through verification and expansion.

| Mode | Fixed compiler profile |
| --- | --- |
| `kernel` | GCC, `-x c`, `-std=gnu11`, `-m64`, `-funsigned-char`, `-nostdinc`, and the optimization level. |
| `userspace` | GCC, `-x c`, `-std=c11`, `-m64`, `-fsigned-char`, `-nostdinc`, `-pthread`, `-D_POSIX_C_SOURCE=200809L`, and the optimization level. |

Every source is also prepared at the project's optimization level, which the
lock records with the target and mode.

### Optimization level

A project names one optimization level, `-O2` by default, and every C unit
is preprocessed with it, and every C++ unit exported at it, so `__OPTIMIZE__`
and the headers that test it read as the optimized build sees them. A unit's arguments may repeat the level but
not name another. At `-O2`, GCC assumes the program never overflows signed
arithmetic, never dereferences null, never accesses an object through an
incompatible type, and keeps the promises of the attributes it trusts. Click
proves the first two, checks the third
([undefined behavior](../language/c.md#undefined-behavior)), and refuses the
attributes ([Optimizer promises](#optimizer-promises)); C++ follows the same
policy ([C++ unit arguments](#c-unit-arguments)), so a verified claim
holds for the `-O2` build without `-fno-strict-overflow` or
`-fno-delete-null-pointer-checks`. An optimizing level still adds
`-fno-strict-aliasing`, because the check does not see the effective types a
callee or `memcpy` gives heap cells (`design/effective-types.md`). `"optimization": "-O0"` prepares the units
unoptimized and accepts the promise attributes, which GCC does not act on at
`-O0`.

The user-space profile checks C11, POSIX and pthread feature macros as well as
the LP64, eight-bit-byte, signed-char ABI: the probe requires that `__CHAR_UNSIGNED__` is not defined. It does not define `__KERNEL__`.
Configuration cannot override its fixed standard or profile macros. Target and
invocation identities distinguish locks even when the emitted C is identical.
Selecting this profile grants no pthread contract or concurrency semantics.

Both profiles disable ambient system include search with `-nostdinc`, so the
compiler never reads the host's C library headers. Supply the program's own
header roots with ordered `-iquote`, `-I`, or `-isystem` arguments; those
roots and opened headers participate in the preparation inventory and lock
identity. A standard library interface is not such a root, per the
[interface boundary](#interface-boundary): `#include <string.h>` finds
[Click's system headers](#clicks-system-headers), which the import adds after
every configured directory. Lock preparation may succeed while Click's C
parser still refuses an unsupported declaration in an included header.

### Click's system headers

During `click capture`, Click writes its system headers for the selected
target to a private temporary directory and passes it as the last `-isystem`
directory, after the configuration's arguments. That is the place GCC and
Clang give the C library's headers, so their usual search order applies:

1. `#include "file.h"` searches the including file's directory, then the
   `-iquote` directories.
2. Both forms then search the `-I` directories, then the configured
   `-isystem` directories, in order.
3. Last come Click's headers.

The modeled headers have the same text, and the same meaning, as in direct
mode: `<stdint.h>`, `<inttypes.h>`, `<stdbool.h>`, and `<limits.h>` on both
targets, and `<stddef.h>`, `<string.h>`, `<stdlib.h>`, `<assert.h>`, `<errno.h>`,
`<math.h>`, and `<unistd.h>` on the user-space
target. See the [C system headers](../language/c.md#system-headers) table.
`<pthread.h>` and `<stdatomic.h>` belong to the modeled-pthread runtime,
which refuses compiler-imported sources, so an import refuses them by name.

A header Click does not model is refused. On the user-space target, each
other header of C11 and POSIX.1-2017, such as `<stdio.h>`, `<ctype.h>`, or
`<sys/types.h>`, exists and stops preparation with an `#error` naming it, so
`__has_include(<stdio.h>)` is true, as it is with a C library, and a program
cannot silently take a branch its real build would not take. A header that is
in neither set, such as `<openssl/ssl.h>`, is missing; the compiler's
`No such file or directory` error is followed by a note listing the headers
Click supplies for the target. The kernel target supplies only its four
freestanding headers, since a kernel build has no C library.

Click's headers declare functions; they carry no contracts. A call is
checked against Click's standard-library contract for the function's name,
whichever declaration the compiler selected, just as for a prototype the
program writes itself. A project header that GCC finds first is therefore
used as GCC would use it: a `limits.h` in a `-I` or `-isystem` directory
replaces Click's `<limits.h>`, and one that continues with
`#include_next <limits.h>` reaches Click's. A `-iquote` directory serves only
quoted includes. Such a project header is an ordinary locked project input,
and its macros and declarations are the program's; what Click trusts is
unchanged.

The artifact's line markers name Click's headers as `<string.h>`, not the
temporary directory, so a refresh reproduces the artifact byte for byte. The
lock records, beside the project dependencies, the name and SHA-256 of each
Click header the compiler opened, and a digest of the target's header set:
which names exist and whether each is modeled or refused, which decides what
an include or `__has_include` finds. Loading refuses a lock when either no
longer matches the running Click, so a change to Click's headers requires a
refresh.

A unit that names a C library's include directories with `-isystem` puts them
before Click's, so every header they supply is read from them, a locked input
like any other, and the proof then assumes that library's declarations. None of
the repository's fixtures does; `design/adler32/project/zlib/` uses Click's headers.

Configured forced includes and ordered `-D` and `-U` options select additional
preprocessing inputs. Other compiler options are rejected unless a named option
profile, described below, lists their exact text. Response files, plugins,
and execution hooks are always rejected. The compiler runs with a cleared environment;
only the configuration's supported variables are supplied. Use explicit
`SOURCE_DATE_EPOCH` when source depends on date/time macros.

Compiler invocation has output and time bounds, and failure or cancellation
stops its owned process group. Partial compiler output cannot become a
validated artifact. Dependencies come from the compiler's complete dependency
output, including configured system headers; source-map filenames are not a
substitute for that inventory.

The initial implementation states the working directory, source directories,
and configured include roots before and after preprocessing. Keep them quiescent
during lock refresh. Root/configuration/output paths with symlink components are
rejected during preparation; dependencies resolving outside the declared roots
are also rejected. Output parent directories must already exist. A project is
limited to 512 MiB and 200,000 entries in its input-root inventory, 64 MiB per
artifact, 128 MiB of combined artifacts, and 1 MiB each for its configuration
and lock. Compiler
processes have a 30-second limit. Exceeding a limit is a diagnostic, never a
partial successful import.

Compiler imports initially reject incremental `--changed-since` requests and
do not use verification markers. Their proofs are checked through the same
engine used for ordinary verification, profiling, audit, and expansion.

### Option profile `linux-6.8-x86_64-kbuild`

A C unit may set `"option_profile"` to a named option profile. The
profile admits further options beside the preprocessing options above, and
only for its target. The lock records the profile name beside each source's
complete argument vector, and loading refuses a lock whose profile differs
from the unit's.

The one profile, `linux-6.8-x86_64-kbuild`, is the option set of the recorded
Linux v6.8.12 `x86_64_defconfig` Kbuild compilation of `lib/rbtree.c` with
GCC 13, for the `kernel` mode. It exists for that in-repository
import. An option is accepted only where ignoring it cannot make Click accept
a program the compiler treats differently: the option affects only
preprocessing, whose result is the locked artifact, or only diagnostics, or
only code generation, or it makes the compiler's semantics stricter than
Click's or no weaker. The list is closed and keyed to exact option text. A
different value, an unlisted sibling, or an unknown option is refused with its
source and argument position, for example
``source `lib/rbtree.c`: unsupported compiler argument 50 `-O3`; ...``. Some
options are accepted only beside others that make them safe; without them the
option is refused with the missing one named.

Besides `-E` and the source operand, which the importer supplies itself, the
recorded vector has 102 options: 15 base preprocessing options, 4 that the
target fixes, 2 that the project's `-O2` level fixes, and 81 others with 77
distinct forms. All 77 are accepted, `-mno-sse` and `-mno-sse2` only
beside `-mno-80387`. The optimizer promises below are refused in the imported
source.

| Recorded option | Verdict | Reason |
| --- | --- | --- |
| `-I<dir>` (7) | Base | Include search; the files read are in the lock. |
| `-include <file>` (3) | Base | Forced include; the files read are in the lock. |
| `-D<macro>` (5) | Base | Macro definition; its effect is in the artifact. |
| `-nostdinc` | Fixed | The target's own argument. |
| `-std=gnu11` | Fixed | The target's own argument; Click's kernel C is GNU C11. |
| `-funsigned-char` | Fixed | The kernel target's own argument; its plain `char` is unsigned. |
| `-m64` | Fixed | The target's own argument; Click's ABI is LP64. |
| `-fmacro-prefix-map=./=` | Accepted | Rewrites the paths `__FILE__` expands to, in the artifact; Click refuses `__builtin_FILE`. |
| `-Wall` | Accepted | Diagnostics only. |
| `-Werror` | Accepted | Diagnostics only; it can only make the compiler refuse. |
| `-Werror=date-time` | Accepted | Diagnostics only; it can only make the compiler refuse. |
| `-Werror=designated-init` | Accepted | Diagnostics only; it can only make the compiler refuse. |
| `-Werror=implicit-function-declaration` | Accepted | Diagnostics only; it can only make the compiler refuse. |
| `-Werror=implicit-int` | Accepted | Diagnostics only; it can only make the compiler refuse. |
| `-Werror=incompatible-pointer-types` | Accepted | Diagnostics only; it can only make the compiler refuse. |
| `-Werror=return-type` | Accepted | Diagnostics only; it can only make the compiler refuse. |
| `-Werror=strict-prototypes` | Accepted | Diagnostics only; it can only make the compiler refuse. |
| `-Wcast-function-type` | Accepted | Diagnostics only. |
| `-Wenum-conversion` | Accepted | Diagnostics only. |
| `-Wframe-larger-than=2048` | Accepted | Diagnostics only. |
| `-Wimplicit-fallthrough=5` | Accepted | Diagnostics only. |
| `-Wmissing-declarations` | Accepted | Diagnostics only. |
| `-Wmissing-prototypes` | Accepted | Diagnostics only. |
| `-Wundef` | Accepted | Diagnostics only. |
| `-Wvla` | Accepted | Diagnostics only. |
| `-Wno-address-of-packed-member` | Accepted | Diagnostics only. |
| `-Wno-alloc-size-larger-than` | Accepted | Diagnostics only. |
| `-Wno-array-bounds` | Accepted | Diagnostics only. |
| `-Wno-dangling-pointer` | Accepted | Diagnostics only. |
| `-Wno-format-overflow` | Accepted | Diagnostics only. |
| `-Wno-format-security` | Accepted | Diagnostics only. |
| `-Wno-format-truncation` | Accepted | Diagnostics only. |
| `-Wno-frame-address` | Accepted | Diagnostics only. |
| `-Wno-main` | Accepted | Diagnostics only. |
| `-Wno-maybe-uninitialized` | Accepted | Diagnostics only. |
| `-Wno-missing-field-initializers` | Accepted | Diagnostics only. |
| `-Wno-override-init` | Accepted | Diagnostics only. |
| `-Wno-packed-not-aligned` | Accepted | Diagnostics only. |
| `-Wno-pointer-sign` | Accepted | Diagnostics only. |
| `-Wno-restrict` | Accepted | Diagnostics only. |
| `-Wno-shift-negative-value` | Accepted | Diagnostics only. |
| `-Wno-sign-compare` (twice) | Accepted | Diagnostics only. |
| `-Wno-stringop-overflow` | Accepted | Diagnostics only. |
| `-Wno-stringop-truncation` | Accepted | Diagnostics only. |
| `-Wno-trigraphs` | Accepted | Diagnostics only; GNU C11 does not replace trigraphs. |
| `-Wno-type-limits` | Accepted | Diagnostics only. |
| `-Wno-unused-but-set-variable` (twice) | Accepted | Diagnostics only. |
| `-Wno-unused-const-variable` (twice) | Accepted | Diagnostics only. |
| `-fno-common` | Accepted | GCC 13's default; a tentative definition is one zero-initialized definition, as Click models it. |
| `-fno-delete-null-pointer-checks` | Accepted | Stops GCC assuming that a dereferenced pointer is not null; Click refuses any access through a possibly null pointer. |
| `-fno-strict-aliasing` | Fixed | Added at an optimizing level: the strict-aliasing check does not see the effective types a callee or `memcpy` gives heap cells (`design/effective-types.md`). |
| `-fno-strict-overflow` | Accepted | Makes signed and pointer overflow wrap; Click treats both as undefined, which is stricter. |
| `-fshort-wchar` | Accepted | Changes `wchar_t` and the wide-literal element type; the predefines are in the artifact and Click has no wide literals. |
| `-fstrict-flex-arrays=3` | Accepted | Only `[]` is a flexible member; Click has no flexible or zero-length members and bounds every struct array by its declared length. |
| `-ftrivial-auto-var-init=zero` | Accepted | Zeroes uninitialized automatic storage; Click refuses any read of uninitialized storage. |
| `-fno-allow-store-data-races` | Accepted | GCC 13's default; forbids invented stores, so it only removes transformations. |
| `-falign-functions=16` | Accepted | Code layout only. |
| `-falign-jumps=1` | Accepted | Code layout only. |
| `-falign-loops=1` | Accepted | Code layout only. |
| `-fcf-protection=branch` | Accepted | Adds `endbr64` landing pads; its `__CET__` predefine acts only through preprocessing. |
| `-fconserve-stack` | Accepted | Inlining and frame-size heuristics only. |
| `-fno-PIE` | Accepted | Position-dependent code; dropping `__pie__` and `__PIE__` acts only through preprocessing. |
| `-fno-asynchronous-unwind-tables` | Accepted | Omits unwind tables only. |
| `-fno-jump-tables` (twice) | Accepted | Switch lowering only. |
| `-fno-stack-check` | Accepted | Stack probing only. |
| `-fno-stack-clash-protection` | Accepted | Stack probing only. |
| `-fomit-frame-pointer` | Accepted | Frame layout only; Click refuses `__builtin_frame_address`. |
| `-fpatchable-function-entry=16,16` | Accepted | Padding before function entry only. |
| `-fstack-protector-strong` | Accepted | Adds stack canaries; Click refuses the overflows they detect. |
| `-mcmodel=kernel` | Accepted | Code and data addresses in the top 2 GiB; Click assumes nothing about address values beyond null. |
| `-mfunction-return=thunk-extern` | Accepted | Return thunks only. |
| `-mindirect-branch-cs-prefix` | Accepted | Instruction encoding only. |
| `-mindirect-branch-register` | Accepted | Indirect-branch code generation only. |
| `-mindirect-branch=thunk-extern` | Accepted | Indirect-branch thunks only. |
| `-mno-3dnow` | Accepted | Restricts instruction selection; no floating-point evaluation change. |
| `-mno-80387` | Accepted | Floating point uses no x87; it fails to compile or calls libgcc's IEEE routines, without excess precision. |
| `-mno-avx` | Accepted | Restricts instruction selection; no floating-point evaluation change. |
| `-mno-fp-ret-in-387` | Accepted | Return convention for x87 values, which Click has no operations on. |
| `-mno-mmx` | Accepted | Restricts instruction selection; no floating-point evaluation change. |
| `-mno-red-zone` | Accepted | Stack layout only. |
| `-mno-sse` | Accepted with `-mno-80387` | Alone it moves floating point to the x87 with excess precision (`__FLT_EVAL_METHOD__` 2), which Click does not model. |
| `-mno-sse2` | Accepted with `-mno-80387` | Alone it moves `double` to the x87 with excess precision (`__FLT_EVAL_METHOD__` -1), which Click does not model. |
| `-mpreferred-stack-boundary=3` | Accepted | Stack alignment only; GCC realigns frames that need more. |
| `-mskip-rax-setup` | Accepted | Variadic-call register setup only. |
| `-mtune=generic` | Accepted | Instruction scheduling only. |
| `-O2` | Fixed | The project's optimization level, `-O2` by default. Optimization preserves the meaning of a program without undefined behavior, which is what Click proves; GCC's remaining unchecked assumptions are refused in the source (see "Optimizer promises"), and `__builtin_constant_p` is an unknown 0 or 1. |

### Optimizer promises

When the project verifies at an optimizing level, as it does by default, the
frontend refuses, with the attribute's location and the reason, every
attribute and qualifier that GCC's optimizer trusts as a promise from the
programmer, because Click does not check those promises. At `-O0`, GCC 13
does not act on them and they are accepted and ignored.

| Construct | At `-O2` | Reason |
| --- | --- | --- |
| `nonnull` | Refused | GCC deletes the parameter's null checks, even with `-fno-delete-null-pointer-checks`. |
| `const` | Refused | GCC merges calls and assumes the function touches no memory. |
| `leaf` | Refused | GCC assumes the call leaves the unit's unescaped static data unchanged. |
| `access` | Refused | A promise about how the pointed-to object is accessed; not observed exploited by GCC 13, but unchecked. |
| `noreturn` | Refused, except on `compiletime_assert`'s block-scope `error` declaration | GCC emits nothing after the call. Every call to an `error` declaration lowers to a check that fails on any path reaching it, so Click proves it unreachable. |
| `returns_twice` | Refused | A second return needs a control-flow model Click does not have. |
| `restrict` | Refused | GCC assumes restrict pointers do not alias. |
| `pure`, `returns_nonnull`, `malloc`, `alloc_size`, `alloc_align`, `assume_aligned` | Refused in every mode | Unchecked promises the frontend never accepted. |
| `__builtin_unreachable`, `__builtin_assume`, `assume` statement attribute | Refused in every mode | Unchecked promises the frontend never accepted. |
| `cold`, `hot`, `noinline`, `warn_unused_result`, `nonstring` | Refused in every mode | Harmless to the optimizer's semantics (layout, inlining, and diagnostics only), but not supported by the frontend. |
| `always_inline`, `gnu_inline`, `nothrow`, `weak`, `deprecated`, `unused`, `no_instrument_function` | Accepted | Inlining choice, linkage, or diagnostics; C has no exceptions for `nothrow` to promise about. |
| `__builtin_expect` | Accepted | A branch-probability hint; its value is its first operand. |

A C++ unit refuses, at an optimizing level, `nonnull` (on the function or a
parameter), `returns_nonnull`, `const`, `pure`, `leaf`, `noreturn` (also as
`[[noreturn]]`), `returns_twice`, `malloc`, `alloc_size`, `alloc_align` and
`assume_aligned` on every declaration of a function it exports from the
project; `restrict`, and statement attributes other than `likely` and
`unlikely`, are refused in every mode. A function declared in a system
header is an axiom whose contract Click supplies, so its attributes are not
refused (`tests/cpp_import.rs`,
`cpp_optimizer_promises_are_refused_at_an_optimizing_level`).

The list comes from GCC 13's attribute documentation and from these
measurements with the recorded `x86_64-linux-gnu-gcc-13`. Each lying
declaration is in a separate object file, so GCC cannot see the body, and each
program prints the same values at `-O0` and differs at `-O2` with the three
safety options:

- `nonnull(1)` on a definition with `if (!p) return -1;`: `-O0` returns -1
  for a null argument, `-O2` dereferences it and crashes.
- `const`, and `pure` on a function that increments a counter: two calls
  differ by 1 at `-O0`, and by 0 at `-O2`.
- `leaf` on a function that calls back into the unit and changes a static
  variable: `-O0` sees the change, `-O2` does not.
- `noreturn` on a function that returns: `-O0` continues after the call,
  `-O2` runs off the end of the caller and crashes.
- `restrict` parameters passed the same address: `-O0` reads the second
  store, `-O2` the first.
- `malloc` on a function returning an existing object's address: `-O2`
  misses the store through the result.
- `assume_aligned(16)` on a misaligned pointer: `-O2` folds the low bits to 0.
- `__builtin_unreachable` and `assume` statement attributes: `-O2` folds
  the condition they assert.
- `returns_nonnull` returning null: the check is deleted at `-O2` without
  `-fno-delete-null-pointer-checks` and kept with it.
- `access(read_only, 1)` on a function that writes, and `__builtin_expect`:
  no difference.

GCC does not assume that loops terminate when compiling C (`-ffinite-loops`
is off), and `-O2` otherwise exploits only undefined behavior, such as
signed overflow, null or out-of-bounds access, and reads of uninitialized
storage, which Click refuses to prove. The three safety options turn off the
remaining assumptions Click does not make: type-based aliasing, overflow, and
null-check deletion.

## Dependency-closure projection

A C source entry may set `"projection": "dependency-closure"` and list the
functions to select by their C names:

```json
"sources": {
  "arraylist.c": {
    "projection": "dependency-closure",
    "functions": ["array_list_get_idx"]
  }
}
```

The names must identify definitions in the translation unit's primary
source file (the file the first line marker names). With `functions` omitted
or empty, projection starts from every function defined in this file.
The named roots are recorded in the lock. Run `click capture` after
changing them.

Projection keeps the roots and, transitively, file-scope declarations
that define names a kept declaration mentions. That includes types, tags,
enumeration constants, typedefs, objects, prototypes, and helper bodies.
An unsupported construct in a kept item is rejected at its original
location. An unreferenced sibling can use features outside Click's C
subset. Only functions with proof blocks in the sidecar are verified.

Two rules keep the omission checked rather than permissive:

- An exact `extern typeof(f) f;` redeclaration is never needed to type a use
  of `f`, because it repeats `f`'s own type with nothing added. The Linux
  `EXPORT_SYMBOL` macro emits one per exported function, beside its export
  storage and `.export_symbol` assembly, which nothing names. Export storage
  and export assembly are therefore outside the claim.
- If an omitted declaration carries the `constructor` or `destructor`
  attribute, the projection is refused, because such a function runs
  without being named.

With explicit function roots, Click refuses file-scope assembly and GNU
asm labels. Both can bind symbols through strings that the name-based
dependency calculation cannot follow.

Every other declaration that defines a needed name is kept, including
redeclarations that add attributes such as `weak`. Omitted declarations are
blanked in place, so line numbers and original-source locations are
unchanged. The option is part of the import configuration and therefore of
the lock's identity.

The dependency calculation is conservative. Its name-based analysis can
keep additional declarations with the same spelling. The prepared artifact
and lock still cover the entire preprocessed translation unit and its inputs.

### C89 compilation with native headers

On x86-64 Linux in userspace, an explicit `-std=c89` uses GCC's C89
preprocessor mode and its native feature-test macros. Supply the build's
include directories with `-isystem`; Click inventories the opened headers.
The retained source still uses Click's supported C subset. The C89 profile
also accepts `-fPIC` and `-fstack-protector-strong`.

For explicit function roots in that mode, Click reads balanced GCC
`visibility push(default)` and `visibility pop` directives and GCC
diagnostic push, pop, and ignored-warning directives. A declaration with an
assembler label can leave the projection only if its plain symbol name is
outside the retained dependencies. File-scope assembly is still refused.

At `-O0`, this rooted import also accepts `-fvisibility=hidden`. Retained
external declarations then need explicit default visibility. This preserves
the source-level linkage of the projected definitions. See the unchanged
[cJSON integration](https://github.com/clicklang/click/blob/master/integrations/cjson/README.md).

## Locations and trust boundary

Structured compiler line markers preserve original filenames and line numbers
through parsing and lowering. Physical artifact positions remain available for
debugging. Textual markers do not provide full macro-expansion backtraces or
exact original columns inside expanded macros; diagnostics do not claim that
precision. A system-header marker does not suppress errors or omit code.

The compiler preprocessor is a trusted dependency for source selection.
Reproducing its invocation is not a formal proof that its preprocessing is
correct. It supplies neither executable C semantics nor proof authority to
Click: those remain in Click's frontend and independent kernel checker.

For an example combining the `linux-6.8-x86_64-kbuild` option profile with
[dependency projection](#dependency-closure-projection), see
[`integrations/linux-rbtree`](https://github.com/clicklang/click/tree/master/integrations/linux-rbtree/).
The projection excludes unsupported forms, effectful assembly and
storage-producing exports outside the selected closure.

## Options and exit status

`--help` and `-h` show usage. `--` ends option parsing before a positional path.
A successful capture exits 0. Invalid configuration, missing inputs,
compiler failure, an exceeded bound, or an output-write failure exits nonzero
with a diagnostic. Use `click verify --locked` to prevent automatic refresh.
