# Technical reference

The technical reference defines Click's public surface. It is lookup material:
each page describes what exists, where it is valid, and exactly what it means.
For explanations that connect several features, use the
[concepts](../concepts/index.md).

## Language

The [language reference](language/index.md) covers every user-visible Surface
Click construct and distinguishes Surface Click, Kernel Click and C fragments.
For source language support and limitations, see [C](language/c.md),
[C++](language/cpp.md) and [Rust](rust.md).

## Tactics

The [tactic reference](tactics/index.md) covers simple checked operations, smart
search operations, and structured control tactics. It documents the proof state
each tactic accepts and produces. Its
[core tactics](tactics/index.md#core-tactics) are the ones a hand-written proof
needs.

## Command-line interface

The [command-line reference](cli/index.md) covers `click verify`,
`click profile`, `click expand`, and `click audit`, including their targets,
options, defaults, output, and exit behavior.

## Standard library

The [Click library reference](library/index.md) covers every public theorem,
function, predicate, and abstract resource loaded from the `library/` modules.

## Magic variables

[Magic variables](magic-variables.md) lists the names a proof reads without
the source declaring them: `result`, `iterations`, and a Rust loop's `iter`.

## Glossary

The [glossary](glossary.md) defines terms for readers who know programming but
are new to theorem provers.

## Examples and limitations

The [examples catalog](examples.md) maps features to their executable mdtests
and example projects. The [limitations](language/limitations.md) state current
language and verification boundaries.
