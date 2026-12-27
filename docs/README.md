# The Graded handbook

Graded checks proofs in higher-order logic and records the foundational
principles each proof uses. You can write proofs without knowing OCaml.
The first chapters assume familiarity with mathematical notation and a few
basic shell commands.

## Write your first proof

1. [Install Graded](installation.md) and check the build identifier.
2. [Write a theory](first-theory.md) and prove a theorem by induction.
3. Learn [how to read a grade](grades.md) and why it matters when you reuse a lemma.
4. [Open the theory in VS Code](editor.md) to inspect each step of the proof.
5. Try [SAT and SMT](solvers.md) on goals that would take many cases by hand.

The [language reference](language/README.md) covers
[theories and imports](language/theories.md),
[statements and proofs](language/statements-and-proofs.md) and
[notation](language/notation.md).

## Work with the mathematics library

Start with the [library guide](library/README.md). Use the
[catalogue](library/catalogue.md) to find a result and its grade, then read
the statement for its hypotheses. The
[model conventions](library/conventions.md) explain distinctions such as
the difference between a formal polynomial and the function it defines.

For a new contribution, read the [library style guide](library/style.md)
and the [repository instructions](../AGENTS.md).

## Choose a tool

| Task | Guide |
| --- | --- |
| Check a project on disk or investigate a theorem's assumptions | [Checking and audits](checking.md) |
| Build your own library on the mathematics library | [Libraries](libraries.md) |
| Explore proofs privately and apply checked changes | [MCP](mcp.md) |
| Find out why a proof is slow | [Profiling](profiling.md) |
| Generate OCaml or Rust from checked equations | [Code export](export.md) |
| Build this handbook or the mathematics site | [Publication](html.md) |

The handbook renders examples as written. To check a proof, use the
[editor](editor.md) or follow the instructions for
[checking an independent project](checking.md).

## Extend the prover

The [contributor guide](contributing.md) explains what the kernel checks,
when it can reuse stored proofs and how to test a change. For
implementation examples, see the [OCaml interfaces](embedding.md). To
connect another editor, start with the [protocol reference](editor-protocol.md).
