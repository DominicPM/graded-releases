# Understand the language

A theory contains declarations and proofs. Each command sees the context
built by the preceding commands. Start with [your first theory](../first-theory.md)
and [how to read a grade](../grades.md), then use these chapters as a reference.

## What a declaration changes

| Level | Examples | What changes |
| --- | --- | --- |
| Mathematical objects | Types, constants, datatypes, functions, relations | The signature and the operations available in statements |
| Mathematical evidence | Lemmas, cases, induction, calculations | Checked facts with explicit variables, hypotheses and grades |
| Presentation and automation | Notation, bundles, simp/rule attributes, method macros | How source is read and which checked facts proof methods try |

For example, declaring an infix symbol lets you write an operation in a
familiar form. To simplify expressions containing it, prove an equation
and register that equation as a simplification rule. The grade of the
equation still matters when the simplifier uses it.

## Reading order

1. [Theory structure](theories.md) explains names, imports, namespaces and
   local scopes.
2. [Types and data](types-and-data.md) explains type aliases, finite data,
   observable codata, records and quotient interfaces.
3. [Definitions](definitions.md) distinguishes equations, recursive computation,
   termination, productivity and uniquely determined specifications.
4. [Statements and proofs](statements-and-proofs.md) explains assumptions,
   structured reasoning and choosing a proof method.
5. [Type classes](classes.md) shows how to share operations and laws across
   types and how Graded supplies dictionary arguments.
6. [Relations](relations.md) introduces inductive and coinductive predicates.
7. [Notation](notation.md) is the syntax reference for mathematical presentation.
8. [Native mappings](mappings.md) explains how a checked type is presented as a
   code generator's own type.

## How source is read

A theory's qualified name follows its path beneath the configured root.
`Data.List.Basic` names `Data/List/Basic.grd`. The standard tools begin with the
built-in `Foundation` base. When the root supplies `Prelude.Prelude`, theories
outside the `Prelude` namespace import it implicitly.

Names begin with a letter or `_`. Subsequent characters may include letters,
digits, `_`, primes and subscript digits. Lowercase Greek letters other than `λ` are
type variables. A combining mark continues a name or type variable, so `x̄`
and `R̂` are names, `θ̂` is a type variable, and a notation may use `R̂` as a
literal without reserving `R`. An active notation symbol can take precedence if it starts with the mark.
For example, with a postfix bar `"̄"` in scope, `n̄` applies the bar to `n`.
Outside comments and literals, Graded rejects precomposed letters such as
`ā` (U+0101) and suggests writing the letter and its combining mark. A constant prefixed by `@`
keeps all arguments explicit, including class dictionaries, while retaining
type inference.

Use `//` or nested `/* … */` comments to explain the source. A `///` block
attaches documentation to the following declaration or heading. Document
handwritten library declarations. The
[`missing_documentation` exemption](../library/style.md#documentation) is
for generated material.

## From examples to library contributions

Language examples isolate one feature. A library contribution must also meet
the [style guide](../library/style.md). Import the theories that define the
operations and laws you use. State only the assumptions the proof needs,
use familiar notation and explain the mathematical argument. Inspect the
elaborated statement to check that it expresses the claim you meant to prove.
