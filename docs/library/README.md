# Work with the mathematics library

This part is for readers who have completed the first-theory tutorial and want
to find a theorem, choose an abstraction or contribute a development. Read the
checked declarations under `src/mathematics` for the precise statements and
assumptions of the results.

## Find the right entry point

| Your question | Start with |
| --- | --- |
| Is a familiar theorem formalised? | [Notable results](catalogue.md) |
| What does a subject contain? | Its generated subject page and directory umbrella |
| What assumptions does this model use? | The theorem's statement, grade and [model conventions](conventions.md) |
| Which foundational interfaces should a development reuse? | [Choose a reusable interface](#choose-a-reusable-interface) |
| How should a contribution be organised and written? | The normative [library style guide](style.md) |
| What does an external theorem-list badge mean? | [Catalogue coverage](catalogue.md#catalogue-coverage) |

## Import the owner you use

A qualified theory name follows its path: `Arithmetic.Natural.Basic` names
`Arithmetic/Natural/Basic.grd`. A subject directory has an umbrella theory,
such as `Sets.Finite.Finite`, that publicly re-exports its contents. `Standard`
collects the top-level subjects.

For a proof development, import the individual owners of the facts, instances,
notation and rules you use. An imported theory's private imports do not supply
those interfaces to you. An umbrella is convenient for exploration, but a broad
context can hide a missing direct import in a contribution.

The configured library provides `Prelude.Prelude` implicitly to theories outside
its `Prelude` namespace. The prelude supplies the interfaces needed by
built-in language features. Put reusable mathematics in its subject theory.

## Read the assumptions before applying a result

A declaration sets an upper bound on the grade of its proof. The default
bound is `I`. The kernel records the principles the proof uses. Importing a
classical theorem has no effect on another theorem's grade. A proof that
uses a theorem of grade `C` needs a bound that permits classical reasoning.

The distinction also appears inside ordinary mathematical hypotheses. For
example, a finite listing is not automatically a duplicate-free enumeration,
a subgroup of a finite group need not be constructively finite, and a relation
on a carrier does not automatically define a total function. Keep the stated
witnesses, decidability assumptions and domain restrictions when reusing a
result.

A quotient interface supplies representative-independent laws. It does not
supply a globally chosen representative. A type may be empty, so a construction
that needs a value must obtain one from an explicit witness or hypothesis.

## Choose a reusable interface

| Mathematical need | Existing owner | Design point |
| --- | --- | --- |
| Functions on predicate carriers | `Sets.Map.Function.Basic`, `Sets.Family` | Carry domains and agreement explicitly |
| Equivalence classes and descended maps | `Sets.Quotient` | Relational descent avoids choosing representatives |
| Supplied algebraic operations | `Algebra.Carrier.Basic` | Separate independent laws from assembled structures |
| Quotients and homomorphism correspondence | `Algebra.Carrier.Isomorphism`, `Algebra.Group.Quotient`, `Algebra.Group.Isomorphism`, `Algebra.Group.Correspondence` | State preservation and uniqueness on the actual domains |
| Ordered sums and products | `Algebra.OrderedSemiring`, `Algebra.BigOperators.Ordered.Basic` | Prove laws once at the weakest shared structure |
| Finite coordinates or index types | `Sets.Finite.IndexInstances`, `Sets.Finite.FunctionIndex` | Function spaces and numeral dimensions reuse finite-index interfaces |
| Finite images and products | `Sets.Finite.Image`, `Sets.Finite.Product` | Required equality decisions stay explicit |
| Sparse coefficients or coordinates | `Algebra.FiniteSupport.Basic` | Positive finite coverage need not decide the exact nonzero support |

Search for the concept and its existing laws before introducing another
encoding. A result first needed for one application may belong to a more
general interface. The [style guide](style.md#design-the-interface-before-the-proof)
gives the contribution rules.

## Contribute a checked development

Choose its subject owner and its public interface first. Write documentation
that explains the mathematical statement, including degenerate cases and
foundational requirements. Build reusable supporting results where they belong,
then prove the application from them.

Repository `.grd` changes use the [MCP workflow](../../AGENTS.md#checked-mathematics-workflow):
private exploration, checked preparation, token application and the required
integration validation. An empty goal display, a private branch or a source
file on disk is not a substitute for a checked publication receipt.
