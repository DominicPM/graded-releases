# How to read a grade

You can import a theory containing classical theorems into a constructive
development. When a proof uses a classical theorem, the kernel records that
dependency in the result's grade.

A *world* specifies which foundational principles are available. The *grade*
of a theorem is the world the kernel records for its derivation. Two proofs
of the same statement can have different grades.

## The bound and the result

The default bound is `I`, intuitionistic logic. Here is a familiar example
that needs a stronger bound.

```text
/// Eliminate a double negation using classical logic.
lemma (at grade C) double_negation:
  shows ¬¬p ⇒ p
by blast
```

The author permits classical reasoning with `(at grade C)`. The kernel
checks the proof and records its grade. If the proof exceeds the bound,
Graded rejects it. If it uses a weaker world, Graded reports
`statement.excess_grade`. Lower the bound to the grade the proof achieved.
For `I`, omit the annotation altogether.

The grade describes the proof that Graded checked. Showing that *every*
proof needs a particular principle takes a separate mathematical argument.

## The 22 worlds

Read the table as a diagram. Each step to the right adds a choice principle.
Each step down strengthens the logic or adds the Boolean prime ideal theorem.
A proof in any cell is available in every cell you can reach by moving right
or down. The twenty-second world, `Ch`, lies above all the others in strength.

| Principle | No added choice | Countable choice | Dependent choice |
| --- | --- | --- | --- |
| Intuitionistic logic | `I` | `I+Cc` | `I+Dc` |
| Kreisel–Putnam axiom | `Kp` | `Kp+Cc` | `Kp+Dc` |
| Weak excluded middle | `W` | `W+Cc` | `W+Dc` |
| Prelinearity | `D` | `D+Cc` | `D+Dc` |
| Smetanich's axiom | `Sm` | `Sm+Cc` | `Sm+Dc` |
| Classical logic | `C` | `C+Cc` | `C+Dc` |
| Classical logic with the Boolean prime ideal theorem | `C+BPI` | `C+Cc+BPI` | `C+Dc+BPI` |

### What changes down the rows?

Let `p`, `q` and `r` be propositions. The four intermediate logics
allow progressively stronger forms of reasoning by cases.

- **Kreisel–Putnam** allows you to distribute a negative hypothesis over a
  disjunction. From `¬p ⇒ (q ∨ r)` you may infer `(¬p ⇒ q) ∨ (¬p ⇒ r)`.
- **Weak excluded middle** gives `¬p ∨ ¬¬p`. The second alternative rules
  out a refutation of `p` but need not supply a proof of `p`.
- **Prelinearity** gives `(p ⇒ q) ∨ (q ⇒ p)`. You can compare any two
  propositions by implication.
- **Smetanich's axiom** gives `p ∨ (p ⇒ q) ∨ ¬q`. In the first and last
  cases you can prove `q ⇒ p`, so this axiom implies prelinearity.

Classical logic gives excluded middle, `p ∨ ¬p`. The last row adds the
Boolean prime ideal theorem, which says that every non-trivial Boolean
algebra has a prime ideal.

### What changes across the columns?

**Countable choice** lets you choose one element from each member of a
sequence of inhabited sets. **Dependent choice** lets you build a sequence
from a starting point when each point has a successor under a given relation.
The choice of the next point may depend on the previous one.

**Unrestricted choice** (`Ch`) supplies a choice function for any total
relation. In Graded's logic it also entails excluded middle. The checked
[axioms of the initial theory](../src/mathematics/Logic/Graded/Declarations/Initial/Axioms.grd)
give the formal statements of the choice principles.

## Combine two proofs

Suppose a case split uses excluded middle (`C`) and a construction uses
countable choice (`I+Cc`). The two worlds are incomparable. To find their *join*, take the stronger
row and the stronger column. The first cell that
admits both proofs is `C+Cc`.

If your construction instead needs dependent choice, the join is `C+Dc`.
Adding another use of excluded middle leaves that grade unchanged. Using
unrestricted choice anywhere in the derivation raises the join to `Ch`.

The same calculation applies when a method uses facts you give it.
For example, `iprover` uses intuitionistic rules, but a classical premise
used in the derivation still contributes its grade.

## What a grade leaves visible

A theorem at grade `I` can depend on hypotheses. For instance, a fixed `a`
and an assumption `P a` suffice to prove `∃x. P x` constructively, with
`a` as the witness. Removing both can leave an empty type for `x`.
An empty type stays empty in classical logic.

When reusing a theorem, read the fixed variables, assumptions and conclusion
alongside its grade. See [statements and proofs](language/statements-and-proofs.md)
for the syntax and [type classes](language/classes.md#dictionaries-and-grades)
for the effect of instance proofs.
