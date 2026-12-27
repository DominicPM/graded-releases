# Prove a first theorem

After [installation](installation.md), you can prove your first theorem without
writing any OCaml. Start with an implication, then define a function on trees
and prove a property of it by induction.

Your theories form a [library](libraries.md) of their own, built on the
mathematics library, in a directory outside the Graded checkout. Save the
examples in one file and check it with the CLI or editor. Use the
[checked MCP workflow](../AGENTS.md#checked-mathematics-workflow) when
changing this repository's `.grd` files.

## A library, a statement and a proof

Create a directory called `my-theories` and describe the library in
`my-theories/library.json`:

```json
{
  "name": "my-theories",
  "requires": ["mathematics"],
  "namespaces": ["Tutorial"]
}
```

The library is called `my-theories` and builds on the mathematics library,
which provides the prelude every theory imports. It owns the theories whose
names begin with `Tutorial`.

Save the following text in `my-theories/Tutorial/Identity.grd`. The theory
name comes from the file's path relative to the library's root,
`my-theories`.

```text
/// A first constructive proof.
theory Tutorial.Identity where

/// A proposition implies itself.
lemma identity:
  shows p ⇒ p
by (intro; assumption)
```

The header opens the theory. The `///` blocks document the theory and the lemma.
`shows` states the proposition to prove. Graded implicitly quantifies `p`,
so the initial goal is `∀p. p ⇒ p`.
No stronger grade is declared, so the proof must fit `I`.

The method has two steps. `intro` fixes `p` and assumes the premise `p` of
the implication. The remaining goal is `p`, so `assumption` closes it.
The kernel checks the variables, hypotheses, conclusion and grade of the
resulting proof.

From the parent directory of `my-theories`, run

```sh
graded_cli check --root my-theories Tutorial.Identity
```

Graded finds the mathematics library on `GRADED_LIBRARY_PATH`, which
[installation](installation.md#6-make-the-mathematics-library-available)
sets. You can also name it with
`--library-path /path/to/graded/src/mathematics`. The check also writes
`my-theories/library.lock`, which records the Graded release and the
mathematics library it used; see [lock files](libraries.md#record-the-build-in-a-lock-file).

If you published the mathematics library into a library store during
installation, fetch it into your library instead:

```sh
graded_cli fetch --root my-theories --cold
```

```text
Fetched mathematics (sources f5ce1cff42af) into .graded/libraries/mathematics; no pack is read, so its theories are checked from source.
```

The copy in `my-theories/.graded/libraries/mathematics` is found before
`GRADED_LIBRARY_PATH`, and the lock pins its sources, so your library is
checked against the same mathematics until you fetch again with `--update`.
`--cold` checks the theories you import from source the first time you
need them, and reuses their images afterwards. Without it, fetch copies a
pack of checked theories signed by a builder you trust
([fetching](libraries.md#fetch-the-libraries-yours-requires)).

In VS Code, open that source folder and its theory. Inspect the goal at the
proof step. With MCP, formulate the declaration on a private branch and run
the proof method. Wait for the reconstructed result to report `proved`.

## State assumptions explicitly

Append this lemma to `Tutorial/Identity.grd` to try a proof with an explicit assumption.

```text
/// Reverse the order of two conjuncts.
lemma swap:
  assumes p ∧ q
    shows q ∧ p
using assms by auto
```

`assms` names the declaration's assumptions. `using` passes them to `auto`,
which extracts `p` and `q` from the assumption and combines them in reverse
order.

For a larger argument, name intermediate facts and pass each step the facts
it needs. The [proof chapter](language/statements-and-proofs.md)
explains when structure makes the mathematics clearer.

## Let equations describe a computation

Continue in the same file. No imports are needed. The `data` declaration
introduces two constructors, `Leaf` and `Node`, together with rules for case
analysis and induction. The function `mirror` has one equation for each
constructor.

```text
/// Finite binary trees with labelled nodes.
data tree α = Leaf | Node (tree α) α (tree α)

/// Exchange the two subtrees at every node.
fun mirror : tree α → tree α where
  mirror Leaf = Leaf |
  mirror (Node l x r) = Node (mirror r) x (mirror l)
```

Each recursive call acts on a smaller tree. Graded recognises this as
structural recursion and registers the equations `mirror.simps` with the
simplifier.

The natural correctness statement is that mirroring twice changes nothing:

```text
/// Mirroring twice preserves a tree.
lemma mirror_mirror:
  shows mirror (mirror t) = t
by (induct t) auto
```

Induction follows the datatype's constructors. The equations and induction
hypotheses settle each branch. Write out the cases separately when they need
different arguments.

## Try a classical proof

Double-negation elimination needs a stronger world:

```text
/// Eliminate double negation by classical reasoning.
lemma (at grade C) double_negation:
  shows ¬¬p ⇒ p
by blast
```

Save the file and repeat the check above. To see how the bound works, remove
`(at grade C)` and check again. The default constructive bound now rules out
the classical step. Restore the bound before continuing.

A proof records the stronger principle when it uses `double_negation`.
Importing the theory makes the theorem available without changing the grade
of other proofs.

The annotation sets an upper bound. The kernel records the grade of the
proof itself. [How to read a grade](grades.md) explains how this works
when two lemmas rely on different principles.

## Explore the library

Read [theories and imports](language/theories.md) before combining developments.
Then use [types and data](language/types-and-data.md), [definitions](language/definitions.md)
and [proofs](language/statements-and-proofs.md) as needed. The
[library guide](library/README.md) helps you find established interfaces.
Use its [style guide](library/style.md) when contributing a result.
