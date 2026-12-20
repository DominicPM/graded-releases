# Relations

Use a relation to describe judgements and their inference rules. An inductive
relation describes finite derivations. A coinductive relation describes
states that can keep satisfying an observation. Selecting a witness or
deciding the relation requires separate evidence.

This chapter assumes [types and data](types-and-data.md) and
[structured proofs](statements-and-proofs.md). The rules are checked definitions,
so their generated facts retain the hypotheses and foundational dependencies
of the vocabulary they use.

## Define membership by rules

An inductive definition gives the least relation closed under its rules.
This example adapts the [induction tests](../../tests/packages/test_inductive.ml).
`Foundation` supplies `nat`, `Zero` and `Suc`.

```text
inductive single_even : nat → prop where
  zero: single_even Zero |
  successor_pair: single_even n ⇒ single_even (Suc (Suc n))
```

The first rule says that zero is even. The second says that adding two to
an even number gives another even number. Taking the least relation excludes
numbers that these rules cannot generate.

Each rule concludes an application of the relation being defined. Its free
variables are universally quantified. Premises describe the evidence needed
for that rule, not side conditions the prover silently assumes.

The public interface separates four uses:

| Fact family | Use |
| --- | --- |
| `single_even.intros` | Build membership by applying the defining rules. |
| `single_even.cases` | Recover the possible last rule from membership evidence; a method uses it forwards with `dest: single_even.cases`. |
| `single_even.induct` | Prove a property of every derivation, assuming it for recursive premises. |
| `single_even.strong_induct` | Rule induction whose recursive premises also state membership, `single_even n ∧ P n`. |

A rule labelled `successor_pair:` exports the fact `single_even.successor_pair`.
Reordering the rules leaves the named fact unchanged. Labels are optional
and must be distinct among rules that conclude the same relation. Every rule also belongs to the
ordered fact family, so `single_even.intros(2)` selects the same theorem here.
Start rule induction with `proof (induct rule: single_even.induct)`.
It follows the evidence of membership, with one case per defining rule.

## Keep recursive premises monotone

The package must prove that enlarging the candidate relation cannot invalidate
a rule's premise. Direct recursive occurrences may therefore appear positively
under conjunction, disjunction and quantifiers, or in the conclusion of an
implication whose antecedent does not mention the relation. A premise such as
`¬bad x` is not accepted as recursive evidence for `bad`.

Registered monotone container operations extend this vocabulary. For a rose
tree, a premise can require a property of every stored child through the
container's universal predicate. A lifted relation can relate two collections of children. The certified
`every` and `related` roles provide the monotonicity evidence. See
[deriving interfaces](classes.md#live-parameters-and-structural-laws).

A recursive occurrence in the arguments of the conclusion, or passed to an
unregistered operator, is refused. Rephrase the mathematical rules or establish
the appropriate supported container interface; do not replace the refusal with
an axiom asserting the desired induction principle.

## Mutual relations

Define mutually dependent judgements together, as in the
[structured proof tests](../../tests/backwards/test_structured_proof.ml).

```text
inductive even : nat → prop and odd : nat → prop where
  even Zero | odd n ⇒ even (Suc n) | even n ⇒ odd (Suc n)

lemma one_odd: shows odd (Suc Zero)
by (rule odd.intros; rule even.intros(1))
```

Each rule concludes one relation and may use any of the group's relations
positively in its premises. Each relation receives its own `intros`, `cases`
and `induct`; `odd.intros`, for example, contains only the rule concluding
`odd`.

Every individual induction rule takes a property for **each** relation, in
declaration order. To prove that odd numbers are successors, begin with:

```text
proof (induct rule: odd.induct taking (λn. ⊤) (λn. ∃m. n = Suc m))
```

The first predicate gives the companion property for even numbers. The
second gives the desired property for odd numbers. The induction still
covers every rule in the group, including the cases where the companion
property is trivial.

The first relation also publishes `even.mutual_induct`, whose conclusion is
`(∀n. even n ⇒ P n) ∧ (∀n. odd n ⇒ Q n)`. Use it when both results matter.
The [proof chapter](statements-and-proofs.md#induction-and-case-scopes) explains
how case parameters and induction hypotheses enter scope.

## Parameters and class contexts

A parameter before the colon stays fixed throughout the rules. For example,
`single_path` defines the reflexive transitive closure of `step`.

```text
inductive single_path (step : α → α → prop) : α → α → prop where
  single_path x x | step x y ∧ single_path y z ⇒ single_path x z
```

Within the rules, `single_path` receives the fixed parameter implicitly.
Outside the declaration, it is an ordinary parameter of the public constant
and its facts. Rule induction infers the parameter and its type from
the relation. For example, a chained fact `single_path step a b`, or
the premise of a goal `∀x y. single_path step x y ⇒ …`, supplies `step` and its
type. Explicit fact instantiation, such as `single_path.induct[of step]`,
supplies it before the rule's property arguments. It is needed when the goal
itself quantifies the parameter, and when `taking` supplies the properties
for a chained fact.

A class context follows the colon, as for a constrained `def`. The
[document tests](../../tests/frontend/test_theory_document.ml) use:

```text
inductive reaches : preorder α ⇒ α → α → prop where
  reaches x x | reaches x y ∧ le y z ⇒ reaches x z
```

This example needs the prelude's preorder interface. Its dictionary parameters
precede the ordinary arguments and are resolved from the type in a theorem
that fixes `α : {preorder}`. Several constraints are parenthesised, for example
`(zero α, plus α) ⇒`. In a mutual group, written parameters and the class
context belong to the whole group and are declared with its first relation.

## Coinduction proves continuing membership

A coinductive definition takes the greatest relation supported by its rules.
To establish membership, exhibit an invariant containing the starting state
and prove that it can keep meeting those rules. The
following example adapts a [coinduction test](../../tests/backwards/test_structured_proof.ml).

```text
coinductive forever : nat → prop where forever (Suc n) ⇒ forever n

lemma every_number: fixes n : nat shows forever n
proof (coinduct (λk. ⊤) using forever.coinduct)
  case initial
  show ?case by truth
next
  case (preservation k)
  show ?case by (witness (k); split; (refl | truth))
qed
```

The invariant holds at the starting state and remains true at a successor.
That supplies both coinduction obligations. An empty invariant cannot
contain the starting state.

Coinductive relations publish `intros`, `cases` and `coinduct`. Mutual groups
also publish the first relation's `mutual_coinduct`, with an invariant for each
member. This is relation coinduction; [codata](types-and-data.md#observational-codata) uses
observations and bisimulation to describe equality of continuing values.
