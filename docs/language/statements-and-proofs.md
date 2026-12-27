# Statements and proofs

When a proof closes, the kernel checks its conclusion, fixed variables,
hypotheses and foundational grade. A tactic can leave no goals and still
fail this final check.

This chapter assumes [theory scope](theories.md) and basic
[definitions](definitions.md). Start with explicit facts and small methods.
Use a structured proof when naming the intermediate reasoning makes the
argument easier to understand or reuse.

## State the interface of a result

Choose between `theorem`, `proposition`, `lemma`, `corollary` and
`example` to suit the exposition. Graded checks them by the same logical
rules.

| Clause | Purpose |
| --- | --- |
| `fixes x y` or `fixes x y : α` | Fix variables for the whole proof, writing a type only when inference needs one. Without `fixes` or `assumes`, the free variables of `shows` are quantified in the goal instead. |
| `fixes α : {c}` | Work generically with the stated class dictionary. |
| `assumes name: P` | State a hypothesis and optionally name it. |
| `and …` | Continue the preceding kind of clause. |
| `shows P` | State the conclusion to prove. |
| `obtains x where P x` | State an elimination interface supplying witnesses. |

If a statement includes `fixes` or `assumes`, its free variables stay
fixed throughout the proof. With `shows` alone, the goal quantifies them.
For a goal `∀x y. P`, introduce `fix x y` before a step such as
`let ?n = f x` or `assume x ∈ A`. Alternatively, add `fixes x y` to the
statement. This also matters in a calculation. If Graded generalises a
`have` over `x`, the next `also have ... = …` has no right-hand side to
refer to.

A named `rule` first tries to match the quantified goal. If this fails,
it fixes the parameters in turn. Thus `by (rule r; simp)` can use a rule
`r` concluding `P` to prove `∀x y. P`.

You can omit types that Graded can infer. The following example uses
`open import Arithmetic.Natural.Basic` and `open import Data.List.Basic`.

```text
lemma padded_length:
  fixes k filler xs
  shows length (replicate k filler ++ xs) = k + length xs
proof -
  have length (replicate k filler ++ xs) = length (replicate k filler) + length xs
    by (simp only: length_append)
  also have ... = k + length xs
    by (simp only: length_replicate)
  finally show ?thesis
    by (exact this)
qed
```

A group of untyped names ends at the next `and`, `assumes`, `shows` or
`obtains`. You can mix typed and untyped groups on separate `and` lines.
Graded infers types from the whole statement, giving `k : ℕ`, `filler : α`
and `xs : list α` here. It generalises an undetermined type to a type
variable, as it does for a statement with `shows` alone. A locale's `fixes` work the same way, with its
own `assumes` determining the types.

Group variables of one type together and separate different type groups.
Give assumptions separate clauses. Names such as `next`, `lemma` and `fixes`
are reserved; a diagnostic identifies a reserved word used as a fact or case
label. The contextual command words `pattern`, `quotient` and `structure`
begin a command only in their specified declaration forms, so a term may still
mention them, as in `[clause xs pattern c]`; they label facts but are not
general-purpose local names for `fix` or `obtain`.

A type annotation in a binder list covers its whole group, just as in `fixes`:
`∀a b c : τ. P` gives all three variables the type `τ`. A group is the maximal
run of bare names ending at the annotated name, and a parenthesised `(x : τ)`
is a group of its own, so `∀a (b : σ) c d : τ. P` annotates `c` and `d` with
`τ` and `b` with `σ`, and leaves `a` to inference. The rule is the same at every
binder position: `∀`, `∃`, `∃!`, `λ` and the binder slots of notations, such as
comprehensions and big operators. Printed terms write an annotated binder in
parentheses, so what is printed reads back the same.

The default grade bound is constructive (`I`). Graded reports
`statement.redundant_grade` for an explicit `(at grade I)` and
`statement.excess_grade` when a bound exceeds the grade recorded by the
kernel. Definitions, [instance dictionaries](classes.md#dictionaries-and-grades)
and indirectly cited facts can all contribute to the recorded grade.

Even under a stronger bound, `blast` and `resolution` try to replace a
classical step with a short intuitionistic proof from the same facts.
For a goal stable under double negation, such as a negation, `cases` can
split on a proposition without a decidability proof or excluded middle.

### Assumptions are addressable facts

`assms` collects the statement's assumptions in order, named or unnamed.
`assms(2)` selects the second. When several assumptions are present, unnamed
ones also receive names such as `assms_1` and `assms_2`. The collective name
`assms` cannot label one individual assumption.

This constructive example is adapted from the
[structured proof tests](../../tests/backwards/test_structured_proof.ml)
and uses only propositional logic:

```text
lemma numbered:
    fixes p q : prop
  assumes p
      and q
    shows q ∧ p
proof
  show q by (exact assms_2)
  show p by (exact assms_1)
qed
```

The proof supplies the second assumption to the first conjunct and the first
assumption to the second. Alternatively, `using assms by iprover` passes
both assumptions to intuitionistic search.

Inside a locale, `assms` names the locale assumptions unless the lemma has
assumptions of its own. A local label introduced by a lemma assumption,
`have`, `obtain` or `assume` takes precedence over a locale or theory fact
of the same name. This applies to `[OF …]`, `using`, `from` and method
arguments. You can still cite the locale fact by its statement, `‹…›`.

## Choose a short or structured proof

`by method` is appropriate when one method expresses the whole argument.
Parenthesise a method with arguments or combinations: `by (simp add: f.def)`
and `by (intro; assumption)`, but `by simp`. Rewrite with a definition inside
the method, `by (simp only: f.def; rule …)`: there is no `unfolding` step, and
the proof rejects a line that begins with it between a claim and its method.

A structured `proof … qed` names steps and controls their scope.

| Command | Role |
| --- | --- |
| `fix`, `assume` | Introduce a local variable or hypothesis. |
| `have`, `show` | Establish an intermediate fact or discharge a goal. |
| `obtain`, `consider` | Use witness or alternative elimination. |
| `presume` | Use a claim provisionally and retain its obligation. |
| `note` | Name or collect existing facts. |
| `define`, `let ?x = …` | Introduce a local definition or abbreviation. |
| `next` | Move to the next proof branch. |

A `let` abbreviation can be polymorphic. Graded generalises type variables
that occur in none of the following places: the types of the value’s free
variables, the types of fixed variables or the current claim. For instance,
after `let ?f = λw. [w]`, each use of `?f` determines its argument type.
The expression `?f x` needs no annotation on `w`.

`proof -` begins forward reasoning at the original goal. With
`proof (method)`, the method first refines the goal, and the body proves the
resulting obligations. At `qed`, Graded checks the reconstructed theorem
against the original statement.

### Chain facts where they are used

Most methods see the goal's own premises, facts explicitly chained into the
step, named rule sections and registered theory rules. They do not
implicitly receive every earlier `have`, every `assume` or all statement
assumptions merely because those facts are in scope.

| Form | Facts supplied |
| --- | --- |
| `then have …` / `then show …` | The current fact, `this`. |
| `from a b show …` | The named facts a and b. |
| `with a show …` | a together with `this`. |
| `using a b` | Add those facts to the step's existing chain. |
| `hence` / `thus` | Abbreviate `then have` / `then show`. |
| `also … finally` | Extend and use a calculation. |
| `moreover … ultimately` | Collect and then use several facts. |

Claims and `note` update the current fact. `...` in a calculation denotes the
previous right-hand side. A fact without a label can be cited by its statement,
as in `from ‹x ∈ A›`. A claim's `if` premises are named `that`.

A local claim's free variables that are not already fixed in the context are
implicit universal parameters. Its proof works with those parameters fixed;
finishing the claim generalises them again. Quantifiers written inside its
conclusion keep their own scope. For example, `have identity: ∀q. q ⇒ q` leaves
`q` for the nested proof to introduce with `fix q`.
Take care when the entire conclusion is a free parameter absent from the
premises. In a context with no constant called `False`, `have False if p`
claims that `p` implies every proposition. Write `⊥` for falsity. Graded
reports `proof.variable_conclusion` unless you explicitly introduce the
parameter, as in `have r if p for r`.

In a top-level declaration with `shows` alone, free variables remain
quantified in the goal.

`assumption` is a deliberate exception: it can use a goal premise, a chained
fact or a contextual assumption from `assumes`, `assume`, `obtain` or `case`.
It does not search arbitrary facts proved by `have`. A `by` proof attempts to
close its method's remaining goals in this assumption-like way. For `rule`,
`erule` and `drule`, discharge premises by supplying the required chained facts.

### Witness interfaces with `obtains`

An `obtains` declaration gives an elimination rule. The witness is local
to the reasoning that uses the rule. Here `Zero` supplies the witness.

```text
lemma zero_exists: obtains x : nat where x = Zero
proof
  show ?thesis by (rule that[of Zero]; refl)
qed
```

Here `that` is the continuation accepting the witness and its condition.
Likewise, `obtain x where P x` asks for the elimination statement
`∀thesis. (∀x. P x ⇒ thesis) ⇒ thesis`. An appropriate `obtains` lemma can
close it by `rule`. Keeping the witness local is particularly important when
its type may be empty outside the hypotheses that justify obtaining it.

## Induction and case scopes

Use datatype induction for a structural property, a relation's induction rule
for derivations, and a function's generated rule for its computation paths:

```text
proof (induct n arbitrary: x)
proof (induct xs ys rule: merge.induct)
proof (induct rule: relation.induct)
```

These are opening forms, not complete proofs. `merge` and `relation` must be
the already declared function/relation whose checked rule is intended.
A custom induction rule has its cases as assumptions and its conclusion at
its own parameters. Supply it with `rule:` rather than making the prover
infer the mathematical induction principle from its name.

Each `case` names the rule's parameters. Its facts have names such as `C`,
`C.hyps`, `C.IH` and, where introduced, `C.prems`. The case facts become current. Write `case (Suc n) then show ?case …`
to chain them into the next step. A rule may give one name to adjacent
branches, as a function's induction names every completed instance of a
clause after the clause. `case C` then enters the first unfinished branch of
that group, so successive `case C` blocks take its branches in order, each
with its own parameters and facts.

There are two blocks in an induction case:

1. The rule's parameters and induction hypotheses.
2. Variables generalised by `arbitrary:` or the claim, followed by chained
   premises about those variables.

When an induction hypothesis separates these blocks, naming only the rule
parameters leaves the second block quantified in the goal. `C.prems` is then
not a fact already introduced into the context. Additional fresh names in the
`case` command introduce that block too, in generalisation order; variables
left unnamed after the additional names receive fresh names automatically.
Cases without a separating hypothesis can introduce the second block directly.
Such a case, `case Zero` say, fixes its generalised variables on entry, where
`case (Suc k)` leaves them quantified; `fix a` names the variable in either,
so the two cases may be written alike. A variable generalised by `arbitrary:` stays fixed outside the cases, along
with its facts. Inside a case, the generalised variable receives a fresh
name such as `a'`, which you can introduce with `fix a'`.

Facts chained into the induction become case premises and part of the
induction hypothesis: `using assms proof (induct n)` is different from merely
having `assms` in scope. A fact mentioning the induction variable that was
**not** chained into induction is left out of its cases: it describes the
original value, not an arbitrary induction case. This deliberate scope rule
prevents an accidental dependence on the value being generalised.

For witness-preserving and multi-parameter examples, consult the
[case scope tests](../../tests/backwards/test_structured_proof.ml).
The [function chapter](definitions.md#follow-the-generated-recursion-interface)
explains generated case names; [relations](relations.md#mutual-relations) explains
simultaneous predicates supplied with `taking`.

## Rewriting with controlled evidence

`simp` uses its rewrite rules, the goal's premises and chained facts, simplifying
those facts as well as the conclusion. Its options separate these roles:

| Option | Premises/chained facts |
| --- | --- |
| `(no_asm)` | Neither use nor simplify them. |
| `(no_asm_simp)` | Use them but leave them unchanged. |
| `(no_asm_use)` | Simplify them with rules, without using them as rewrites. |

By default each simplification allows 10,000 rewrites. To raise this limit,
use `simp (work n)`. For example, expanding board constraints into clauses
for `sat` may need `simp (no_asm) (work 100000) only: board.def`. The
request’s own step limit and cancellation still apply.

Rule sections say what supplied facts are for:

| Example | Effect |
| --- | --- |
| `simp add: f.def` | Add the defining equation for this call. |
| `simp only: f.def` | Restrict rewriting to the specified interface. |
| `simp del: unwanted_rule` | Remove a rewrite locally. |
| `simp flip: equation` | Use reversed equations. |
| `simp cong: T.map_congruence` | Rewrite through the cited congruence, respecting its guards. |
| `auto simp: f.simps intro!: safe_rule dest: consequence` | Supply different rules to different search buckets. |

A congruence may introduce fresh variables and membership assumptions while
rewriting a mapped function. This is how a nested induction hypothesis can
rewrite only at members of a container. Congruences are mathematical premises,
not unrestricted permission to rewrite under every binder.

Existential simplification respects empty types. An equation can eliminate an
existential variable under conjunctions; an unused quantifier can be dropped
only with the necessary inhabitance evidence. In particular, `∃x. ⊤` does not
become `⊤` for a type that may be empty. `simp only:` omits the automatic
existential reductions as well as unlisted rewrite rules.

The simplifier uses `literal_arithmetic` and `literal_comparison` for closed
calculations and comparisons. With `simp del: numeral.simps`, a natural
numeral normally stays intact. The `numeral_successor` procedure exposes a
`Zero` or `Suc` only when a defining equation or case expression needs it.
For example, `evenb 2` and `case 2 of Zero ⇒ a | Suc k ⇒ g k` simplify using
`2 = Suc 1`. An additional law such as `m + Suc n = Suc (m + n)` cannot
trigger the conversion, so `x + 7` stays unchanged. Recursion through `Suc`
still costs one rewrite per step.

A quantifier over the naturals below a closed bound is a finite conjunction
or disjunction. Citing the `bounded_quantifiers` procedure, as in
`simp only: bounded_quantifiers`, rewrites `∀x < 3. P x` to
`P 0 ∧ P 1 ∧ P 2` and `∃x < 3. P x` to `P 0 ∨ P 1 ∨ P 2`, writing each instance
with a binary numeral; an empty range gives `⊤` or `⊥`. A bound of closed
arithmetic is evaluated first, and a bound that mentions a variable is left
alone, so `∃i < 9. ∃j < i. P i j` is expanded from the outside in. The
procedure applies only where a proof cites it, since an expansion can be
large: the simplifier's work limit, `simp (work n)`, bounds it. Citing
`literal_arithmetic` beside it evaluates the instances' closed arithmetic,
as in `f (2 + 3)`. A finite problem stated with bounded quantifiers over
Boolean values is thus a propositional problem for `sat`.

The simplifier writes a numeral at a carrier other than the naturals, such as
the `2` of `x / 2` at an ordered field, as `1 + 1`, unless `numeral.simps` is
deleted. A fact cited with `simp add:` is read as the goal is: its numerals are
rewritten the same way before it is matched, so `simp add: h` with
`h : c ⋅ l ⋅ l / 2 = k` rewrites `c ⋅ l ⋅ l / 2` in a goal. Other parts of a
cited fact's left side are not normalised: a fact stated with `length (x # xs)`
does not rewrite a goal the simplifier has written `Suc (length xs)`. State
such a fact in simplified form, or chain it with `using`, which simplifies it as
a premise.

You can select or transform facts before passing them to a method. Examples
include `f(2)`, `f[of (t)]`, `f[where x = (t)]`, `f[OF premise]`,
`f[symmetric]` and `f[simplified rewrites]`. `OF` can fill a bundled conjunctive premise with one
fact per conjunct, as in `relation.induct[OF base step]`. Instantiation
reduces the beta-redexes it creates. `simplified` uses the theory's simpset
together with the listed rewrites, so it also reduces an instance's operations,
writing the natural `0` as `Zero`. `rule`, `exact` and `assumption` compare a
fact with the goal up to eta and these reductions, so such a fact still proves
a goal written with `0`. The simpset may also rewrite other parts of the fact,
for example by splitting the last term from `Σn < Suc m. f n`. When only the listed rewrites should apply, chain
the fact and rewrite the goal with it, as in
`using f by (simp only: rewrites)`.

### Attributes and rule sets

Use `[simp]`, `[intro]`, `[elim]`, `[dest]`, `[cong]`, `[split]`, `[trans]`,
`[sym]` and `[algebra]` to register facts for later automation. You can
register a checked fact after its declaration with `declare fact [simp]`.
Graded checks the grade at each use. Explicit simplification rules take
priority over local theory rules, which in turn take priority over imported
rules. Imported rules have a canonical order by statement.

Two further attributes serve specific methods.

- `[recursion]` registers laws that justify recursive calls under
  operations on [nested datatypes](types-and-data.md#nested-datatypes).
- `[sep]` registers a cancellation rule for [separation logic](theories.md#separation-logic).
  After any pure side conditions, the rule must conclude `A ⊢ B`.
  At least one side must contain an atom other than a variable quantified
  by the rule. For instance, a rule may split a block into a cell and the
  remaining block. Use `sep:`, `sep del:` or `sep only:` to adjust a call.

A rule set groups facts that serve one purpose. Declare it in the theory
that defines the property. The declaration is the word `ruleset` and a simple
name, alone on one line, with the `///` documentation that explains what its
members have in common. `ruleset` is a command only in that form, so the
word remains available as a variable name.

```text
/// Introduction rules for continuity: each concludes that a function is
/// continuous from the continuity of its parts.
ruleset continuity
```

The library's `Logic.Propositional.SAT.Examples.Protocols` declares
`ruleset peterson_preservation`, registers each transition's preservation law
with `lemma raise_left_preserves [peterson_preservation]: …`, and then cites
the whole set in the step lemma's proof, `by (auto simp: peterson_step.def
intro: peterson_preservation)`.

Attach `[continuity]` to a fact or write `declare f [continuity]` later.
As with `[simp]`, import the theory that registered the fact. A citation
selects all members registered so far, in canonical order. Examples include
`backchain intro: continuity`, `auto intro: continuity`, `using continuity`
and `simp add: continuity`. A `del:` section removes members for one call.
Graded skips members above the goal’s grade and names them with their
grades if the call fails.

Declare rule sets outside locales. Choose a name distinct from fact names,
built-in attributes, rule section words such as `add` and transformations
such as `OF`. Add facts individually. You cannot remove a member permanently
or register a whole set `s` with `declare s [t]`.

### Introducing parameters and premises

`intro` introduces the parameters and premises of a goal. If neither is
present, it first looks for a unique registered introduction rule. For
`s ⊆ t`, it uses `subset_intro` and introduces the parameter and premise of
`∀x ∈ s. x ∈ t`. Given `∀x. x ∈ s ⇒ x ∈ t`, the script `by (intro; blast)`
then proves the inclusion. If no rule applies, or several do as for
`x ∈ s ∪ t`, use `rule` to specify one.

After `proof (intro)` the quantified variables are fixed under their original
names and the premises assumed. You can still use `fix x` and `assume h: P`
to name them. For a variable introduced only by a rule’s binder, you may
choose another name. For example, `fix a` renames the member introduced
by `subset_intro`, just as it does after `proof (rule subset_intro)`.

## Select a proof method by the task

| Task | Methods to consider |
| --- | --- |
| Introduce logical structure or a witness | `intro`, `split`, `left`, `right`, `witness (t)`, `unique`, `ext` |
| Use evidence directly | `exact`, `rule`, `erule`, `drule`, `assumption`, `refl`, `truth` |
| Change an expression by equations | `subst`, `rewrite`, `simp` |
| Search with simplification and rules | `auto`, `force`, `fast`, `best`, `fastforce` |
| Perform safe logical decomposition | `safe`, `clarify`, `clarsimp` |
| Search intuitionistically | `iprover` |
| Prove an ordinary propositional goal or a registered fixed-width word equation | [`sat`](#propositional-sat-search). Use `(conflicts n)` to bound propositional conflicts and `(work n)` to bound a certified word calculation. You can use both together. |
| Resolve a supplied family of hint rules | `backchain` with `intro:`, often citing a rule set; unification can infer witnesses and leaves unresolved obligations as subgoals. |
| Use classical tableau or superposition search | `blast`, `resolution`; classical or Skolem steps require their actual foundational grades. |
| Reduce a quotient operation to respectfulness | `quotient` |
| Split or recurse over an established interface | `cases`, `induct`, `coinduct` |

Write search bounds after the method name, as in `force (depth 4) (nodes 2000)`.
Supply each bound at most once. The method rejects unsupported options.
For most searches `depth` limits rule applications per branch, `steps`
limits consecutive safe steps on a branch and `nodes` limits states expanded
by best-first search. Both `steps` and `nodes` must be positive. See the
table for the different interpretation used by `resolution`.

In `auto` and `force` a depth limit applies to every search. With a `steps`
or `nodes` limit these methods run only searches that count a requested
quantity. This excludes intuitionistic and tableau search. Preliminary safe
simplification and the linear arithmetic procedure still run.

Within `auto` and `force`, the intuitionistic search is one attempt among
several, with a small allowance of search steps of its own (2,000 at each
node of the simplifying search, 20,000 together, and 20,000 as the last
resort): a spent allowance refuses that attempt and the other searches go on,
where the same search run alone as `iprover` may use all the steps the theory
has. A search that runs long without a proof says so in its refusal; name the
facts it needs, or give a smaller `depth`.

| Method | Bounds | Searches run under a stated `steps` or `nodes` |
| --- | --- | --- |
| `auto` | `depth`, `steps` | `steps`: simplifying and depth-first |
| `fast`, `fastforce` | `depth`, `steps` | depth-first |
| `force` | `depth`, `steps`, `nodes` | `steps`: simplifying and depth-first; `nodes`: best-first |
| `best` | `depth`, `nodes` | best-first |
| `safe`, `clarify`, `clarsimp` | `steps` | safe steps |
| `iprover`, `backchain`, `blast` | `depth` | — |
| `resolution` | `steps`, `nodes` | superposition: `steps` given clauses, `nodes` retained clauses |

Datatype case analysis differs from splitting an arbitrary proposition: the
latter may need excluded middle. Neither a method's familiar name nor a
successful search hides the foundational requirements of the theorem it builds.

### Arithmetic, algebra and computation

These methods produce kernel proofs from visible registered laws. Import the
law owners and explicitly chain the local facts needed by a calculation.
The evaluation methods are the exception: the laws with which `evaluate` and
`compute` certify closed arithmetic on literals, and the instances they are
read at, come from the whole loaded ancestry.

| Method | Intended fragment |
| --- | --- |
| `ring` | Polynomial equations, additive normalisation and noncommutative word products where the available laws support them. |
| `field` | Equations in a commutative field with quotients and inverses, by clearing denominators; a denominator that no fact or law shows nonzero is left as a subgoal. |
| `bitwise` | Boolean-ring identities for `AND`, `OR`, `XOR` and `NOT`; unsupported operations remain atoms. |
| `smt` | Ordinary equality and linear-arithmetic constraints, registered array/string fragments and machine words of a numeral width, through the extracted SMT engine; see [SMT search](#smt-search-on-ordinary-goals). Words that only the registered word profile reads are proved by `sat`. |
| `evaluate` | Closed arithmetic and comparisons on numerals, casts, supported recursive numeric operations and bit operations. |
| `compute` | Closed computations over data through the function, selector, instance and case equations of the constants met. |
| `certify` | Goals answered by a registered certified search: an untrusted search proposes a certificate and the registered checker must accept it; see [certified search](theories.md#certified-search). |
| `arith` | Linear arithmetic over natural numbers, ordered rings and fields, with an `omega` fallback for discrete orders. |
| `omega` | The discrete linear integer/natural fragment, including `div` and `mod` by numerals. |
| `sep` | Entailments `P ⊢ Q` of a registered separation logic, by cancelling atoms; see [separation entailments](#separation-entailments). |

`ring` recognises algebraic laws by their statements. It treats
uninterpreted subterms as atoms. Where a registered or supplied law establishes
`m • 1 = 0` and m evaluates to a numeral, coefficient arithmetic is modulo m.
This proves polynomial identities modulo the characteristic; it is not a
procedure for every identity that happens to hold as a finite function.

A big operator such as `Σi ∈ s. f i`, `Σx ← xs. f x` or `∏i < n. f i` is an
atom, but two applications of one operator to the same range are one atom
when their bodies are equal as polynomials in the same structure, so
`(Σi ∈ s. a ⋅ f i ⋅ g i) = (Σi ∈ s. f i ⋅ (a ⋅ g i))` is proved by `ring`
without a termwise congruence step. The bodies, nested operators included,
are normalised under their binders, and the congruence of abstraction and
application carries each normal form back to the operator in the kernel
proof. This second reading happens only when the goal is otherwise refused
and its difference contains such a pair of atoms. Bodies that differ, and
operators over different ranges, remain distinct atoms.

`field` writes `x / y` as `x ⋅ y⁻¹`, brings inverses down to inverses of
factors, multiplies both sides by the product of the denominators' largest
powers, and leaves the remaining polynomial identity to `ring`. Every inverse
law it uses, and `x ≠ 0 ⇒ x ⋅ x⁻¹ = 1` for each denominator, comes from the
registered `[algebra]` laws, so `0⁻¹ = 0` is never mistaken for a cancellation.
To prove `f ≠ 0`, Graded looks for a premise or chained fact `g ≠ 0`
where `g` is `f`, `-f` or a monomial containing `f` as a factor. For a closed
denominator it can use a registered law, for example that positive numerals
are non-zero in an ordered domain. In an arbitrary field, `2 ≠ 0` remains
a proof obligation. Each unresolved denominator gives a subgoal `f ≠ 0`.
As with `ring`, an equation among the goal's facts, such as `c = 0` chained
with `using`, is used as a rewrite when the cleared sides are not already one
polynomial.
This [field example](../../tests/automation/ring/test_field.ml) passes
the remaining subgoal to `arith`.

```text
lemma positive:
    fixes α : {linear_ordered_field}
      and x : α
  assumes 0 < x
    shows x / x = 1
using assms
by (field; arith)
```

`bitwise` likewise uses the Boolean-ring laws it can certify and reports the
normal forms when they differ. Its normal form has a bounded monomial count.
Its identities hold at every word width, as for the masks and exclusive-or codes
of [`Logic.SMT.Bitwise.Examples.Examples`](../../src/mathematics/Logic/SMT/Bitwise/Examples/Examples.grd).

`evaluate` performs certified arithmetic on binary digits rather than expanding
large numerals into successor chains. It computes a function defined by
recursion by its equations, while a `def` stays opaque unless its owner
registers the definition as an algebra law, as `declare multiply.def [algebra]`
does for the AES byte product; the refusal names such definitions.
Finite-characteristic carriers reduce values modulo their certified
characteristic. For a quotient `q` and remainder `r`, the registered laws
establish `d ⋅ q + r = n`. For natural numbers the bound is `r < d`.
For Euclidean division in an ordered ring such as the integers, the
remainder is non-negative and strictly less than the absolute value of the
divisor. Registered image and injectivity
laws can carry evaluation through operations such as machine-word extraction.
Closed Boolean tests such as `x == y` and `x ≤? y` are decided through their
reflection laws, by comparing the values in binary. The
simplifier's `literal_comparison` and `literal_arithmetic` procedures expose
related decisions without requiring a separate evaluation call.

`compute` evaluates only what pattern matching demands. It can skip an
untaken branch and reuse the theorem for a shared computation.

- `compute add: facts` supplies unconditional pattern equations within
  the permitted grade. Each variable must occur on the left, except that
  a local fact may also mention fixed goal variables. Other selectors,
  including `only:` and `del:`, are unavailable.
- `(limit n)` bounds certified rewrites. The default is five million.
  The request’s work and stack limits still apply.
- `(opaque t)` keeps an operation folded. Only `add:` equations can reduce
  its applications, and computation does not inspect their arguments.
  Repeat this option to protect several operations.

Graded finds a constant’s own equations throughout the loaded ancestry.
These include `fun` and `def` equations, specifications and instance
unfoldings. Other rules, such as simplification lemmas, must be visible
and use constructor patterns. A pattern matching a defined function such
as `append` cannot serve as a constructor pattern. Graded also skips
permutations such as `x + y = y + x`, which would merely reorder the result.
If no equation is available within the goal’s grade, the diagnostic names
the constant.

For `opaque`, specify a function by its constant, operator or an abstraction
applying it to the bound variables. Supply at most its leading parameters.
For example, `(opaque ((-) : ℤ → ℤ → ℤ))` protects integer subtraction
and `(opaque (λx : ℤ. -x))` protects negation. This lets a symbolic
computation retain `x - 2` without exposing the representation of integers.
With an opaque operation Graded skips the final simplification of logical
constants, so some logical expressions may remain unreduced.

A specification by cases, such as absolute value's
`(0 ≤ x ⇒ |x| = x) ∧ (x ≤ 0 ⇒ |x| = -x)`, computes too: a constant's own
equation may sit below premises about the variables of its left side, and is
used where its premises compute to `⊤`. A premise reached through a class's
superclasses, such as `0 ≤ x` at an ordered ring, is decided at the instance
the dictionary denotes. A supplied fact must still be unconditional.

`arith` and `omega` take no rule sections. Use `using facts by arith` or
`using facts by omega`. They receive those facts and the goal's own premises,
not every ambient fact in scope. A nonlinear subterm is treated as an atom;
quantified hypotheses are not automatically instantiated. The natural-number
reading includes nonnegativity, `Suc` and truncated subtraction. Over suitable
fields, division by a nonzero numeral is handled by scaling with its laws.

`omega` uses discrete-order laws and numeral quotient/remainder specifications.
Registered conditional equations can expose `min`, `max`, absolute values,
comparison conditionals and casts. Large shadows, exhausted limits or a hypothesis outside the readable
fragment can prevent a decision. On refusal, inspect which constraints the
method read and which hypotheses it dropped.

For rational constraints, `arith` first tries a bounded version of the
[simplex solver](../../src/mathematics/Logic/SMT/Linear/Simplex.grd) used by
`smt`. It looks for [weights that combine the constraints into a contradiction](../../src/mathematics/Logic/SMT/Linear/Conjunction.grd).
Graded checks the weights against the original constraints and reconstructs
the proof in the kernel. If this search finds no certificate, `arith` tries
Fourier–Motzkin elimination.

If linear reasoning fails, `arith` tries `omega`. If `omega` finds an integer
solution, `arith` reports that finding. Otherwise it keeps the original
reason for failure. Cancellation and exhaustion of the proof budget stop
both methods. On suitable quantifier-free goals, `auto` and `force` use only
the linear procedure and accept only constructive proofs.

### Separation entailments

Use `sep` to prove `P ⊢ Q` in a [registered separation logic](theories.md#separation-logic).
The method selects the registration and instance from the goal and applies
their laws. For program proofs, register introduction rules with `[wp]`.
Each conclusion must have the form `P ⊢ W e Q` with a constant at the head
of the assertion. Graded indexes the rules by assertion and by the syntax
of the expression `e`.

The method applies matching rules backwards up to its depth bound, then
uses separation logic on the remaining goals. Adjust the rules for one
call with `wp:`, `wp del:` or `wp only:`. To inspect intermediate obligations,
use `sep (stop_after n)`. This follows the first applicable introduction
rule at each step, counting applications across premises in order. Zero
leaves the original goal intact. A positive bound can also expose obligations
inside a separating implication.

A contract registered with `[spec]` or supplied by `spec:` is an entailment
`A ⊢ B`. When the goal needs `B`, the method asks for `A` alongside the
remaining frame. The same applies to locally named recursive hypotheses.
If the precondition contains the later modality, the available resources
must justify it. The trace shows the instantiated resource obligation and
the premises left by the introduction rules.

For proofs that carry a resource under a wand, recover an existential
frame, or combine resources under a later, see the
[separation examples](../../src/mathematics/Logic/Separation/Examples.grd).
The [OCaml verification examples](../../src/libraries/ocaml/Language/OCaml/ProgramLogic/Examples/Automation.grd)
use `sep` to verify a sequence of local reads, pass a value to a primitive,
and apply a guarded call contract while retaining a caller's frame.

The method reads both sides as separating conjunctions of atoms, allowing
for associativity, commutativity and the unit. On the left, a pure atom
`⌜p⌝` becomes an assumption and an existential supplies a fixed witness.
On the right, cancellation determines existential witnesses.

For each atom on the right, `sep` tries to cancel a matching atom on the
left, backtracking where necessary. It can also rewrite atoms on the left
with `[sep]` rules. The option `(depth n)` limits these rewrites on a branch
to `n`, with a default of eight.

Let `F` denote the resources that remain after cancellation. The final
assertion on the right determines the next obligation.

| Assertion | Obligation |
| --- | --- |
| Separating implication `B −∗ C` | `F ⋆ B ⊢ C` |
| Universal assertion `∀ₐ i. G i` | `F ⊢ G x` for a fixed `x` |
| Conjunction `G ∩ H` | Both `F ⊢ G` and `F ⊢ H` from the same resources |
| Later assertion `▷G` | `F' ⊢ G`, where `F'` removes `▷` from guarded atoms and retains closed atoms unchanged |

A separating implication `A −∗ C` on the left consumes matching atoms of
`A` and yields `C`. A non-final `▷G` on the right can cancel `▷A` if
`A ⊢ G`, or `G` itself if `G` is closed. The method first consumes a
persistent atom like any other. If the remaining goal fails, it duplicates
the atom so that it remains available.

Leftover resources can satisfy `true` or supply an existential frame, as
in `P ⋆ Q ⊢ (∃ₐ F. P ⋆ F)`. Otherwise, if the logic allows unit elimination,
the remaining obligation is `F ⊢ emp`.

For pure conditions, the method tries `assumption`, then `simp` with only
the call’s `simp:` sections, then `omega`. Each sees the goal premises and
the pure facts from `P`. Change the order or selection with, for example,
`(discharge omega simp)`. An unproved condition of a law becomes a subgoal.
A rewrite rule with an unproved side condition is skipped. If cancellation
fails, the diagnostic names the unmatched atom, the remaining hypothesis
atoms and the reason each rule failed.

For example, given `twice P ⊢ P ⋆ P` registered with `[sep]`, the method
splits the first atom and cancels the rest.

```text
lemma doubled:
  shows twice P ⋆ Q ⊢ P ⋆ (Q ⋆ P)
by sep
```

### SMT search on ordinary goals

`smt` takes the actual goal and explicitly chained facts. It introduces outer
universal parameters and implications, splits conjunctions, and reconstructs
each supported obligation. Cite named local facts with `using`; ambient facts
are not searched automatically. Import the owners of the operations, notation
and algebraic laws that a proof needs directly.

The SMT engine uses E-matching to instantiate a cited fact `∀x₁ … xₙ. φ`
at terms in the problem. The kernel replays each instance by universal
elimination. For `∀x₁ … xₙ. ∃y₁ … yₘ. φ`, the engine matches only the
`xᵢ` and introduces fresh constants for the `yⱼ` in each instance. The
kernel eliminates each existential at a fresh variable without choice.

Graded instantiates generic lemmas at the types used by the goal and the
other facts. A class law such as `Order.Linear.lift_compare` over
`{decidable_order}` requires an instance at the chosen type. Graded uses
the same class inference as the elaborator. It skips a fact if a bound
variable is applied as a function or occurs under an abstraction or
quantifier inside `φ`. The diagnostic identifies skipped facts.

#### Cases and definitions

The method can translate a function that matches one argument into a case
analysis. The defining equations must hold at `I` and cover each constructor
of that argument’s datatype. All other arguments must be variables. The
right-hand sides must neither call the function nor bind variables.

For example, with `lift True = ⊤ | lift False = ⊥`, the engine reads
`lift b` as `if b then ⊤ else ⊥`. Citing `lift_drop[of c]` links `drop c`
to `c`. The kernel reconstructs the result using the constructor cases
and defining equations.

On a type with two nullary constructors the engine treats a case expression
as a conditional. The condition tests for the first constructor. The
kernel replays simplifications such as reducing `(if b then 1 else 2) = 2`
to `¬b` by cases on `b`. When the goal allows `C` and an
[SMT-LIB vocabulary](theories.md#smt-lib-vocabulary) is registered, Graded
automatically uses its law linking `drop c` to `c`.

For a definition `c = λx₁ … xₖ. b` at grade `I`, the method can unfold
applications to at least `k` arguments if `b` contains no binders and the
application mentions no bound variable of a fact. It substitutes the
arguments and reduces any redex at the head. For example, `p && q` becomes
a case analysis on `p`, and `let x = a in b` substitutes `a` for `x`.
The kernel uses congruence and β-conversion to replay the unfolding.

The following definitions remain opaque.

- An unfolding that would add more than eight new terms per variable,
  constant, abstraction and application in the original expression.
- Recursive definitions and definitions that inspect a type’s representation,
  such as set membership and record selectors.
- Definitions requiring a stronger grade.

A cited defining equation `∀x₁ … xₙ. f x₁ … xₙ = r` also applies at the
first eight ground applications of `f`.

#### Reconstructing the result

For an ordinary goal `G`, the engine seeks a refutation of `¬G`. If the
registered order laws decide a comparison or equality, the kernel can
reason by cases on `G ∨ ¬G`. Decisions for negations, conjunctions,
disjunctions and implications follow from decisions for their components.

For other goals, such as equality at an arbitrary type, Graded tries to
derive `G` by forward reasoning from the premises and the lemmas of the
refutation. It can split disjunctive premises and comparisons decided by
arithmetic laws. If a case remains open, reductio requires a bound allowing
`C`. At `I` the diagnostic names the lemma where forward reasoning stopped.

An existential goal `∃x₁ … xₙ. φ` is proved by ∃-introduction at closed
witnesses read from the solver's model of `φ` with the cited facts: a numeral
for an arithmetic variable, a truth value for a proposition, or a ground term
of the problem for a variable of another type. The instance of `φ` at the
witnesses is then proved as any other obligation, and the goal has that
proof's grade. A witness that would depend on a free variable of the goal is
not found this way. The search for a model draws on the same allowance as the
searches of a case split, so together they take at most the `work` below.

For a larger problem, `by (smt (work 10000000))` sets the engine search's
allowance of extracted steps, one million by default. The argument must be
positive; omitting it preserves the default.

The surrounding caller's search/work limits and cancellation remain in force,
so this option cannot increase an MCP request's `maxSteps` allowance.

#### Work limits for source files

Each theory has a shared search allowance. In the absence of an explicit
request, each declaration that may search contributes one million steps.
Imports, headings, the opening of contexts or scopes, and method or OCaml
registrations contribute none. One declaration can use steps left by others.

Before checking starts, Graded also counts valid literal options in proofs
and method definitions. These are `smt (work n)`, `sat (work n)`,
`simp (work n)`, `compute (limit n)`, `certify (limit n)`,
`certify (work n)` and supported `(steps n)` and `(nodes n)` bounds.
Each adds its stated amount, up to 100 million steps for the whole theory.
Invalid options, repeated executions and imported method bodies add nothing.
An exhausted allowance produces a resource diagnostic naming the options.

One method call may spend at most one million steps, plus what its own
options request. A call that cannot finish, such as a search for a statement
more general than meant, therefore ends with a resource diagnostic after its
own allowance and leaves the rest of the theory's allowance to the other
declarations. The steps of a method macro's call are those of the calls in
its script, each with its own allowance.

Cancellation, memory limits and enclosing work limits still apply. Private
MCP experiments use the caller’s `maxSteps`.

#### Supported SMT fragments

| Fragment | Supported reasoning | Checked examples |
| --- | --- | --- |
| Typed equality | Congruence for arbitrary typed and curried functions; equalities, disequalities and Boolean branches. | [Functional address translation and alias feedback](../../src/mathematics/Logic/SMT/EGraph/Examples/PageTables.grd), [intersecting function cycles](../../src/mathematics/Logic/SMT/EGraph/Examples/Congruence.grd). |
| Equality with linear arithmetic | Checked ordered arithmetic and shared scalar equalities on the same Boolean trail. The available operations and laws determine the readable carriers. | [Aliased region boundaries](../../src/mathematics/Logic/SMT/Examples/Layouts.grd), [layout and resource-admission constraints](../../src/mathematics/Algebra/LinearInequalities/Tableau/Examples.grd). |
| Products | Products of two terms over the rationals and the integers, read as monomials: signs of products and squares, zero products, and bounds on a product from bounds on its factors. | [Signs of products](../../src/mathematics/Logic/SMT/Nonlinear/Examples/Signs.grd), [bounds on products](../../src/mathematics/Logic/SMT/Nonlinear/Examples/Bounds.grd). |
| Quantified facts | Cited universal facts, instantiated at terms of the problem by E-matching and decided with the other fragments: group laws, transitivity, monotonicity, sortedness and guarded rules. A fact whose universal prefix is followed by existentials gives each instance fresh witnesses. An instance at a term that the problem does not contain must be cited. | [Group identities](../../src/mathematics/Logic/SMT/Quantifiers/Examples/Groups.grd), [order laws](../../src/mathematics/Logic/SMT/Quantifiers/Examples/Orders.grd) and [access rules and price limits](../../src/mathematics/Logic/SMT/Quantifiers/Examples/Rules.grd). |
| Datatypes | Constructors of lists, optional values, finite enumerations and trees: equal constructions have equal fields, different constructors never meet, no value is a proper part of itself, and a value of a datatype whose constructors have no fields is one of them. | [Stacks](../../src/mathematics/Logic/SMT/Datatypes/Examples/Stacks.grd), [table lookups](../../src/mathematics/Logic/SMT/Datatypes/Examples/Lookups.grd), [a traffic signal](../../src/mathematics/Logic/SMT/Datatypes/Examples/Signals.grd), [binary trees](../../src/mathematics/Logic/SMT/Datatypes/Examples/Trees.grd). |
| Total functions at an index type with decidable equality | Read after write, guarded reads at other indices, semantic index aliases, nested writes, overwrite, independent-write commutation and restoration, at indices such as naturals, Booleans, integers, machine words and any type with decidable equality. Linear arithmetic can prove separation guards for natural and integer indices; Boolean indices use their checked finite equality. | [Descriptor-table updates](../../src/mathematics/Logic/SMT/Arrays/Examples/Descriptors.grd), [the registered array profile](../../src/mathematics/Logic/SMT/Arrays/Refutation.grd). |
| Machine words | Words of a numeral width read as bit-vectors: literals, `NOT`, `AND`, `OR`, `XOR`, negation, addition, subtraction, multiplication, remainder, signed remainder and shifts by a word or a numeral. Graded also recognises `divide_or_ones`, `signed_quotient` and `signed_modulo` with [SMT-LIB semantics](../solvers.md). Ordinary word division remains opaque. Bit-blasting lemmas and word rewrites replay at the source words, and the interface's decision of word equality decides their equations at grade `I`. | [Hash buckets](../../src/mathematics/Logic/SMT/BitVector/Examples/Hashing.grd). |
| Finite Unicode words | Bounded nested prefix/suffix cancellation and checked alias chains, splitting equal records at proved equal header lengths, zero-length emptiness, equality-to-length transport and bounded exact append lengths. | [Symbolic text framing](../../src/mathematics/Logic/SMT/Strings/Examples/Framing.grd). |

The array, finite-word and machine-word operations are enabled by explicit
checked [solver interfaces](theories.md#checked-solver-interfaces). Import
`Logic.SMT.Arrays.Refutation` for the update profile of total arrays,
`Logic.SMT.Strings.Reflection` for the Unicode-word profile, or
`Logic.SMT.BitVector.Theory.Reflection` for machine words. These imports do
not replace direct imports of the operations and notation used in a statement.
For word equations, `sat` uses the fixed-width profile in
`Logic.SMT.BitVector.Compilation.Counterexamples` to transfer results
back to the original goal.

For example, prefix cancellation needs no checker or certificate syntax:

```text
theory Payloads where

open import Data.List.Basic
open import Data.String.Basic
import Logic.SMT.Strings.Reflection

lemma payload_unique:
    fixes prefix left_payload right_payload : string
  assumes prefix ++ left_payload = prefix ++ right_payload
    shows left_payload = right_payload
using assms
by smt
```

The array registration `total_arrays` applies to total functions of type
`ι → ε` whose index type `ι` has decidable equality, such as `ℕ`, `bool`, `ℤ`
and machine words. A store carries the decidable equality its index type was
elaborated with, and the update laws are instantiated at it. A function whose
index type has no decidable equality, such as an observer of whole arrays,
stays an uninterpreted function. The registration does not turn a finite
`Data.Array` into an unbounded function or remove its bounds.

The kernel reconstructs equality explanations, arithmetic conflicts and
Boolean refutations. Array and string reasoning uses proved source laws.
Word normalisation and evaluation also produce proofs. At grade `I` a
positive equality needs a constructive derivation. Refuting its negation
alone does not generally suffice.

The SMT engine and checker, SAT search and bit-vector compiler come from
Graded programs exported to [OCaml](../../src/automation/solvers). The
bit-vector compiler builds circuits for variable and masked shifts,
multiplication, division, remainder and systems of word equations with
shared inputs. Code generation tests regenerate the implementations and
interfaces and compare them with the repository versions.

Handwritten OCaml translates goals, selects profiles, manages resources
and handles parts of certificate translation and replay. Neither that code
nor the exporter, generated code or OCaml runtime belongs to the trusted
kernel. The reconstructed proof must match the original signature, variables,
hypotheses, grade and goal. The [contributor guide](../contributing.md#generated-solver-boundary)
lists the generated artefacts and the tests that check them.

Soundness of a successful proof does not imply complete search. Linear
arithmetic does not supply complete integer reasoning. Two arrays that an
extensionality lemma equates are first proved equal pointwise, at a fresh index;
an extensionality lemma that remains chooses its witness classically, and is used
only where the goal's grade admits `C`. The string fragment is not a general
word-equation or regular-language decision procedure.

A candidate model belongs to the solver's abstraction, so refusal does not
refute the original claim. Unsupported syntax or bounded search can also
prevent a proof. Input, coefficient and certificate sizes are bounded, and
work, memory and cancellation limits apply throughout. Cancellation and
resource exhaustion propagate rather than selecting a fresh method alternative.

### Propositional SAT search

`sat` takes the ordinary goal, its premises and the facts explicitly chained
with `using`. It builds the propositional problem internally and checks the
generated native solver's certificate through kernel inferences:

```text
lemma conjunction_order:
  shows p ∧ q ⇒ q ∧ p
by sat

lemma (at grade C) sat_excluded_middle:
  shows p ∨ ¬p
by sat
```

Deterministic constructive reasoning retains grade `I`, as in the first
example. SAT also stays constructive for combinations of decidable Boolean
observations and equality between Boolean values: it derives each decision
from checked datatype cases and the visible defining equations. For example,
with `Data.Boolean.Basic` imported, `lift b ∨ ¬lift b` is proved by `sat` at `I`.
The same mechanism works for any two-constructor enumeration whose visible
observation computes to true or false on each constructor; an arbitrary
predicate on that enumeration remains undecidable. Ordinary equality is also
decidable when a registered equality test resolves at the carrier, including a
class dictionary explicitly available in the goal. Its checked reflection
law transports the Boolean decision back to the original equality, and its
actual grade is preserved. Other classical steps require a bound admitting
`C`, so `sat` cannot silently prove arbitrary excluded middle at `I`.
Higher-order subterms and quantified propositions inside atoms remain opaque.
The generated native search does not perform first-order equality reasoning or
instantiate quantified assumptions.

For an existential over finite tables of propositions, enumeration values or
bounded naturals, `sat` can extract a witness from a native model and check
it by computation. For instance, if `r` is a natural numeral, `c 3 < r`
restricts the entry `c 3` to a finite range.

Boolean circuits need no unfolding first. A local definition
`let x = v in b` of a signal, a proposition or a Boolean value, is clausified
at a fresh variable defined as `v`. A signal bound once and used many times is
therefore never copied, and the definition is discharged at the end by
instantiating the variable at `v`. A Boolean operation under a reflection such
as `lift`, for example `&&`, `notb`, `XOR` or `if … then … else …` on `bool`,
is defined by the clauses of its truth table over the reflections of its
arguments. The table is computed from the operation's visible equations, once
for each distinct application. A circuit is therefore encoded in proportion to
its size. A binding of any other value, such as a record of signals, is
substituted. A Boolean term that is not a gate, such as a projection of that
record, is first computed to weak-head normal form.

For this example, use `open import Data.Boolean.Basic` and
`open import Function.Basic`. The latter supplies the `let` notation.

```text
lemma chain:
  fixes x y z : bool
  shows lift (let a1 = x && y || z in
    let a2 = a1 && notb (a1 && x) in
    let a3 = a2 && notb (a2 && x) in
    notb (a3 && x))
by sat
```

Both readings follow the equations, never a declaration name. A *binder* is any
constant whose visible equation is `c a f = f a`, as `let_in` is. A *gate* is
any constant with at most four arguments of the enumeration, possibly after
closed parameters such as a class dictionary, whose reflection computes on
every row of constructors. Both hold at `I`.

When the propositional abstraction is satisfiable, `sat` refuses and prints the
candidate model as the literals it makes true over the goal's own atoms, for
example `sat: the propositional abstraction has a candidate model: ¬p, r, s, ¬q`
for `((p ∧ q) ∨ (r ∧ s)) ⇒ (p ∧ r)`. Atoms are opaque, so the model need not be
a countermodel of the goal itself. When the search reaches its conflict limit
without an answer, the refusal names the limit, for example
`sat: native search found no answer within its limit of 10000 conflicts; raise
it with sat (conflicts n)`.

`sat (conflicts 10000)` bounds the conflicts of the generated propositional
search; ten thousand is the default. A limit of zero still runs loading,
initial unit propagation and the lucky phases, which refute or satisfy many
problems without a conflict. For a registered word equation or an equality of
zero observations, `sat (work 10000000)` instead sets the positive aggregate
compilation, native-search, certified-computation and kernel-reconstruction
allowance of the word route. The two controls are independent, so
`sat (conflicts 10000) (work 10000000)` configures both: `work` does not raise
the conflict limit, and `conflicts` does not enlarge word compilation. If the
word route refuses normally, the propositional fallback retains its configured
conflict limit. Caller search/work bounds and cancellation remain authoritative
over both routes. `sat` and `smt` both accept `(work n)`, and each `work` option
also raises the step allowance of the theory that contains the proof by its
amount, up to one hundred million steps in all. That allowance bounds
clausification, circuit expansion, propositional search and replay on both
routes, since every step of the search charges it, so a large circuit proved by
the propositional route may need `sat (work n)` even though it needs few
conflicts.

The word route compiles registered equality and zero observations. Its
arithmetic is machine-word arithmetic: multiplication keeps the low word,
unsigned division by zero returns quotient zero and the dividend as remainder,
and signed division rounds towards zero, with the same zero-divisor convention
and a remainder carrying the dividend's sign. The most-negative value divided
by minus one wraps to itself with remainder zero. An unmasked shift by at least
the data width produces zero; a masked shift applies the explicit certified
modulus in the source expression. A finite list of focused word equalities can
be compiled with a negated conclusion over one shared input environment. This
is not an arbitrary quantified word formula, word-order, disequality, or
model-query procedure. Zero-width bitvectors keep their existing meaning.

Preparation, native execution and reconstruction share the request’s work
allowance and cancellation. A model of the abstraction need not refute the
original claim. A model, an unknown answer or an invalid certificate cannot
prove the goal. Cancellation and resource exhaustion stop the method without
trying a new alternative.

The tactic runs the OCaml export of the
[CDCL engine](../../src/mathematics/Logic/Propositional/SAT/CDCL/Solver.grd).
Its `solve_within` function limits conflicts and submits each candidate
to the [certifier](../../src/mathematics/Logic/Propositional/SAT/Certify.grd).
In the checked source, `Unsat` carries an accepted LRAT refutation and
`Sat` carries a model of the input. The
[completeness theorem](../../src/mathematics/Logic/Propositional/SAT/CDCL/Completeness.grd)
shows that `solve_within` decides every well-formed input given enough
search steps and a sufficiently high conflict limit. The tactic also has
a work allowance for the whole request. Raising the conflict limit alone
does not increase that allowance. The kernel checks the proof before
accepting a refutation.

The checked [SAT examples](../../src/mathematics/Logic/Propositional/SAT/Examples/Protocols.grd)
include symbolic interrupt arbitration and Peterson's two-thread mutual
exclusion invariant over separate sequentially consistent reads and writes.
The latter proves safety of the stated transition model, without a liveness or
weak-memory claim. The checked
[eight-bit ALU](../../src/mathematics/Logic/Propositional/Circuit/ALU.grd)
uses `sat` for its complete one-hot decoder and for its symbolic word
datapaths and flags before composing the full netlist refinement theorem.

## Method macros

A macro gives a repeated proof strategy a name. This example from the
[macro tests](../../tests/backwards/test_method_macro.ml) tries one
arithmetic method and then another if the first fails.

```text
method smart = arith | omega
```

A macro body uses the ordinary method language: `;`, `|`, `try`, `repeat` and
parentheses. Ordinary tactic failure can select an alternative; cancellation
and resource exhaustion are not tactic failures and do not authorise starting
a new alternative with a fresh allowance.

Macros take no arguments and cannot refer to the calling proof's local terms.
A call may give a macro parenthesised options of a word and a count, such as
`(work n)` or `(limit n)`; they are added to every call of its script, which
reads them as its own, so `lp (work 20000000)` runs
`certify rational_programmes (work 20000000)`. Such an option adds nothing to
the theory's step allowance, which counts only the options of built-in calls.
Chained facts reach their first calls just as if the script were written there.
Names explicitly cited in the script resolve where the macro was declared;
ambient automation registrations come from the calling theory. A local fact
with the same label does not replace the declaration's cited fact.

A macro follows ordinary namespace/import rules, cannot call itself and cannot
reuse a built-in method name. A body consisting solely of `Module.value`
denotes an [OCaml method](../embedding.md#proof-methods-in-ocaml); parentheses
around a qualified call distinguish a script alias. When all alternatives
fail, diagnostics identify the macro and the individual reasons.
