# Theory structure

A theory groups definitions, notation and proofs under a single name. This
chapter explains how to choose imports and organise the scope of
[types](types-and-data.md) and [definitions](definitions.md).

## A file and its identity

A file begins with `theory Qualified.Name where`. The qualified name must match the path under the configured theory root.
For example, `Data.List.Basic` belongs at `Data/List/Basic.grd`. The theory
continues to the end of the file. Each nested `namespace`, `context` or
`locale` closes with its own `end`.

Imports form the opening block, before headings or declarations. This makes a
file's dependencies visible without reading its proofs. Separate that block
from the rest of the theory with a blank line. A later `import` is rejected.

The tools begin with the built-in `Foundation`. If the root supplies
`Prelude.Prelude`, theories outside `Prelude` also import it implicitly. A
source root without that theory has no library prelude. A root that is a
[library](../libraries.md) takes the prelude from the library owning
`Prelude`, usually the mathematics library it requires, and may import only
from itself and the libraries it requires. This distinction matters
when moving an example from a library file into an isolated scratch context.

## Choose what an import does

Loading a theory and opening its namespace are separate operations:

| Form | Effect in the importing theory |
| --- | --- |
| `import A` | Make A's exported interface available under qualified names. |
| `import A as B` | Also allow the local qualifier `B`. |
| `open import A` | Load A and open its exported names and notation. |
| `open A` | Open a namespace already available in the context. |
| `import A public` | Re-export A as part of this theory's interface. |
| `import A as B public` | Re-export A; keep the alias B local. |

Opening a namespace brings its short names and notation into scope. A plain
`import` makes qualified names available. If two opens provide the same short
name, using that name produces a diagnostic listing both qualified names.
Opening a namespace that does not exist is an error.

An alias never hides a canonical name. Graded looks for an exact match first
and expands a leading alias only if that fails. For example, in
`theory Optimisation.Integer.Model`, the declaration
`open import Optimisation.Basic as Optimisation` lets `Optimisation.x`
refer to `Optimisation.Basic.x`. The name `Optimisation.Integer.Model.y`
still denotes the current theory’s own `y`.

Use `public` deliberately. In the mathematics library it belongs in directory
umbrellas, whose job is to collect interfaces. For example,
[Algebra.BigOperators.BigOperators](../../src/mathematics/Algebra/BigOperators/BigOperators.grd)
contains public imports such as:

```text
import Algebra.BigOperators.FiniteSet public
import Algebra.BigOperators.List public
```

Opening the umbrella opens the interfaces it re-exports, including their
public imports. Private imports remain private. Import the owner of each fact,
instance, notation or automation registration your theory uses. See
[the library style guide](../library/style.md).

## Visibility and logical ancestry

A dependency can contribute to the kernel signature without being a visible
source interface. Imported theorems can mention constants from their owner's
private imports, so the checker must load that ancestry and preserve its
nominal declaration identities.

This does **not** make all facts or registrations in that ancestry available.
Facts, constructor rules, instances offered to elaboration, simplification and
algebra rules, bundles, locales, methods and ML modules follow the exported
interface. Loading a private dependency is not a substitute for importing it.

This distinction has three consequences.

- A loaded constant, type, type alias or class can be known by its canonical
  name even when the associated facts and instance evidence are hidden.
- Instance coherence is checked across the loaded ancestry. Hiding an instance
  behind a private import does not permit a conflicting second instance, and
  resolution refuses an instance whose necessary interface is hidden.
- Computation can use equations and laws from the loaded ancestry.
  `compute` unfolds a constant using its own equations. Both `evaluate`
  and `compute` certify closed arithmetic using the registered algebra
  laws for numerals. You need no extra import just to compute a literal.

The checker often names the missing owner. When an induction rule, instance
or arithmetic law is unavailable, first check whether you have imported its
owner directly.

An unbound term name may instead be inferred as a variable. The
`term.hidden_constant` warning points out a plausible intended constant. Fix a
variable explicitly when shadowing is intentional; import and qualify the
constant otherwise. In a proof's local claim (`have`, `show`, `obtain`,
`assume` and the like) the same misreading is an error, raised before the
claim's proof runs: a claim more general than meant would otherwise let its
proof search until the theory's allowance is spent. The error considers only
constants of the theory's loaded ancestry and unopened imports, so whether a
claim is accepted depends on the theory's imports alone. Declare a variable
meant to share the name in the claim's `for` clause. A name already in scope, such as the selector of a
structure field, is that constant and never a variable unless a binder such as
`fixes` declares one; an elaboration failure that mentions such a selector
says so. Graded reads a locale name used as a term in a statement
as a variable and reports `term.locale_name`. Put the lemma in the locale's
context, or compose a locale whose named parents are the instances it needs.
Workspace suggestions come from theories Graded has already checked and
exclude dependants of the current theory. Follow the diagnostic by adding
the necessary import explicitly.

## The prelude is an ordinary dependency

The library prelude supplies tuples and their patterns, natural-number syntax,
binary numerals, operation and order classes, well-founded relations and the
constructive recursion infrastructure. Its names are opened beneath explicit
opens and declarations, which take precedence.

Richer mathematics is still imported normally. Arithmetic methods recognise
registered laws by their statements; they do not obtain a ring or field merely
because its type has a familiar name. The prover's library-specific bindings
are confined to the prelude, so other subject namespaces can be reorganised
without adding theorem-specific cases to the implementation.

## Namespaces, headings and bundles

`section`, `subsection` and `subsubsection` make a document outline without
changing logical scope. `namespace Name where … end` qualifies declarations.
A namespace normally starts with an uppercase letter; a declared type's
namespace can also be opened, for example `namespace tree where`, to place
operations beside generated names such as `tree.case`.

`lemmas name = facts` gives a collection of existing facts a public name.
It does not assert another proposition. Bundles serve a different purpose:
they package notation and automation for local activation.

| Scope operation | Lifetime |
| --- | --- |
| `context includes B where … end` | Activate B inside that block without adding a namespace or opening a locale. |
| `include B` inside a proof | Activate B in that proof's local context. |
| `include B` inside a namespace or context | Activate B until the matching `end`. |
| `hide notation name` | Hide that notation in the current scope. |

A theory-level `include` is rejected: it would have no enclosing block to close
its effects. Put optional or conflicting mathematical notation in a bundle,
then activate it around the declarations that use it. The
[notation chapter](notation.md#scope-and-round-trip-printing) explains why the
printer's scope matters too.

## Locales: mathematics with named parameters

A locale groups definitions and theorems under explicit parameters and
assumptions. An interpretation supplies parameters and proves the assumptions;
only then does it transport the locale's facts.

This excerpt comes from the
[locale tests](../../tests/frontend/test_locale.ml), whose base
provides `nat`, `Zero` and `Suc`:

```text
locale Offset = fixes n : nat where
  def successor : nat where successor = Suc n
  lemma computation [simp]: shows successor = Suc n
    by (exact successor.def)
end
```

`successor` depends on the fixed `n`; the locale has not selected a distinguished
natural number. `context Offset where … end` reopens the locale, and facts
added later propagate to its existing interpretations. Locale declarations
shadow the opens and aliases in force where a locale is opened.

Locales can compose named parents, as in
`locale Pair = Left: Assumed p + Right: Assumed q + …`. Each parent's assumptions
remain obligations. `interpretation` creates a concrete or generic view;
`sublocale` proves that one locale's context supplies another's
([below](#sublocales)). Neither is a textual renaming of unproved facts.

Within a locale, use a relative name to cite a fact at the current
parameters. In `Offset`, for example, `computation` refers to the theorem
for the current `n`. To apply it at another argument, cite
`Offset.computation`. The exported theorem quantifies over the parameters
and takes the locale’s assumptions as premises.

For nested interpretations, use the corresponding prefixes. If `Logic`
contains an interpretation called `Deep`, use `Logic.Deep.double_eq` for
its fact and `Logic.Deep.double` for its term. After `open Logic.Deep`,
`double_eq` and `double` refer to those same instances. The usual rules
apply to short names. Declarations in an enclosing namespace take precedence
and conflicting names from several opens are ambiguous.

A sublocale belongs to the locale it interprets into, wherever it was
declared. A path of sublocales therefore reaches a definition or fact of
any imported theory, even when a theory you do not import declared part of the
path. Suppose `Logic.Deep` interprets `Middle`, whose sublocale `Inner`
interprets `Base`, and another theory defines `extra` in `Base`. If you import
`Logic` and that theory, `Logic.Deep.Inner.extra` names `extra` at the
instance. You do not need to import the theory that declares `Inner`.
Global interpretations are different: those that no import makes visible
stay hidden.

### The header

Declare every parameter with `fixes` in the order in which interpretations
will supply them. Graded infers omitted types from `fixes` and `assumes`.
An assumption may refer only to fixed parameters or names already in scope.
Graded reports `elaboration.unknown` at the first undeclared name.

Assumptions see the same parent definitions, notation and labels as the
body. They take precedence over outer names, but fixed parameters take
precedence over them. Here `shifted` denotes the parent’s definition at
`x` and `Low.shifted` names the same constant via a label.

```text
locale Pointed = fixes x : nat where
  def shifted : nat where shifted = Suc x
end
locale Above = Pointed x + fixes x y : nat assumes above: y = shifted
locale Labelled = Low: Pointed x + fixes x y : nat assumes above: y = Low.shifted
```

Graded determines parameter types before interpreting the parents. Give a
parameter an explicit type if inference needs a parent's definition. Graded
also reads every parent's arguments in the surrounding scope, before
opening any parent.

An `interpretation` or `sublocale` in the body may depend on assumptions in
the header. Its prefix therefore becomes available only in the body.

### Type parameters and class dictionaries

An interpretation supplies term parameters in order. Class dictionaries are
implicit, resolved at the types determined by those terms. If that leaves a
type undetermined, use explicit bindings after the locale name:

```text
interpretation Higher: Transform [types α = α → α] (λx. x) by truth
```

This is an excerpt from the same test file, where `Transform` has already been
declared. `[types α = …]` names a parameter of the locale on the left and a type
in the caller's context on the right. Multiple bindings use commas. Repeated
or unknown parameter names, or disagreement with argument types, are errors.
Caller type variables remain fixed; a binding does not authorise guessing a
dictionary.

An interpretation may remain generic over classed types by placing a `for`
clause after its arguments. The class constraints are then in scope while
reading those arguments and proving the interpretation. Transported facts are
quantified over their dictionaries, so one interpretation can serve different
instance types. Every stated constraint must be used. Sublocales use their
locale's existing class context and do not take a `for` clause.

A definition inside a locale may also have operation-specific class constraints.
Its dictionaries precede the locale's term parameters in the underlying
constant; ordinary notation infers them at each use. Locale parameters and
class dictionaries have distinct roles even when both disappear from printing.

### Grades and temporary reasoning

Interpretations and sublocales prove their obligations constructively by
default. An explicit bound belongs immediately after the keyword, for example
`interpretation (at grade C+Cc) Name: Locale … by …`. It applies to that proof
and to the interpretation's arguments, whose support it must admit even where
the obligation does not mention them, but not to any later declaration.
Transported theorems keep their actual grades. As for a statement, a bound above
both the grade the obligation's proof records and the support of the arguments
is reported as `statement.excess_grade`. A locale composition admits the support
of its parents' arguments in the same way.

### Sublocales

A `sublocale` is an interpretation written inside an open locale or `context`
block, whose arguments are typically built from that locale's parameters and
whose proof may use its assumptions. It has the form of an interpretation without a `for`
clause, `sublocale (at grade G) Prefix: Locale arguments`, followed by `by` or
`proof … qed`, and the prefix names the view as an interpretation's does.
Its proof starts from the open locale's assumptions, whether or not it uses
them, and the theorem it proves is exported under those assumptions. A
sublocale outside a locale context is rejected.

Where an interpretation fixes one instance, a sublocale makes the surrounding
locale itself an instance of the other: the facts of the other locale, those
it has and those added to it later, are transported to the surrounding
locale's context, exported under its parameters and assumptions. A cycle of
sublocales is rejected. A sublocale takes its class constraints from the
locale it names, so it has no `for` clause.

```text
context TopologicalVectorSpace where
  /// The vector carrier supplies the algebraic interface for finite interpolation.
  sublocale Interpolation: ConvexSpace V plus z act
    by (rule Module.structure)
end

context ComplexModulus where
  /// Complex modulus is a submultiplicative ring seminorm.
  sublocale Seminorm: RingSeminorm (norm sq : complex α → α)
    using modulus_ring_seminorm
    by auto
end
```

These are from `Topology.Interpolation` and `Topology.Metric.Complex`. The
facts of `ConvexSpace` are then available in `TopologicalVectorSpace` under
the prefix `Interpolation`.

### Notepads

`notepad proof … qed` checks a piece of forward reasoning and publishes
nothing. The body is an ordinary structured proof with no statement, so its
steps are `fix`, `assume`, `have`, `show`, `obtain` and calculations as in a
lemma, and the checker reports an error at the first step that fails. Nothing
in a notepad is added to the theory: its variables, assumptions and facts end
with `qed`, and it has no name or grade. It declares nothing, so a `///`
comment directly before it is an error; document the section around it
instead. Use it to try an argument, or to show how a proof goes before it is
stated as a lemma.

```text
notepad proof
  fix p : prop
  assume paradox: p ⇔ ¬p
  have false: ¬p
    using paradox
    by blast
  then have p
    using paradox
    by blast
  with false have ⊥
    by blast
qed
```

This is the notepad in `Foundations.Examples.ProofLanguage`. For the
declarations that do publish results, continue with
[statements and proofs](statements-and-proofs.md).

## Automation vocabularies

Some proof methods work with the library's own connectives rather than with
built-in ones. A `register` declaration supplies such a method's handler with
the terms it reasons about and the laws it reasons with:

```text
register handler where
  role = term,
  other_role = other_term
using law₁ law₂ law₃
```

The handler specifies its required and optional roles, the types of the
terms and the expected form of each law. When Graded reads the declaration,
it rejects unknown, repeated or missing roles, ill-typed terms and laws that
match no expected form. The method then uses the registered vocabulary
without relying on particular library names. A registration supplies no
datatype construction, so a [deriving request](classes.md#deriving-instances)
cannot name one.

A registration is recorded under the handler's name in the current namespace,
which registers a handler at most once. Written in a locale's context, its terms
may mention the locale's parameters and it may cite the locale's facts; the
registration then holds at every instance of the locale, its laws taking the
locale's assumptions as premises. The word `register` begins a declaration only
when a handler and `where` follow it, so it remains an ordinary name elsewhere.

### Separation logic

The [separation logic registration](../../src/mathematics/Logic/Separation/Later.grd)
uses `separation_entailment`. Supply `entails`, `star` and `emp`. The type of
`emp` determines the assertion type and fixes the instance of generic terms
such as `subset` and laws such as `subset_refl`.

Supply reflexivity and transitivity of entailment, monotonicity of `⋆`,
commutativity and both directions of associativity. Include the introduction
of `emp ⋆ P` and optionally its elimination. An equation supplies both
directions, with an explicit entailment taking precedence. Additional leading
premises become side conditions, for example a closure premise for eliminating
the unit.

Each optional role has its own laws.

| Role | Evidence |
| --- | --- |
| `pure` | `p ⇒ P ⊢ ⌜p⌝ ⋆ P` and `(p ⇒ P ⊢ Q) ⇒ ⌜p⌝ ⋆ P ⊢ Q` |
| `exists` | Introduction, elimination and `(∃ₐ i. P i) ⋆ Q ⊢ ∃ₐ i. P i ⋆ Q` |
| `true` | `P ⊢ true` |
| `wand` | `(P ⋆ Q ⊢ R) ⇒ P ⊢ Q −∗ R` or the equivalence of the two entailments, together with `(P −∗ Q) ⋆ P ⊢ Q` |
| `forall` | `(∀i. P ⊢ Q i) ⇒ P ⊢ ∀ₐ i. Q i` |
| `and` | Conjunction introduction, for example `P ⊢ Q ⇒ P ⊢ R ⇒ P ⊢ Q ∩ R` |
| `later` | `P ⊢ Q ⇒ ▷P ⊢ ▷Q` and either `▷P ⋆ ▷Q ⊢ ▷(P ⋆ Q)` or the corresponding equation |
| `closed` | `closed P ⇒ P ⊢ ▷P` |
| `persistent` | `persistent P ⇒ P ⊢ P ⋆ P` |

### SMT-LIB vocabulary

The [SMT-LIB registration](../../src/mathematics/Logic/SMT/SMTLIB/Statement.grd)
defines how to read an SMT-LIB script as a Graded statement. The command
`graded_cli smtlib --certify` cites its laws by name in the generated proof.
See the [solver guide](../solvers.md).

All five roles of `smtlib_vocabulary` are required. The decisions `less`,
`less_equal` and `equal` have type `α → α → B`, where `B` is the type of
truth values. The operation `lift : B → prop` turns a truth value into a
proposition. The classical operation `drop : prop → B` goes the other way.

For each decision `d` supply `(d x y = t) ⇔ R x y`, where `R` is respectively
`<`, `≤` or `=`. For the true and false values `t` and `f`, supply
`lift t = ⊤` and `lift f = ⊥`. Finally, prove `lift (drop p) ⇔ p`.

## Checked solver interfaces

A `reflection` declaration gives a checked procedure an explicit name, carrier
and vocabulary in the current theory. Its checker has type `problem →
certificate → prop`, its interpretation has type `problem → prop`, and its
closed soundness theorem must state exactly
`∀p c. checker p c ⇒ interpretation p`.

The declaration uses a braced list of fields:

```text
reflection interface_name : carrier by handler where {
  checker = checker_term,
  interpretation = interpretation_term,
  soundness = soundness_fact,
  term operation_role = operation_term,
  fact law_role = law_fact,
  equations = (checker_equations, helper_equations)
}
```

This is a syntax template: the chosen handler determines its required operation
and law roles. Each term must be closed, and each evidence name must resolve to
one closed theorem with no hypotheses. All references use the current imports
and namespace. Duplicate fields or roles, missing evidence and a different
soundness statement are errors. At most 128 term and fact roles may be supplied.
This bounds the vocabulary's metadata fields; its syntax, storage and proof-work
limits apply independently.

The checker uses equations visible through the caller’s imports and those
exported by the registration. At declaration time Graded follows references
from the checker through the definitions visible in its theory. For each
constant reached, the registration exports its defining equations. These
include `.simps` for `fun`, `.def` for `def`, `.spec` for a specification
and `.unfoldings` for an instance. Importing the registration therefore
suffices even if the caller has no direct import of a helper. Graded does
not follow definitions from the interpretation because it never computes it.

The optional `equations` field names further computation evidence, such as a
lemma that computes faster than a definition. Each name may resolve to a
finite packet such as a fact's `.simps`; the combined packets contain at most
128 closed theorems of unconditional equations. Universal quantification and
conjunctions of equations are permitted. The checker uses this evidence
without looking through hidden imports or searching ambient facts. Equation
syntax is bounded to 100,000 expanded nodes, depth 128 and 16 MiB of labels;
it also counts towards the interface's metadata reservation, as the exported
definitions do. Used equations keep their actual grade and foundational
dependencies.

Interfaces belong to immutable theory snapshots and follow their exported
imports. Declare them outside locale contexts. The `reflection@name` reference
kind links to their documentation. An adapter reconstructs each successful
answer through the registered evidence and checks its result against the
original goal, context and grade. A registration keeps every theorem's actual
foundational dependencies; it does not raise a proof's permitted grade.

### Certified search

The `certify` method uses an untrusted search to find a certificate. The
checker must accept that certificate before the method can close the goal.
The `certify` handler adds three kinds of role.

- **Search.** Supply either `term search` for a native provider or
  `term kernel_search` for kernel computation alone. Both name a closed
  function from problems to certificates, possibly with leading options.
  The kernel evaluates a search with the equations of the goal’s theory.
  The checker uses only visible and exported equations. Return finite data
  such as a list of pairs so the checker need not repeat the search.
- **Options.** Each optional `term option_word` gives a closed natural
  number as a default. For example, `term option_depth = 12` declares
  `(depth n)`. The search receives the option values in declaration order
  before the problem. They affect neither the checker nor its soundness
  theorem.
- **Claims.** Each `fact claim` or `fact claim_name` is a closed rule
  `∀x. interpretation p ⇒ G`. Matching `G` against the goal must determine
  every bound variable and hence the problem `p`.

A checker computes on data, so a claim about ordinary terms, such as an
inequality of real polynomials, is stated over the denotation of an
expression, `∀e ρ. interpretation (e, …) ⇒ 0 < ⟦e⟧ ρ`, and the registration
declares how terms are read as expressions:

- `term reify`, and any further `term reify_name`, the denotations
  `⟦·⟧ : E → R → α` (or `E → α`), whose first argument is an expression of a
  syntax `E` and whose other argument, if any, is an environment, such as one
  of terms and one of lists of hypotheses about them;
- `fact meaning` or `fact meaning_name`, the closed equations
  `∀x̄. ⟦C x̄⟧ ρ = r` giving each constructor its meaning, tried in order,
  each a meaning of the denotation its left side applies. A denotation
  without them has its own defining equations as its meanings. An argument
  of `C` that is an expression appears on the right as its denotation
  `⟦x⟧ ρ`, under any of the denotations; the others are data. One meaning of
  a denotation, its atom meaning, may use the environment otherwise, as
  `⟦Var i⟧ ρ = lookup ρ i` does;
- `term environment_empty` and `term environment_extend`, optionally, the
  environment with no atoms and the one extending an environment by an atom
  in front, with which an environment the claim leaves open is built.

When `e` is a bound variable, `⟦e⟧ ρ` in the conclusion can match any goal
term. Graded translates that term into an expression as follows.

1. Try the right-hand sides of the meaning equations in order. Expression
   arguments match any term. Data arguments require closed terms.
2. For an unmatched closed numeral computation, use its value as a literal
   with a single data argument, as in `⟦Const c⟧ ρ = c`.
3. Try unfolding a visible definition such as `cayley_menger x1 … x6`.
   Keep the unfolding only if it gives more than a single atom.
4. Treat the remaining terms as atoms. Look them up in the environment
   supplied by the goal or build a shared environment, numbering atoms
   from zero in order of appearance.

Graded does not translate terms under binders. It proves each equation
`⟦e⟧ ρ = t` by instantiating the meanings and computing atom lookups.
Congruence then turns the instantiated claim into the goal. This translation,
known as reification, adds nothing to the trusted base.

If the conclusion is `H ⇒ C` and `H` is such a denotation, Graded gathers
the chained facts followed by the premises of `P₁ ⇒ … ⇒ Pₙ ⇒ C'`. It forms
one implication `F₁ ∧ (… ∧ (Pₙ ∧ ⊤)) ⇒ C'`. A single claim can therefore
handle any number of hypotheses by interpreting the empty list as `⊤`
and a longer list as a conjunction. See `using assms by positivity` in
[the positivity theory](../../src/mathematics/Analysis/IntervalArithmetic/Positivity.grd).
Graded includes each premise once if the denotation can read it as a
singleton list. The theorem has no dependency on unrelated chained facts.

A goal of the form `interpretation p` needs no claim rule. The method
`certify r₁ r₂ …` tries the named registrations and their claims in order.
Options can appear in any order, each at most once.

| Option | Effect |
| --- | --- |
| `(limit n)` | Bound certified rewrites per computation. The default is five million. |
| `(work n)` | Allow a native search up to `n` steps, one per loop iteration and recursive call. The default is one billion. The caller’s time limit still applies. |
| `(word n)` | Override a search option named `word`. Every named registration must declare it. |

Registrations visible together need distinct carriers. A useful carrier
is the type of problem the checker handles. A method macro can give a
family of problems a single name.

```text
/// Decide a claim about a network optimisation problem by certified search.
method network = certify integer_max_flows integer_cost_flows integer_assignments integer_transports
```

The registrations and the macro are in
[the network reflection theories](../../src/mathematics/Optimisation/Network/Reflection/Reflection.grd).

### Native search and fallback

An OCaml export with term codecs records the registered search constant,
its instance and a digest of its equations. The prover registers the export
as a native provider. See the [code generator](../../src/codegen/README.md).

The method converts the problem term to native values. It asks the kernel to
evaluate subterms other than constructor applications and numerals. The
generated search returns a certificate, and the method translates it back
into a term. The checker applies the same test to certificates from native
and kernel search.

Graded tries providers built from the current equations first. An older
provider can still propose a valid certificate. Each export records the
digests of all equations reachable from its searches, so Graded can identify
changes when a search fails.

| Situation | Outcome |
| --- | --- |
| All providers are outdated and none produces an accepted certificate | The claim fails. The diagnostic names the export, changed constants and declaring theories. Regenerate the export and rebuild the prover. |
| A current provider cannot run, for example because it cannot read the problem | The claim fails, naming the search and the reason. |
| No provider exists for `search` | The claim fails. Export the search and rebuild, or declare `kernel_search` if kernel computation is intended. |
| The registration specifies `kernel_search` | Kernel search runs without a fallback warning. |
| Native search exhausts its allowance | The claim fails without another search. |
| The checker rejects the current provider’s certificate | The claim fails with details of the result, such as the leaf where the search failed. |

Kernel search never stands in for a native search unless you ask for it.
Set `GRADED_NATIVE=fallback` before starting Graded to let the kernel
compute a search whose provider is missing or cannot run. A
`proof.fallback` warning then appears when the fallback starts, including
in imported theories. Where no editor or document collects warnings, as
in a research experiment, the warning is printed on standard error.
Leave the variable unset, or set it to `strict`, for the default.
If kernel search exceeds its rewrite limit, the diagnostic explains why
the kernel ran the search.

The [optimisation profile](../../src/automation/solvers/profiles/optimisation.toml)
covers networks, linear and mixed integer programming, knapsack and bin
packing, constraint models and routing. Routing and mixed integer
programming share the same fraction-free simplex solver.
The separate [configuration reducibility search](../../src/automation/solvers/profiles/rsst_reducibility.toml)
finds extension tables and witnessed deletions for a configuration in the archive.

The optimiser also exports routing heuristics over natural numbers
without a certification registration.
These include nearest-neighbour tours, savings routes, their 2-opt descents,
descent on tours stored in arrays with a position table, and subgradient
search for Held–Karp multipliers.

For a function argument the kernel normally evaluates each requested value
on demand. If the argument applies another root of the same export, native
code can compute it directly. For example, the export includes distance and
demand tables, so `table_distance rows` reads the rows once and then uses
the native table. The same rule applies to other argument types, such as
an initial tour `nearest_neighbour n distance` passed to a descent algorithm.

### Oracles and evidence

A search may consult an oracle, a constant declared with `def NAME [oracle]`
(see [definitions](definitions.md)), for a hint. The kernel's evaluation of
the search uses the oracle's reference definition, while an export may
replace the oracle by untrusted native code, such as a floating-point
solver, under an `oracles` mapping with no semantic contract. Either way the
search builds its certificate from the hint, and the checker decides it, so
a wrong hint costs time and never a wrong proof. To keep it so, the
registration refuses, with `reflection.oracle`, a checker, interpretation or
soundness statement that reaches an oracle, directly or through the
equations of the constants it reaches. What the native code reports of its
work, such as which way the search went, is traced as a `native report`
event of the method.

Run `graded_cli evidence THEORY.NAME REGISTRATION PROBLEM` to try the
native provider on a closed problem constant declared in the theory.
Standard output gives the candidate certificate in the notation of the
theory and its imports. Standard error reports the native time, the part
spent reading the problem through the kernel, how each function argument
was read, the native report and the certificate size.

- `--work N` grants the search `N` steps, as in `certify (work N)`.
- `--check` asks the kernel to evaluate the checker on the certificate.
- `--kernel` runs the search in the kernel and compares the certificates.

The last two operations are timed separately. If you use a printed
certificate in a theory, the kernel must still check it.

`graded_cli evidence --evaluate THEORY.NAME TERM` reads a closed term in the
notation of the theory and its imports, applying an exported function, such
as `held_karp_multipliers 2000 14 burma14_distance 3323`, and prints the
value the function's native code computes at its arguments, with `--work`
and `--kernel` as before. The value is untrusted data in the same way: a
theory states it, and the kernel checks what the theory claims of it.

For the checker of closed word equations and the source vocabulary that the
string route of `smt` reads, see
[the string reflection interface](../../src/mathematics/Logic/SMT/Strings/Reflection.grd).
For fixed-width word compilation and its source transport, see
[the bit-vector compilation interface](../../src/mathematics/Logic/SMT/BitVector/Compilation/Counterexamples.grd).
