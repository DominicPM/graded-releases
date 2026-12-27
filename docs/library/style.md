# Write mathematics for reuse

This is the normative style guide for hand-written Graded library material.
Read it before extending a theory, together with [AGENTS.md](../../AGENTS.md)
and the nearby source. The library is mathematical reference material, an
example of readable proof development and a regression suite for the prover.
Choose a useful statement, put it where readers will look for it and
explain why it holds.

## Design the interface before the proof

Start by answering four questions:

1. What mathematical object is being described, independently of this application?
2. Which hypotheses and logical world does the argument actually need?
3. Which existing interface already expresses part of it?
4. Where should a reader look for this definition and its laws?

Search for the underlying concept, not just the proposed name. Extend an
existing result when the content overlaps. Prove supporting results at their
natural level of generality. Avoid repeating an application's constants,
coordinates or valuation machinery in each new definition.

Use operation-only classes when the statement needs operations alone. Add laws
only when the proof needs them: an identity about `+` and `0` may need `plus`
and `zero`, whereas permutation invariance of a sum needs commutativity. Keep
generic interfaces independent of concrete instances.

### Make foundational assumptions visible

The default proof bound is `I`; omit a redundant `(at grade I)`. Write stronger
worlds explicitly and separate constructive and classical results. Do not raise
a grade merely to make automation succeed. An umbrella still re-exports the
stronger results: importing them does not change another theorem's grade.

Types may be empty. Never invent a polymorphic inhabitant, unjustified selector,
implicit equality decision or chosen quotient representative. Carry a witness
or restrict the domain when an operation requires one. Definitions keep their
meanings in every world; implications between notions record the principles
their proofs use. In particular, listing finiteness, cardinal finiteness and
Dedekind finiteness must not be silently identified.

Coherence equations justify agreement between the inheritance routes in a
superclass diamond. Treat independently supplied dictionaries as separate
parameters.

## Give each subject one owner

Qualified theory names match paths under `src/mathematics`. Use subject names
such as `Sets`, `Numbers` and `Geometry`, with short names inside the subject.
Choose `Basic` for definitions and foundational laws, then descriptive extension
names. Common datatypes belong in `Data`, common codatatypes in `Codata`, and
domain-specific structures with their mathematical subject.

A family of related theories belongs in a directory. Its umbrella is inside
that directory, has its name, publicly imports every sibling theory and child
umbrella alphabetically, and declares nothing else. For example,
`Sets/Cardinal/SchroederBernstein/SchroederBernstein.grd` owns the family containing
`Partition.grd` and `Classical.grd`. Do not scatter one subject into global
`Formulas`, `Semantics` and `Constructions` directories.

When you add, move or remove a theory, update its umbrella in the same
batch. If you create or remove a directory, update the parent umbrella too.
An incomplete umbrella in a directory touched by the batch causes
`graded_commit` to fail with `commit.structure`.

The same check rejects changes that introduce a shared subject prefix among
sibling theories, import an umbrella into an ordinary theory, or use an
abbreviated operation name or American spelling in a new declaration.

An established standalone theory may acquire companions without losing its
public namespace: its new topic owner re-exports the original and companions.
`Data.Map.Map`, for example, re-exports `Data.Map` and `Data.Map.List`.
The original must not import the owner and create a cycle. A coherent standalone
theory does not need a one-file directory.

When repairing a flat prefixed family, migrate the whole family rather than
adding another sibling or moving one example. Update qualified declarations,
importers, owners, documentation, bootstrap names and tests together. Remove
obsolete copies and compatibility aliases. Backwards compatibility is not a
reason to keep duplicate interfaces or spellings.

### Place dependencies by their meaning

| Material | Owner and reason |
| --- | --- |
| Arithmetic operations, order and truncated subtraction | `Arithmetic`; these are independent of number-theoretic applications |
| Divisibility, congruences, primes and particular number families | `Numbers` |
| Factorial recursion and finite counting identities | `Combinatorics`; divisibility properties extend them in `Numbers` |
| List and relational finite-set folds | `Algebra.Fold`; sums/products specialise them in `Algebra.BigOperators` |
| Cardinal comparison | `Sets.Cardinal`; maps and injections themselves belong to map interfaces |
| Finite entropy and information bounds | `InformationTheory` |
| Operational semantics and Arm profiles | `Language` |

Put a generic map, graph update or closure lemma at its generic owner even when
forcing, cryptography or a particular algorithm first needs it. The
[library orientation](README.md) gives other reusable entry points.

### Imports express the public interface used

Start with `theory Name where`, one blank line, then one alphabetised import per
line. Ordinary theories use private imports; umbrellas alone use `public`.
Import the actual owners of every fact, notation, instance, bundle and automation
rule used. Private imports of an imported theory do not make those interfaces
available to you.

Some constants, types and class names occur in the loaded ancestry even when a
private import hides its public interface. That does not justify redeclaring an
instance: it still participates in coherence. Import the existing instance's
owner. Use `open import` for needed unqualified names and notation, or a short
namespace alias for genuine ambiguity; do not qualify every ordinary name. The
style checker reports a qualifier of three or more components, such as
`Sets.ZFC.Pairs`, written three times or more in a theory, and a checked name
qualified more than its scope needs carries a `name.shorter` hint whose fix
writes the shortest spelling that reads there as the same constant; a fact a
proof cites with such a name carries one that cites the same fact. An
import alias that nothing uses, or that nothing would use once those names
are written at their shortest, carries an `import.unused_alias` hint whose
fix removes it.

### The prelude is bootstrap support

In this library, theories outside `Prelude` implicitly import `Prelude.Prelude`,
whose namespaces are opened beneath their own. The prelude supplies what built-in
features need: products, tuples, natural cases, binary numerals, operation/order
classes, well-foundedness, unique choice and recursion. It imports no material
outside itself and is not re-exported by `Standard`.

Do not add arbitrary arithmetic or data lemmas there, or explicitly import a
prelude theory except when a short disambiguating alias is needed. Keep names
compatible when the prelude is opened together. Prover code may bind only the
prelude's documented vocabulary; richer mathematics is found through registered
interfaces, not library-theorem name special cases.

Bootstrap definitions belong only where a declaration package needs them before
source checking exists. Document them in their prelude owners. A primitive carrier
does not make its derived order, arithmetic or case function bootstrap material.
Keep representation code under `src/packages/representations/`; do not hide
library loading in `Foundation` or retain native copies for tests. An auxiliary
witness needed in a bootstrap proof can be eliminated locally rather than
published as another constant.

## State the mathematics directly

A public statement should look like the mathematical result, not an unfolded
implementation. Give a recurring quantity a definition at its natural owner,
then state theorems about it. For example, name Gauss's count once rather than
repeating its filter/map encoding in every congruence.

Use inferred generality unless a declaration adds information. `fixes` is useful
for a class constraint, intentional specialisation or proof-scope restriction;
it is not needed merely to repeat a type already forced by the expression. A
`fixes` line that only scopes variables for the proof names them without a type,
as in `fixes m n`. When a variable needs a type, declare it in `fixes` rather
than embedding its ascription in `shows`. An ambiguous polymorphic constant may still need an
ascription.

Do not put `let` bindings in conclusions. Introduce a genuinely necessary named
value as an equational assumption and state the result directly; local proof
abbreviations remain useful. Let theorem parameters generalise implicitly, but
retain quantifiers whose scope matters, especially under hypotheses and in an
induction that must generalise other variables.

### Statements and layout

Group variables of the same type; put groups of different types on separate
`and` lines. Give each assumption its own line. Align the right edges of
`fixes`, `assumes`, `shows`, `obtains` and `and`: the longest keyword starts two
spaces inside the declaration gutter.

```text
lemma surjective_compose:
    fixes f : α → β
      and g : β → γ
  assumes surjective f
      and surjective g
    shows surjective (g ∘ f)
```

For repository changes, follow the [checked editing workflow](../../AGENTS.md#checked-mathematics-workflow).
The `graded_commit` response includes `style.advice` hints for new readability
issues. A hint does not fail the check. Look for lines over 120 characters,
steps citing more than eight facts, methods given more than ten facts,
scripts combining four or more methods, `[OF]` nested three levels deep,
proofs over 150 lines and structured blocks nested six levels deep. Consider
naming intermediate facts or splitting a long proof into lemmas.

Outside this repository, `graded_cli style FILE…` reports style findings and
`graded_cli style --fix FILE…` writes automatic corrections. These include
layout, import order, redundant proof blocks, unused labels and positional
citations. Check the result, especially when changing the premises of an
induction. This repository requires the [MCP workflow](../mcp.md) for all
library edits, including formatting.

Separate declarations and headings by exactly one blank line; inside a proof,
leave at most one blank line between elements. Attach `///` documentation
directly to its declaration, with no blank line between them. Keep imports
together. Parenthesise a list of class constraints, such as
`(zero α, plus α) ⇒ additive_monoid α`.

State a premise as an assumption: write `assumes A shows B` rather than
`shows A ⇒ B` when the implication is the whole conclusion and quantifies
nothing. Chain the assumptions into an induction with `using assms` when its
cases need them. Prefer `a ≠ b` and `x ∉ A` to `¬(a = b)` and `¬(x ∈ A)`.
Use the notation that expresses the whole operation when it is in scope.
Give each fact in an `obtains` clause its own line, as for `assumes`.

Every premise should contribute to the theorem. The editor's unused-premise
warning tracks proof use; simplification may touch a premise it does not need,
so an audit can reveal further redundancy. Remove redundant premises together
with callers' supplied facts and obsolete proof steps. Use the MCP research
workflow for repository audits and checking.

### Source layout

The style checker enforces the following layout.

- Indent with spaces, never tabs. No line ends in spaces, a blank line is
  empty, and two blank lines never follow one another.
- The `theory … where` header is followed by a blank line, and its
  continuation lines are indented inside it. Imports are one to a line, each on
  a single line, with no blank lines between them, and a blank line follows
  the last.
- A documentation exemption such as `#[allow(missing_documentation)]` stands on
  its own line; only comments may share it.
- Documentation is aligned with its declaration and set off from what precedes
  it by a blank line, unless it opens a scope or documents one member among
  several. No blank line comes between its lines or after it, before what it
  documents.
- Declarations inside a `namespace`, `context`, bundle or instance are
  indented two spaces, and the closing `end` is aligned with its opening line.
  A structure field or codata observation ends its line with the separating
  comma.
- Locale clauses are right-aligned like statement clauses. Local `fix` and
  `assume` groups are right-aligned with `and` entries rather than a repeated
  keyword. In a local claim, each `and` that begins a line is right-aligned
  with the head of its group, `if`, `for`, `where` or `obtain`, and the
  clause's continuation lines move with it.
- Proof steps are indented two spaces inside their proof. `proof` is aligned
  with its declaration or step; `next`, `qed` and a block's closing `}` are
  aligned with what they close. A step's `using` and justification lines are
  indented two spaces beyond the step, and every continuation line is indented
  further than the line it continues.

### Choose a declaration keyword for the reader

| Keyword | Narrative role |
| --- | --- |
| `theorem` | A principal result the theory exists to prove |
| `proposition` | An independent substantive result |
| `lemma` | Supporting proof infrastructure |
| `corollary` | An immediate consequence of a preceding result |
| `example` | An illustrative computation or check not intended as an interface |

These keywords have the same checking command; they organise the exposition.
Use descriptive `section`/`subsection` headings for the mathematics, rather than
for the order in which implementation work happened.

## Make proofs explain the argument

Choose a structured proof when its cases, witness or intermediate claims carry
mathematical information. Keep routine proofs short. Do not wrap one finishing
tactic in ceremonial `proof -`/`show ?thesis`/`qed`, or repeat identical induction
branches when a single method handles them. For example, use
`by (induct n) simp` when simplification solves every case without explicitly
chaining the case facts. When removing a redundant block, preserve any facts
that the final step needs.

Put a reasoning step on its own line and its `by` justification on the next,
indented two spaces. A `using` list may share the justification line. Nested
proofs indent by two spaces. A zero-argument method is bare (`by simp`); methods
with arguments or combinations are parenthesised (`by (simp add: compose.def)`).
An initial method followed by a finishing method can be written
`by (induct xs) auto`. Use `auto` only as the final method: it already visits all
pending goals.

### Pass facts deliberately

A named fact in scope reaches a method when chained or cited; methods also see
their goals' premises. Chain the next-needed fact with `then`, earlier facts
with `from`/`with`, and declaration assumptions with `using assms`. Give a fact
a name when a later step refers to it, and omit unused
labels on `have`, `obtain`, `assume`, `and` and `if` clauses.
Statement citations such as `‹x ∈ A›` can be clearer than an invented label.

Cite one assumption by its label, or by its statement as `‹x ∈ A›`, never by
position: `assms(2)` silently changes meaning when an assumption is added,
removed or reordered. Use `using assms` to cite all the assumptions together.

Use `using assms proof (induct …)` when the induction cases need the assumptions
as case premises. A local claim's `if` premises are available as `that`.
Do not replace a readable fact chain with long lists of every fact in scope.

When proofs repeatedly cite the same family of rules, such as the introduction
rules for continuity, declare a
[rule set](../language/statements-and-proofs.md#rewriting-with-controlled-evidence)
in the theory that owns the property. Name the set after the property
(`continuity`, `differentiability`, `measurability`). Document what its
members conclude and register each rule where it is stated. Cite the set
instead of repeating the list.

### Calculations

A chain of equalities is a calculation. For example, reconstructing a product
from its projections naturally uses the following shape:

```text
have p = (fst p, snd p)
  by simp
also have ... = (fst q, snd q)
  using assms by auto
also have ... = q
  by simp
finally show ?thesis
  by (exact this)
```

Only the middle step needs the component assumptions. Avoid replacing such a
calculation with named projection facts and manual rewrite invocations.

### Cases and induction

Use named cases when branches explain distinct arguments. Chain the case's facts
before routine automation and choose fresh branch parameters. Prefer the
function's induction rule for recursion that does not follow one argument's
plain structural induction: `induct xs ys rule: merge.induct` follows its
completed equations and gives guarded recursive hypotheses in each case's `IH`.

For a substantial argument under local parameters and assumptions, an anonymous
`{ … }` block exports its final `have`, generalising parameters and discharging
assumptions. Group parameters with `fix` and hypotheses with `assume`, followed
by `and` entries; align their right edges as for a theorem statement. A short
`have … if … for …` is preferable when the local claim needs only one method.
Use `have` for a block's exported fact because the block has no local goal.

An explicit witness and a carefully chosen induction principle are mathematics.
Long scripts of routine `intro`, `split`, `ext` and `rewrite` steps are not a
substitute for working automation.

## Mathematical vocabulary and notation

Reuse the canonical notation and operation: `identity`, `constant a`, `g ∘ f`,
`(a, b)`, `⟨f, g⟩`, `f(x := y)`, `𝒫 A` and ordinary bounded quantifiers. Define
shared named types with `alias`; use `notation type` for mathematical syntax.
List every alias parameter explicitly and use the alias where its abstraction
helps. Do not rename every function type as a vector or every list as a
polynomial; wrappers and subtypes remain necessary when they enforce invariants.

Use operation-only classes for shared arithmetic notation. Keep constructor names
where computation equations or patterns discuss constructors, but avoid exposing
representations in general algebraic statements. Name repeated subexpressions
with `let`, and decompose pairs with a pattern instead of repeated `fst`/`snd`.

### Keep meanings and scopes honest

Notation is a checked interface, not typography. Establish it before a theorem
family and use it in that family's definitions, statements, proofs and prose.
Do not give a relation the appearance of a total operation without existence
and uniqueness, or an honest domain restriction. Keep distinct semantic worlds
visible in universe-relative membership and represented graphs.

Put optional or conflicting notation in a bundle. Activate it only around the
declarations that use it, with `context includes B where … end`; keep bundle
declarations outside that scope and import their actual owner. Never reserve
ordinary variable names globally. Give necessary disambiguation a short alias.

The same symbols can be supported at several carriers when their types select
the intended interface. Explicit finite-membership/bounded-quantifier bundles
avoid ambiguity with predicate sets. An untyped singleton or empty literal may
need an ascription; retain representation operations when the representation
itself is the statement's subject.

Use `infixl`, `infixr`, `infix`, `prefix` and `binder` for regular syntax. ASCII
alternatives belong to the same literal, not competing notation declarations.
Arithmetic binds more tightly than comparisons, then connectives; equality,
`==`, `<` and `≤` have precedence 6. Give a binder `over` scope when its expansion
puts another argument beneath it. Test abstract and concrete carriers, imports,
printing and reparsing against the intended terms; parsing success alone is
insufficient.

A named binary relation or operation with no established symbol may be written
between its operands in backticks, as ``a `coprime` b``, where that reads more
naturally than `coprime a b`. Never use backticks in place of an existing
symbol: write `a ∣ b` and `a ≤ b`, not ``a `divides` b`` or ``a `le` b``. Declare
a [backticked operator](../language/notation.md#name-an-operator-in-backticks)
at its owner only when the library writes the relation that way throughout.

### Use the established surface vocabulary

| Interface | Preferred forms and convention |
| --- | --- |
| Functions and products | `g ∘ f`, `identity`, `constant a`, `(a, b)`, `λ(a, b). t`, `⟨f, g⟩`, `f(x := y)` |
| Lists | `h # t`, `[a; b]`, `x ∈ xs`; quantify list membership explicitly rather than using set-bounded quantifiers |
| Sets | `𝒫 s`, `sᶜ`, `{a, b}`, `{x ∈ s | P}`, `{f x | x. P}`, `⋃S`, `⋃x ∈ s. t` |
| Finite-set values | Activate `FiniteMembership` and, for bounded quantifiers, `FiniteBoundedQuantifiers`; write inclusion `s ⊆ t`, `s ⊆ A`, `A ⊆ s` with `FiniteInclusion` from `Sets.Finite.Inclusion`, typing any bound variable beside `⊆`; retain `elements` only when discussing representation |
| Relations | `R˘`, `R ⨾ S`; a quotient carrier `A /∼ R` is not inverse-based scalar division |
| Partial maps | `α ⇀ β`, `m(x ↦ y)`, `[x ↦ y]` |
| Booleans | `x == y`, `a && b`, `a || b`, `notb a`; do not encode these as conditionals with constant branches |
| Intervals | ISO `[a,b]`, `]a,b[`, `[a,b[`, `]a,b]`; parenthesise an interval inside a fact transformation |
| Roots and inner products | `√x`, `⟪u,v⟫[n]`, from their canonical theory owners |

Use numerals at the appropriate operation-class instance. Keep natural
constructors when the simplifier's rules specifically match them. Preserve
nonstandard association with parentheses; familiar spelling does not override
precedence or change a semantic domain. The language notation chapter owns the
complete declaration grammar and ASCII alternatives.

### Aggregation expresses the domain

| Domain | Typical notation | Required meaning |
| --- | --- | --- |
| List | `Σi ← xs. f i` | Preserve order and repetition; monoid laws suffice for structural results |
| Multiset | `Σi ∈# M. f i` | Preserve repetition, use commutativity to forget order |
| Natural interval | `Σi < n. f i` | Ordered indices from zero, excluding `n` |
| Antidiagonal | `Σi + j = n. f i j` | Natural pairs in ascending first-coordinate order |
| Cardinal-finite set | `Σi ∈ s. f i` | Enumeration-independent commutative aggregation |
| Finite index type | `Σi ∈ indices. f i` | Aggregate over the complete finite universe |
| Arbitrary predicate set | `folds op e A f value` | A relation; no invented total value for an infinite set |

Import the matching `Algebra.BigOperators` owner. Empty aggregates use the
supplied zero or one even when the index type is empty. A finite listing need
not be distinct: duplicate removal requires its equality decision. The fold,
enumeration, cardinality and finite-set layers keep these requirements separate.

## Choose the right construction

### Definitions, recursion and infinite structures

Use a recursive definition when its computation equations are the intended
interface. Match arguments directly in `fun` equations, including nested
patterns, tuples, aliases, alternatives and Boolean guards. Put the overlapping
catch-all last. Cover every argument vector; a general guard solver is not
assumed. In `(p | q) when test`, a successful alternative commits before the
outer guard, whose failure goes to the next clause.

Alternatives bind the same names at the same types, with each individual
pattern linear. A pattern alias is pattern-only, polymorphic and hygienic:
parameters are bound once, declaration-site names keep their meanings, and
expansion introduces no accidental capture. A nested guard sees its own
subpattern bindings and the surrounding context; a whole-equation guard sees
all arguments. Guards are Boolean tests, not propositions. Lambda tuple binders
remain irrefutable.

Declare a one-constructor record with `structure` and named fields; use its
generated selectors and updates instead of hand-written projections. A field
shared by every constructor of a sum can have a total selector. A component
missing from some constructor is accessed by case analysis, not a partial
function presented as total. Separate structure fields and codata observations
with commas, before the next member's documentation.

Structural recursion passes an immediate recursive component of the same
argument in each call. For another mathematical descent, use a well-founded
termination relation or natural measure; do not invent unrelated fuel to fit
structural recursion. The relation compares right-nested argument tuples, with
the recursive call first. Class/locale parameters stay fixed and the termination
proof must hold uniformly over them. Guarded calls generate the corresponding
guarded decrease obligations. Variable-only recursive equations are explicit
`.equations`, not automatic rewrites; `.unique` states their characterisation.

Use `codata` for potentially infinite observations and `cofun` for productive
operations. The datatype/codata packages' certified interfaces determine which
nested occurrences and recursive calls are supported. Do not manually reproduce
those packages with representation encodings when the natural declaration is
available. [Types and data](../language/types-and-data.md) and
[definitions](../language/definitions.md) give the syntax and supported fragments.

### Uniquely determined operations and quotients

Use `specification` when a function should remain abstract and is uniquely
determined. Prove uniqueness of the entire function, including its dictionary
arguments; mere existence does not supply a chosen element. A subtype may
restrict an operation to the inputs where a value exists, with a relational
interface left on the unrestricted domain.

For a quotient, work through its projection, equality, cases, induction and lift
laws. Define operations by a specification on projected values and prove
respectfulness with the quotient method. Never define them through a chosen
`rep_T`. The relation defining a quotient type must have no free term variables
because types do not depend on values. For an equivalence that depends on a
value parameter, use predicate classes and their class extensionality interface.

## Documentation

Documentation explains meaning before formal representation. Give each theory
a subject introduction and every declaration a useful `///` block; constructors,
fields, observations and class members can have their own blocks. The first
sentence must stand alone as a summary. Explain hypotheses, edge cases, grade
and a substantial proof idea when they matter; do not narrate elementary tactics.

A `///` block attaches to the following theory, heading or declaration. Remarks
about proof steps, `open` or `declare` use `//` comments. Hand-written library
material is documented rather than exempted with `allow(missing_documentation)`;
that escape is for generated material. Keep exactly one blank line between
logical declarations and attach each block to its subject.

Use British English in prose and identifiers, preserving proper names and fixed
external syntax. For example, write `normalised` for `normalized` but keep
the spelling of Gray code. The spelling rules recognise lower-case American
forms in prose. They skip capitalised words, code, mathematics, link targets
and lines that may contain LaTeX or TikZ (those with a backslash, `=`, braces
or square brackets outside links). Write Graded expressions in backticks and
mathematical TeX inside `$…$` or display dollars. Do not leave TeX commands
outside mathematical delimiters or split a formula so a leading operator starts a
Markdown list.

A declaration reference such as `` [`append`] `` resolves in its source context;
use `` [concatenation][`append`] `` for another label, or a kind prefix such as
`` [`constant@map`] `` to resolve ambiguity. An inaccessible later-importer
fact is not made available by a documentation reference: link its theory instead.
Fix every unresolved reference warning.

### Figures and tags

Use a figure when it explains the mathematics. Put it after the summary, give it
a descriptive caption/alternative text and make names and geometry agree with
the theorem. Compute meaningful intersections and centres rather than placing
them by eye. Inspect the actual rendering, including displayed size, theme,
labels, print and reduced-motion behaviour.

A how-to example that displays a figure fence must itself be quoted as code
(for example inside a four-backtick fence); otherwise the publisher treats it
as a figure and checks it. Every figure needs a caption.
TikZ blocks contain a single permitted `tikzpicture` or `tikzcd`; Mermaid blocks
start with a supported diagram kind. Use the shared `graded box`, `graded arrow`,
`graded callout` and `graded leader` styles. Their palette is:

| Colour | TikZ name | RGB |
| --- | --- | --- |
| Blue | `gradedblue` | 27, 85, 160 |
| Red | `gradedred` | 137, 56, 39 |
| Green | `gradedgreen` | 11, 114, 102 |
| Amber | `gradedamber` | 156, 99, 12 |
| Violet | `gradedviolet` | 132, 55, 143 |

Tints/shades follow themes. Use labels, positions, patterns or line styles as
well as colour. The preamble supplies the shared TikZ libraries; external file
access and arbitrary preamble commands are rejected. A failed figure fails
publication. Interactive code lives in reviewed local JavaScript assets with a
companion SVG, not inside `.grd` source. The
[figure authoring guide](../../src/mathematics/assets/diagrams/README.md) owns the
factory API, fallback and accessibility rules. Numerical output is not a theorem.

A notable-result tag occupies its own final documentation paragraph. Use only
the registered [tag sets](catalogue.md#tags), preserving catalogue identifiers
and disambiguating suffixes exactly. A malformed or repeated tag triggers a
warning. An unknown tag set prevents publication. A badge's scope must match the theorem actually checked.

## Review the entire public interface

A logical definition needs usable introduction, elimination or destruction rules,
not only an unfolding equation. A computation needs readable equations and
correctness stated independently of its implementation. Register reducing,
identity, cancellation and membership rules deliberately; keep expansive rules
and rearrangements opt-in. Do not install opposing rewrites. A rule's usefulness
alone does not justify unbounded transitivity, witness or premise-reproducing
search rules.

Use automation for routine deductions while preserving abstractions. Cite needed
facts, exercise default rule sets and use `flip:` when reversing a rewrite so
its original direction is removed. Avoid isolating every proof with `only:` or
unfolding every dictionary. Shared structural collections and optional bundles
can expose useful rules without making all of them global simplifications.

When a natural proof fails, distinguish a false claim, missing supporting lemma,
missing registration, unsupported search and a prover defect. Minimise and fix
a defect, add an appropriate regression and return the proof to its natural
form. Manual decomposition, unexplained budget increases and embedded OCaml are
not permanent repairs.

Before publication review definitions, statements, imports, notation, documentation,
proofs, generated exports and attributes together. Test kernel reconstruction,
residual goals, rejected evidence, grade filtering, empty-type witnesses,
conditional loops, cancellation and resource exhaustion where relevant. Use
performance evidence without brittle wall-clock assertions.

Mechanical style and wiring checks supplement this judgement. They cannot prove
that an interface is useful, that its abstraction is right, or that the prose is
honest. Follow the repository's MCP publication and final-validation workflow;
private proof evidence, an applied edit, a commit and whole-library validation
are different receipts.
