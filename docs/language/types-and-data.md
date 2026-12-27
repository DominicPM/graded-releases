# Types and data

An alias changes how a type is written. A comprehension restricts its
values. A datatype describes how to build values and codata describes how to
observe them. A quotient identifies values without choosing representatives.

This chapter assumes the [theory and import rules](theories.md). Examples use
the library prelude where indicated. Imports remain necessary for subjects such
as lists or decidable equality, even when their notation looks familiar.

## Types can be empty

Graded does not assume that every type has an element. A variable `x : α` is a
witness only in the context that fixes it. Keep that scope in mind when
constructing proof witnesses, record fields, recursive functions and
specifications.

| Declaration | What it contributes |
| --- | --- |
| `alias` | A transparent abbreviation for an existing type. |
| `type … = {…} via …` | A comprehension type and its representation map. |
| `structure` | A record type with one constructor, selectors and updates. |
| `data` | Constructor-generated values, case analysis, induction and recursion. |
| `codata` | Observations, coinduction and corecursive constructions. |
| `quotient` | Equivalence classes and elimination/lifting principles. |

An empty comprehension is intentional and needs no inhabitance proof. This
checked example uses only `prop` and falsity:

```text
type empty = {p : prop | ⊥} via represent
```

The [document test](../../tests/frontend/test_theory_document.ml) checks this
declaration and the injectivity of its representation map. In general, a
comprehension has an injective representation map whose range consists
exactly of the values satisfying its predicate. Here that range is empty.

## Type aliases: abbreviate without introducing a new type

```text
alias predicate α = α → prop
```

The [alias tests](../../tests/language/test_type_alias.ml) use this abbreviation
for predicates. The kernel reads both `predicate α` and `α → prop` as the
same type.

List all parameters explicitly; a parameterless alias needs none. The body is
read in the declaration's namespace and may use existing aliases and notation.
Recursive aliases, undeclared body variables and applications with the wrong
number of arguments are rejected. Aliases are declared at theory or namespace
scope and follow ordinary import visibility. As with a type, the canonical name
of an alias in the loaded ancestry is known even where no import makes the
alias visible.

The printer contracts visible aliases when that gives a useful readable type.
More specific compound aliases outrank generic notation; equally specific
mathematical notation retains priority. Identity aliases and aliases with
unused parameters are accepted but are not automatically contracted. Editor
and HTML hovers show the expanded type with the occurrence's arguments
substituted. Use [type notation](notation.md#literal-slots) for symbolic syntax
such as `×`; use an alias for a named abbreviation.

## Records and shared selectors

A record gives a name to each component of one constructor. This excerpt from
the [document tests](../../tests/frontend/test_theory_document.ml) requires no
inhabitance assumption about α:

```text
structure coordinates α =
  first : α,
  second : α
```

The default constructor is `mk_coordinates`. The declaration also supplies
`first`, `second`, `with_first` and `with_second`, with their equations at the
constructor. Naming a constructor after `=` replaces the default name.

| Generated interface | Use |
| --- | --- |
| `coordinates.case`, `coordinates.cases` | Eliminate a record or split a proof by its constructor. |
| `coordinates.injective` | Reduce equality of constructor values to their fields. |
| `first.simps`, `with_first.simps` | Compute a selector or update at a constructor. |
| `coordinates.selectors`, also `coordinates.simps` | Collect selector equations. |
| `coordinates.eta` | Rebuild a record from its selectors. |
| `coordinates.inhabited` | State the field inhabitance needed to build a record. |

Selector and update equations are simplification rules. A record is constructed
from its fields without supplying arbitrary defaults, so an empty field type
can make the record empty. Write records as `structure`; `data` refuses a
single constructor whose fields are all named.

Several constructors can also share a total selector. A named field must occur
in **every** constructor, with a compatible type, though its position can
vary. The package generates its selector and update equations per constructor.
A field missing from a constructor is rejected. For a genuinely partial
accessor, write a case expression that returns an optional value or provides
an explicit fallback.

## Datatypes and the principles they generate

A datatype describes values by constructors and derives the tools to reason
about all of them. Constructors may have ordinary fields and recursive fields.
The generated interface includes:

| Name | Meaning |
| --- | --- |
| `T.distinct`, `T.injective` | Constructors differ; equal applications have equal fields. |
| `T.cases` | Every value comes from a constructor. |
| `T.case`, `T.case.simps` | The eliminator and its computation equations. |
| `T.induct` | Prove a property by the constructor cases and recursive hypotheses. |
| `T.recursion` | Construct a function satisfying the constructor equations. |

The number of distinctness rules grows quadratically with the number of
constructors. The simplifier therefore runs `T.distinct` to prove each rule
on demand. The procedure numbers
constructors using the eliminator or, for an enumeration, the index.
Citing `T.distinct` directly gives the rules on demand. For an enumeration
the name refers to the procedure itself.

Case expressions and pattern-matching definitions use this interface. The
[definitions chapter](definitions.md#patterns-are-ordered) explains coverage and
clause order; [proofs](statements-and-proofs.md#induction-and-case-scopes) explains
how case names and induction hypotheses enter a proof.

A parameterless datatype with only nullary constructors is an enumeration.
Its `T.index : T → ℕ` numbers constructors from zero in declaration order;
`T.index.simps` computes indices and `T.index_injective` reflects their equality.
Graded states the indices as numerals, as in `T.index C₃ = 2`. Numbering
`k` constructors therefore takes `O(k log k)` symbols. Since the numerals
use the prelude's `zero`, `one` and `plus` instances at `ℕ`, enumeration
declarations need the prelude.
This supplies a compact basis for derived equality and order. It does not turn
constructor order into a mathematical order unless an instance is declared.
`T.forall` states `(∀x. P x) ⇔ P C₁ ∧ … ∧ P Cₖ` and `T.exists` states
`(∃x. P x) ⇔ P C₁ ∨ … ∨ P Cₖ`, both at grade `I`. Cite them, for example with
`simp only: T.forall T.exists`, to turn a constraint quantified over an
enumeration into a propositional formula for `sat`; they are not
simplification rules by default, since they enlarge the goal.

### Nonuniform datatypes

A recursive field may apply the datatype to other arguments than its declared
parameters. The datatype is then *nonuniform*: a value of `seq α` below stores a
`seq (α × α)`, which stores a `seq ((α × α) × (α × α))`, and so on.

```text
data seq α = Nil | Cons α (seq (α × α))

data digit α = One α | Two α α | Three α α α | Four α α α α
  deriving (map, member, every, related)

data node α = Node2 α α | Node3 α α α
  deriving (map, member, every, related)

data finger α = Empty | Single α | Deep (digit α) (finger (node α)) (digit α)
```

A nonuniform declaration follows these rules:

- Exactly one parameter varies. Each nonuniform occurrence replaces it by a
  type that mentions it and keeps the other parameters, as `node α` replaces
  `α` in `finger (node α)`.
- That type is a certified container of the parameter: a product, a list, or
  a datatype deriving `map`, `member`, `every` and `related`.
- A field that stores the varying parameter in another type, as `digit α`
  does, stores it in a certified container.
- A nonuniform occurrence is a whole constructor field. Inside another type,
  as in `list (seq (α × α))`, it is refused with `datatype.non_regular`, which
  names the constructor and the expected form `seq α`. Codata observations
  and the fields of codata views are refused in the same way.
- The datatype is declared alone, not with `and`.

Constructors, `T.distinct`, `T.injective`, `T.cases`, `T.case` with its
equations and `T.inhabited` behave as for any datatype, at grade `I`. Because
the field `seq (α × α)` has another type than `seq α`, structural recursion at
the declared parameters does not reach it. `T.induct` therefore states case
analysis, with no hypothesis for a nonuniform field, and `T.recursion` is the
case principle.

Graded constructs a nonuniform datatype without new axioms, following
Minamide, Traytel and Blanchette. A regular datatype of trees records the
value of the parameter at any depth of containers, and the datatype consists
of the values whose trees have the depth that each field's position requires.

### Inhabitance

Datatypes must support their checked inhabitance construction. A declaration
such as `data loop = Loop loop` has no constructor-generated starting value and
is rejected. Use a comprehension to express an intentionally empty type.

Every datatype publishes `T.inhabited`, of the form
`(∃x : σ₁. ⊤) ⇒ … ⇒ ∃x : T. ⊤`, at grade `I`. A bounded search builds a value
from inhabitants of the type parameters and from what the declaration depends
on: its constructors, the constructors of the datatypes its fields use, and
theirs in turn, and the constants defined beside those types. The theorem
has a premise for each parameter that value needs. It is the same whatever
other theories are imported. The search does not follow a constructor into
ever larger types, as `Cons` of `seq` below would lead it.
If the search fails, Graded looks for the first constructor with no direct
or nested recursive fields. In a mutual group this excludes fields referring
to any member of the group. For each field type that the search cannot
inhabit, Graded adds an inhabitance premise after the parameter premises.
Where every constructor has such a field, the first constructor whose
recursive fields the search can fill, as `Nil` fills a list, serves instead:
`data t = Node void (list t)` is inhabited on condition that `void` is.
For example, suppose `empty` and `void` are empty comprehension types.

```text
data split = Again split | Left void nat | Right empty
```

The theorem is `(∃x : void. ⊤) ⇒ ∃x : split. ⊤` because `Left` is the first
non-recursive constructor and `nat` is inhabited. By contrast, for
`data mixed = Mixed empty | Plain nat` the search can build `Plain Zero`,
so the theorem has no premises. The same rules apply to records.

### Mutually recursive types

Declare mutually dependent types together, separated by `and`, with the same
parameters in the same order. The
[mutual-datatype tests](../../tests/packages/test_datatype_mutual.ml) construct a
tree/forest group whose tree constructor stores a forest and whose forest
constructors store trees and forests.

Each type has its own constructors, cases, induction and recursion. Individual
induction proves a predicate for that type alone. Fields of the other types
remain ordinary fields in the cases. The first type additionally
publishes `T.mutual_induct` and `T.mutual_recursion`, with one predicate or result
type per member of the group. Use those joint principles when the argument
requires properties or functions on both types at once.

Each member needs an inhabitance argument. Graded rejects the group if it
cannot construct a value for some member and every constructor of that
member requires a value from the group. The supported mutual form has no `deriving` clause and does not nest
one group member inside another type constructor.

## Nested datatypes

A recursive occurrence can sit inside a certified container, rather than being
an immediate constructor field. The package needs the container's map,
membership, universal predicate and relation laws; a familiar name alone is
not evidence of those laws.

For example, the [nested-datatype tests](../../tests/packages/test_datatype_nested.ml)
use the following rose-tree shape after loading `Data.List.Container`:

```text
import Data.List.Basic as List
import Data.List.Container

data rose α = Node α (List.list (rose α))
```

The two imports supply the list vocabulary and its certified container
interface. Induction requires the predicate of **every stored child**, through
`List.all`. Recursion receives the recursively computed results through
`List.map`. `rose.subterm` relates children to the node that stores them,
through list membership; `rose.subterm_well_founded` supports termination
arguments without assigning an artificial numerical size.

The same mechanism admits products, functions from a fixed domain and
compositions of certified containers. A function-valued recursive field can be
infinitely branching: the ordinal fixture has `Limit (ℕ → ordinal)`, with
induction hypothesis `∀n. P (f n)` in its limit case.

With one live parameter, derive `map`, `member`, `every` **and** `related`
to register a container. The first three alone do not suffice. In this
example, also open `Function.Basic` and `Relation.Basic`, as in the
[nesting tests](../../tests/packages/test_datatype_nested.ml).

```text
data shrub σ = Bush (List.list (shrub σ)) | Bud σ
  deriving (map, member, every, related)

data twig τ = Tip τ | Fork (shrub (twig τ)) (twig τ)
  deriving (map, member, every, related)
```

To compare two forks, `twig.related` uses `shrub.related` on their shrubs.
Graded proves by induction, using `List.related`, that this operation agrees
with the container relation. If both declarations also derive `eq`, the
equality test for `twig` compares shrubs using `shrub.equal_by`
([deriving instances](classes.md#adopt-existing-operations-instead-of-duplicating-them)).

`map`, `member`, `every` and `related` are derived for a datatype stored in a
product, a function space, a list or a list of lists, but not where a
container such as a list applies its map to a part of what it stores, as in
`List.list (ℕ × tree α)` or `Maybe.maybe (ℕ → tree α)`. Graded cannot derive
the laws for these shapes. Define the operations explicitly with `fun`.

A nested recursive occurrence must apply the type to its declared parameters
(a [nonuniform occurrence](#nonuniform-datatypes) is a field of its own),
and never occur to the left of an arrow. Constructor-based inhabitance is still
checked: a branching type with a base constructor can be inhabited, whereas the fixture
`data stream = Grow (ℕ → stream)` is refused. If container operations are missing,
[derive or adopt the interface](classes.md#deriving-instances)
before nesting.

Structural recursion can follow a container’s map, function application
and product projections. For `List.list (tree × string)` the following
expressions describe the same map.

- `List.map (λ(t, n). (f t, n)) children`
- `List.map (λp. (f (fst p), snd p)) children`
- `List.map (Product.map f identity) children`

Graded unfolds a definition such as `map_children f children` to recognise
the map. For structural recursion, the mapped body can use the recursive
component only as an argument to recursive calls.

Otherwise Graded tries [well-founded recursion on subterms](definitions.md#when-recursion-is-total).
In nested maps each element supplies a membership hypothesis. Together
these hypotheses must establish that the recursive argument belongs to
the nested field.

For example, suppose `data tree = Node (List.list (src tree × jn (ex tree)))`,
where `src`, `jn` and `ex` derive `map`, `member`, `every` and `related` as
in the [nested datatype tests](../../tests/packages/test_datatype_nested.ml).
Below, `q ∈ fst p` and `p ∈ xs` justify `m q`. The expression `ex.map m`
represents a call on each stored element.

```text
fun m : tree → ℕ where
  m (Node xs) = List.length (List.map (λp.
    (src.map (λq. Suc (m q)) (fst p), jn.map (ex.map m) (snd p))) xs)
```

The same reasoning applies to the universal predicate, the lifted relation
and the registered operations `equal_by` and `compare_by`. Their naturality
laws have the form `op G (map f v) = op (λx. G (f x)) v`. Graded analyses
`op F v` as a map of `F` over `v` followed by `op` with the identity on
the result. The public equations keep their original form.

Graded also expands partially applied functions to expose recursive calls.
For `data tree = Leaf ℕ | Branch (List.list tree)`, consider these clauses
from separate definitions. The first uses `fits : tree → tree → bool`.
Its recursive call `fits t v` has the hypothesis `t ∈ ts`.

```text
fits (Branch ts) u = (case u of Leaf m ⇒ False | Branch us ⇒ equal_by fits ts us)
small (Branch ts) = List.all small ts
```

Their induction rules have the hypotheses `∀t. t ∈ ts ⇒ …` for the stored
children.

A bounded quantifier over a container's members is its universal
predicate, by the interface's law `every P v = (∀x. member x v ⇒ P x)`.
So `small (Branch ts) = (∀t. t ∈ ts ⇒ small t)` is read as the clause
above, and its call `small t` has the hypothesis `t ∈ ts`.

A component of a stored pair also counts as stored. In
`List.map (λ(extra, child). (Maybe.map m extra, m child)) xs`, the argument
`child` comes from the second component of a member of `xs`. The other calls
to `m` use members of the first component. The result of the map need not
have the same shape as `xs`.

Register a naturality law with `[recursion]` to extend this treatment to
other operations. For example, `foldr g e (map f xs) = foldr (g ∘ f) e xs`
provides a membership hypothesis for the element passed to the folding
function, independently of the accumulator. Similarly, `Data.Maybe.Container`
registers `bind (map f m) g = bind m (g ∘ f)`. Inside `bind m (λx. …)`
the hypothesis `maybe.member x m` means exactly that `m` is `Just x`.

A membership law can also connect an operation’s result to its inputs.
For example, registering `(a, b) ∈ zip xs ys ⇒ a ∈ xs ∧ b ∈ ys` with
`[recursion]` shows that `t` in `allb (λ(t, v). fits t v) (zip ts us)`
belongs to `ts`. Without the law, Graded considers the lambda at every
argument. You can supply a `termination` clause instead.

The conclusion of a membership law may be a disjunction, and laws apply
in sequence. With `x ∈ reverse xs ⇒ x ∈ xs` and
`x ∈ xs ++ ys ⇒ x ∈ xs ∨ x ∈ ys` registered, a call on each `t` in
`map f (reverse l ++ reverse r)` is accepted when `l` and `r` are nested
arguments of the same constructor.

## Observational codata

Codata describes values through observations. For example, a stream has a
head and a tail, and the tail is itself a stream. The
[stream library](../../src/mathematics/Codata/Stream/Basic.grd) defines a
constant stream as follows.

```text
codata stream α where
  head : α,
  tail : stream α

cofun repeat : α → stream α where
  head (repeat x) = x |
  tail (repeat x) = repeat x
```

The head of `repeat x` is `x` and its tail is `repeat x`. Each observation
takes a finite step. `stream.coinduct` proves equality by matching observations;
`stream.inhabited` records the necessary inhabitance conditions;
`unfold_stream` and `stream.unfold` give the corecursor and its equations.
Indexed observations, such as `child : nat → tree α`, describe families of
continuations.

A `cofun` must cover all observations. Its input patterns support the
[patterns and guards](definitions.md#patterns-are-ordered) of `fun`. The automatic
fragment checks that recursive results provide continuing values without being
inspected. Outside it, a `productivity proof … qed` must establish the complete
unique-solution obligation. General proved equations are facts, not automatic
rewrite rules.

### Constructor views of codata

Codata can expose a finite layer of constructors. The following example
requires the prelude for the generated layer’s enumeration of positions.

```text
codata lazy_list α = Done | More α (lazy_list α)

cofun copy : lazy_list α → lazy_list α where
  copy Done = Done |
  copy (More x xs) = More x (copy xs)
```

This is an excerpt from the [codata-view tests](../../tests/packages/test_codata_view.ml).
The constructor form builds a layer datatype, a `lazy_list.view` observation,
constructor functions and case analysis. It proves cases, distinctness,
injectivity and extensionality from those constructions. A recursive field
must hold the codata directly at its declared parameters.

Corecursion supplies every recursive field, so codata declared with
constructors is inhabited whenever the search builds a layer. When it builds
none, the codata is inhabited on condition of the other fields of its first
constructor: `codata waiting = Wait empty waiting | Stop empty empty`
publishes `(∃x : empty. ⊤) ⇒ ∃x : waiting. ⊤`. An observation of an empty type
is likewise a premise of `T.inhabited` for observational codata.

Constructor-shaped `cofun` equations are translated to observation equations.
Their checked rewrites are `copy.simps`; `copy.equations` states the original
constructor equations. General equations that unfold a function into itself
are not added to the simplifier automatically. An equation restricted to
constructor inputs can be registered explicitly when appropriate.

These constructors are a **view**, not a finite datatype recursion principle.
A `fun` may inspect the view while recursing on another finite argument; it
cannot justify structural recursion on the codata itself. For a single
observation that is exactly such a finite layer, use the constructor form;
writing that layer by hand as observational codata is rejected with this form
suggested.

## Registered datatype interfaces

A datatype with one live parameter becomes a certified container when `map`,
`member`, `every` and `related` have all been derived or adopted. Compatibility
is checked from constructor equations and laws, including at the requested type
instance. Existing public operations keep their names. The library's
`Data.List.Container` and `Data.Maybe.Container` are examples.

These interfaces also describe observations with finite branching. An
observation can return a list of continuing values, and coinduction uses
the registered relator to compare the lists. The codata adds to the simplifier the
observations of an unfolding, as
`children (unfold_rose step s) = map (unfold_rose step) (snd (step s))`, and the
equations of the maps and relations made for its observations. The registered
interface's equations, and the definitions they are stated through, stay with
the theories that own them. For suitable recursive observation datatypes,
the package derives a public `<codata>.<observation>.related` relation. It can
combine direct continuations and different certified field functors in one
constructor. Recursive outer polynomials still require one shared live
argument; arbitrary combinations of different live arguments are rejected.

Optional container interfaces support derived equality, comparison and size.
Their absence does not invalidate an already checked type; it limits which
later derivations are available. The [classes chapter](classes.md#deriving-instances)
explains those requests and their conditions.

## Quotients without chosen representatives

A quotient requires an equivalence proof, not a representative-selection
operation. For example, [the multiset library](../../src/mathematics/Data/Multiset/Basic.grd)
identifies lists related by permutation:

```text
quotient multiset α = list α / Permutation.permutation via of_list
```

This declaration is an excerpt: its source imports the list and permutation
interfaces and follows the declaration with the equivalence proof. `of_list`
maps a list to its class. The generated `multiset.eq_iff` characterises equality
of classes; `cases`, `induct` and `lift` support reasoning and construction.
No canonical list has been chosen for a multiset.

To define an operation on classes, give a
[specification](definitions.md#specifications-and-unique-existence) and use the
`quotient` method to reduce it to respectfulness: equivalent inputs must give
equivalent outputs. That obligation is the mathematical reason the operation
is well defined.
