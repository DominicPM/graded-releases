# Type classes

A type class packages operations with the laws that make them useful. It lets
a definition or theorem work with any lawful implementation, while an instance
supplies one implementation at a particular type. For background, see
[definitions](definitions.md) and [proofs](statements-and-proofs.md).

## Declare operations and their laws together

The library's [preorder class](../../src/mathematics/Prelude/Order.grd) is a small
example:

```text
class preorder α where
  le : α → α → prop
  satisfying
    refl: le x x,
    trans: le x y ⇒ le y z ⇒ le x z
```

Use the existing declaration in `Prelude.Order`. Separate methods and laws
with commas. Each may carry its own `///` documentation. Commas inside a law's
terms remain part of the term unless the following text starts another named
law.

Write the superclass context before the subclass name. The same source
declares `order` with `class preorder α ⇒ order α where`. This inherits the
preorder operations and laws and adds antisymmetry.

A class-generic statement fixes the class context, for example
`fixes α : {preorder}`, then states its ordinary variables and assumptions.
An operation name such as `le` obtains its dictionary from the type at that
occurrence. A preorder comparison is a proposition. Totality and decidability require
additional laws.

## Dictionaries and grades

A class is itself a type of lawful operation bundles. A constraint is therefore
an ordinary dictionary parameter in the underlying theorem. A generic law quantifies over these dictionaries.

Dictionary arguments are inferred in normal terms and hidden again when
printed. `@name` keeps all arguments explicit, including dictionaries, when an
operation itself must be passed as a function. Ordinary mathematical uses
should retain implicit dictionaries and the library's notation.

Each class `K` provides a theorem `K.dictionary_intro` for constructing local
evidence. Supply the superclass dictionaries followed by the operations in
declaration order. Prove the conjunction of the class laws, including any
equations required for superclass coherence. A class without laws omits this
premise. The conclusion gives a dictionary whose projections equal the
supplied values. This leaves instance search unchanged.

For example, if `pointed α` has operations `point : α` and `step : α → α`
with law `step point = point`, then `pointed.dictionary_intro` gives
`∀x f. f x = x ⇒ (∃d : pointed α. @point d = x ∧ @step d = f)`.

The dictionary constant for an instance carries the grade of its construction
and law proofs. Using a classically justified instance can therefore raise a
theorem's actual grade even if its displayed statement contains no classical
connective. Conversely, a generic theorem can remain constructive because it
assumes a lawful dictionary rather than selecting a classical implementation.

Types may still be empty. Some classes provide an inhabitant through an
operation such as `0`; a general class constraint should not be treated as an
inhabitance assumption unless its interface provides one.

Graded's classes are first-order classes of types. Higher-kinded constructor
classes, such as a class whose parameter is a type constructor `F` and whose
method maps between `F α` and `F β`, are not expressed by this mechanism.
Structural maps are supplied by [derivations](#deriving-instances) instead.

## Implement an instance atomically

An instance body uses ordinary local `def` or `fun` declarations for its methods,
then proves the class laws. Those definitions inherit the instance's dictionary
parameters. Their short names are visible in its body and proof; public
qualified names live beneath the generated instance name.

Graded publishes the methods and instance together once the proof of its laws
passes. The instance's `unfoldings` bundle gives the implementation equations.
Graded resolves superclass evidence automatically. The subclass instance
proves the laws it adds.

Instance heads have a restricted shape:

| Head | Use and restriction |
| --- | --- |
| A type constructor at distinct variables, such as `α → β` | A uniform implementation for that constructor. |
| A type variable supported by the class context | An implementation derived from the available constraints. |
| A closed type, such as a particular type numeral | An implementation at that exact type. |

Coherence is global across loaded ancestry, including hidden private imports.
A class can have separate closed instances with the same outer constructor, or
one generic instance at that constructor, but not overlapping versions of both.
Otherwise specialising a generic theorem could select a different dictionary
from a theorem stated directly at the specialised type. Conflicts are rejected
at declaration or when imports are joined; visibility does not waive the check.

## Deriving instances

A derivation constructs operations and proves their laws. First register a scheme with the vocabulary and facts the derivation needs.
Then request that derivation in the datatype declaration.

For example, importing
[Foundations.DecidableEquality](../../src/mathematics/Foundations/DecidableEquality.grd)
makes its `eq` derivation available. The
[dictionary tests](../../tests/codegen/test_dictionary_codegen.ml) request
equality for a parameterised box:

```text
data box α = Box α
  deriving eq
```

The derived instance needs equality for α, compares constructor tags and fields,
and proves reflection of the Boolean test from the datatype laws and the field
instances. It does not add decidable equality to every type. The library's real
numbers, for example, should not acquire such an instance merely because a
client wants an executable comparison.

Use a standalone `deriving … for T` request when T was already declared or its
derivation registration was imported later. Several requests are grouped with
parentheses, as in `deriving (eq, finite_index)`. Their order matters when one
construction needs another's interface.

### Available schemes and their mathematical choices

| Request / scheme | Construction and conditions |
| --- | --- |
| `eq` / `structural_equality` | Boolean equality from constructor distinctness/injectivity and equality of fields. |
| `decidable_order` / `lexicographic_order` | The preorder, order, linear-order and decidable-order instance chain, using declaration order and lexicographic fields. |
| `finite_index` / `finite_enumeration` | A finite collection of every value, from finite field instances; recursive datatypes are rejected. |
| `map` / `structural_map` | Transform each live parameter, with identity/composition laws. |
| `member` / `structural_member` | Relate an element to the stored values of a live parameter. |
| `every` / `structural_every` | Require a predicate of every stored value. |
| `related` / `structural_related` | Lift element relations through the datatype, with checked relation laws. |
| `size` / `structural_size` | Count constructors and the recursively stored values, with strict-size laws. |
| `discriminators` / `discriminators` | Boolean constructor tests with reflection theorems. |

Scheme registrations are recognised by their law shapes, not hard-coded library
names. The registrations live with their mathematical vocabulary:
`Foundations.DecidableEquality`, `Order.Linear`, `Sets.Finite.Index`,
`Arithmetic.Natural.Bounds` and `Data.Boolean.Basic` are useful entry points.

The default derivation grade is `I`. A request such as
`deriving (at grade C) eq` explicitly allows a stronger construction. Missing
field instances, an already existing conflicting instance, unavailable
container evidence or evidence above the permitted grade cause a refusal.

A derived order is a **representation order**. Earlier constructors precede
later ones and equal constructor tags lead to fieldwise lexicographic
comparison. It can be useful for enumeration or generated code without being
the subject's intended mathematical order. At an enumeration, comparison and
equality can use the compact `T.index` interface instead of a quadratic family
of pairwise constructor cases.

### Live parameters and structural laws

A parameter is live where it occurs as stored data, in a product component or
in the result of a function from a fixed domain. An occurrence in a function's
domain is not a live position. With several live parameters, maps and relators
take one function or relation per parameter; membership and universal
operations are indexed by parameter position. A request with no live parameter
is refused.

A field may also store a live parameter in a type with a registered
container interface, such as `list σ` or `list (list σ)`. All four
operations then pass through that container's operations: in
`data two_lists σ = TwoLists (list σ) (list σ)`, membership is
`member y l ∨ member y r` and the relation lift is `List.related R`
on each list. The laws follow from the container's laws, and the four
operations register `two_lists` as a container in turn, so another
datatype may be stored in it. So is a datatype that also stores itself
in a container, such as `data skew_tree σ = Node σ (list σ) (list
(skew_tree σ))`: its positions run through the lists of trees and end at
the element or at a position of the first list, and a bootstrapped heap
`data boot σ = Empty | Boot σ (skew_tree (boot σ))` may then be stored in
it.

When deriving `map` alone, Graded can also follow a parameter through one
or more single-parameter datatypes whose maps have already been derived or
adopted. For example, a field of type `list (assignment σ)` is mapped by
`List.map (assignment.map f)`. Graded uses the identity and composition
laws of both maps to prove the corresponding laws for the new datatype.

The simplifier uses the derived equations. The public laws cover identity and
composition for maps, equality, monotonicity, converse and composition for
relations, and how membership and the universal predicate interact with maps
and relations. Laws requiring
two operations are established when the second operation becomes available.

`T.map_congruence` lets a proof rewrite the mapped function under a membership
hypothesis. It is published as a congruence fact but is not automatically
registered as one. Use `simp cong: T.map_congruence` when the local proof needs
that behaviour; the resulting guard is what makes a nested induction hypothesis
applicable to a stored child.

### Adopt existing operations instead of duplicating them

A standalone request may bind an existing public operation to the structural
role it already implements and cite its equations. The package checks those
equations and proves the structural laws for the actual operation. If an
equation fails, Graded rejects the request.

The list library adopts its map, membership and universal predicate in
[Data.List.Basic](../../src/mathematics/Data/List/Basic.grd), then adopts its
pointwise relation in
[Data.List.Container](../../src/mathematics/Data/List/Container.grd). Together these
four operations register the one-live-parameter container interface used by
[nested datatypes and codata](types-and-data.md#registered-datatype-interfaces).
Operations retain their existing names; structural laws are published beneath
the datatype.

Optional roles extend that interface:

| Role | Used by a datatype stored in the container |
| --- | --- |
| `equal_by` | Compare stored values with the recursive element test. |
| `compare_by` | Compare stored values lexicographically, passing a settling value for equal elements. |
| `total` | Sum natural-number contributions, allowing recursive size to count stored children. |

The cited laws certify these roles too. Binding an optional role without
registering a container interface is rejected.

A datatype that derives `eq` in the same request as the four container
operations, as `deriving (eq, map, member, every, related)`, records its own
`equal_by`. `T.equal_by r` tests two values as the derived equality does, with
`r` in place of the test of the live parameter. It publishes `T.equal_by.simps`,
`T.equal_by_map` and `T.equal_by_reflects`, so a datatype stored in `T` derives
`eq` in turn. A field of a fixed type needs an instance without a context. When
a field has no such test, or the request adopts `equal_by`, nothing is
recorded. A later derivation that needs this role then requires separate evidence.

### Sizes, finite indices and discriminators

`size` counts constructors, ignoring nonrecursive fields. For nested recursive
fields it uses the container's recorded total. It publishes `T.size.simps`,
strict-child laws such as `T.size_child`, and membership-based strictness such
as `T.size_member` for stored children. A function-space container without a
total may support nested recursion but not a numerical size derivation. Use a
subterm relation when size is not the natural argument.

`finite_index` enumerates nonrecursive constructor products using the available
finite field instances. Equality is needed by the finite-set operations, so a
request often derives `eq` first. The resulting index structure is proved by
cases, with explicit witnesses for the constructor fields.

`discriminators` converts each constructor name to lower snake case and
adds `is_`. For `ReadMemory` it generates the test `T.is_read_memory` and
the theorem `T.is_read_memory_iff` characterising when the test succeeds.
When names coincide, as for `ABC` and `Abc`, Graded adds numbers, skipping
names already in use. Here it generates `T.is_abc1` and `T.is_abc2`. The
package requires an explicit request because the number of equations grows
quadratically with the number of constructors. Enumerations use their equality test to distinguish tags, and a
single-constructor datatype is not a discriminator target.
