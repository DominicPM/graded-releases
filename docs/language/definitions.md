# Definitions

Choose a definition form that fits how you specify the value and establish
its existence.
For an equation over variables, use `def`. For ordered pattern clauses and
terminating recursion, use `fun`. For a uniquely characterised object, use
`specification`. For recursion that may diverge, use `partial fun` and reason
about its domain or its delayed computation.

This chapter builds on [types and data](types-and-data.md). List examples need
the list interface; numeral and recursion examples use the prelude and any
arithmetic laws their proofs cite.

## Choose the definition form

| Form | Main obligation | How proofs use it |
| --- | --- | --- |
| `def f : … where …` | A nonrecursive defining equation over variables. | Unfold `f.def` explicitly. |
| `fun f : … where …` | Complete ordered patterns and justified termination. | Completed equations are `f.simps`, normally simplification rules. |
| `specification f : … where …` | Exactly one value satisfies the characterisation. | Use the checked fact `f.spec`. |
| `partial fun f : … where …` | A supported relational reading of the equations. | Use its graph, terminating domain and convergence laws. |
| `cofun f : … where …` | Productive observations, or a proved unique solution. | See [codata](types-and-data.md#observational-codata). |

A `def` does not unfold automatically just because its name occurs in a goal.
This keeps the interface abstract. For `fun`, Graded normally registers the
constructor equations as simplification rules. Put `[simp del]` immediately
after the function name to keep them out of the simplifier. You can still cite
them as `f.simps`. This declaration flag is specific to `fun`.

A `def` may instead be marked `[oracle]` after its name, as in
`def hint [oracle] : list ℕ → list ℕ where hint ks = ks`. Its equation is an
ordinary definition and gives the constant a reference value, but an export
may replace the constant by any code of its type, such as a floating-point
heuristic, without a semantic contract (see
[the code generator](../../src/codegen/README.md)). A search may consult an
oracle for a hint if the checker verifies the resulting certificate. Graded
rejects a certified search registration if its checker, interpretation or
soundness statement refers to an oracle, directly or indirectly. Declare an
oracle as a plain theory definition without patterns, outside locales and
instances.

## Patterns are ordered

The first clause that matches the complete argument vector determines the
result. Coverage is mandatory: a total function cannot fill an uncovered case
with an arbitrary element of a possibly empty result type. A clause made
unreachable by earlier clauses is rejected.

Patterns can be variables, `_`, tuples and nested constructor applications.
The checker completes overlapping clauses into disjoint equations. Thus a
final two-argument catch-all may produce several `f.simps` facts, rather than
one unconditional catch-all rewrite.

The richer pattern forms are shared with `case … of`:

| Form | Meaning and restriction |
| --- | --- |
| `_` | Match without binding a name. |
| `(p \| q)` | Try alternatives in order; both bind the same names at the same types. |
| `p as whole` | Bind the complete value as well as its components. |
| `p when b` | Match p, then require the Boolean expression b to be `True`. |
| A declared `pattern` alias | Expand a typed, hygienic pattern abbreviation. |
| A literal | Compare with the literal using the available decidable-equality interface. |

Each variable can occur only once in a pattern. To require equality, bind
different names and state or test the equality separately.
Parenthesise alternatives and pattern arguments containing `as` or `when`;
`as` binds more tightly than `when`.

### Guards and aliases

A guard is a Boolean computation, not a proposition requiring an implicit
classical decision. A guard inside a pattern sees that pattern's bindings and
the enclosing lexical context, not the bindings of sibling arguments. A
whole-equation guard sees all the arguments.

This example combines a record, an alias and a guard. See the
[pattern tests](../../tests/mathematics/test_patterns.ml) for further examples.

```text
structure flag_box = flag : bool
pattern Enabled : flag_box = mk_flag_box True

fun sample : flag_box → bool where
  sample ((Enabled as whole) when flag whole) = False |
  sample _ = True
```

Use `open import Data.Boolean.Basic` for this example. `Enabled` is an
abbreviation in patterns, not a new constructor or axiom. An alias can be
polymorphic and parameterised; every parameter must be bound exactly once,
with no additional named bindings. Its constructors and guard constants
resolve where the alias is declared. Expansion freshens internal bindings.
`hide pattern Name` hides the alias in the current scope.

Guards preserve the order of alternatives. In `(p | q) when b`, a match
against `p` selects that alternative. If `b` then fails, matching resumes at
the next clause. A failing guard *inside* p can allow q to be tried.
Supply an unguarded fallback unless the patterns and constant Boolean tests
already establish coverage. The checker does not solve arbitrary guard
satisfiability.

### Literal patterns

The [literal-pattern tests](../../tests/packages/test_literal_patterns.ml) use
string and natural-number interfaces for a small register decoder:

```text
fun register_number : string → ℕ where
  register_number "x0" = 0 |
  register_number "sp" = 31 |
  register_number _ = 32
```

The last equation is conditional on the input differing from both earlier
strings. `simp` can settle these tests on closed literals. The same facility
handles numerals, negated numerals and character literals when the type has the
required equality instance. A column of literals needs a catch-all; it does not
exhaust an infinite type by naming a few values.

Literal equality comes from the class recognised by the registered
`structural_equality` derivation, ordinarily the library's `eq`. A literal binds
no variables. A nonconstructor literal cannot share a pattern column with
constructor patterns; string literals can do so because their expansion is a
list of characters. Guard conditions and earlier failed tests appear in the
completed equations and in the function's case and induction rules.

## When recursion is total

For ordinary structural recursion, every recursive call descends through the
same chosen datatype argument; other arguments can change. Certified nested
containers also provide structural paths, as described under
[nested datatypes](types-and-data.md#nested-datatypes).

When immediate structural recursion is insufficient, the checker tries a
lexicographic order over datatype subterms. This supports deeper pattern
matches and nested calls. Consider the
[library definition of Ackermann’s function](../../src/mathematics/Computability/Ackermann.grd).

```text
fun ackermann : ℕ → ℕ → ℕ where
  ackermann Zero n = Suc n |
  ackermann (Suc m) Zero = ackermann m (Suc Zero) |
  ackermann (Suc m) (Suc n) = ackermann m (ackermann (Suc m) n)
```

In the last clause the inner call reduces `Suc n` to `n` and keeps `Suc m`
fixed. The outer call reduces `Suc m` to `m`, so the second argument can
increase. Both calls decrease the pair in lexicographic order. Graded proves
this using the subterm relations.

If the search fails, inspect the call matrix in the diagnostic. Its entries
mark a decrease (`<`), an unchanged argument (`=`) or an unknown relation
(`?`). Start with the calls listed below the matrix. Every argument of
those calls is marked `?`, though the first non-structural call may occur
earlier.

### State a different well-founded order

A `termination relation (R)` clause compares the tuple of a recursive call's
arguments with the tuple of the current arguments, in that order. The following
proof must establish well-foundedness and each required decrease. It may use
the branch conditions that actually reach a call, including Boolean tests.

For example, these two functions interleave lists.

```text
fun weave : list α → list α → list α and weave_back : list α → list α → list α where
  weave [] ys = ys |
  weave (x # xs) ys = x # weave_back ys xs |
  weave_back [] xs = xs |
  weave_back (y # ys) xs = y # weave xs ys
termination relation (measure (λ(xs, ys). length xs + length ys))
by (auto simp: uncurry.def intro: measure_well_founded)
```

This is an excerpt from [the function tests](../../tests/mathematics/test_function.ml);
it requires their list, length, measure and arithmetic interfaces. The sum of
the two lengths decreases although the functions exchange argument roles.
The explicit facts in the final method justify the chosen measure.

A well-founded construction supplies its equations and uniqueness theorem,
`f.equations` and `f.unique`, as well as the normal function interface. A
termination clause for a definition already accepted by automatic subterm
search is unnecessary and produces `recursion.unnecessary_termination`.
Polymorphic recursion is not supported in functions: every recursive call is at
the type of the header. A call at another instance, such as `depth [(x, x)]` in
the definition of `depth : list α → ℕ`, is refused with a diagnostic naming the
function, its declared type and the type at which the call was made. A
[nonuniform datatype](types-and-data.md#nonuniform-datatypes) offers case
analysis and its case principle, which do not recurse across its instances.

### Functions defined together

There are two supported mutual forms, with different requirements:

- Functions over one mutually declared datatype group use that group's joint
  recursion. There is one function on each type, and cross-calls descend to
  immediate fields of the called function's type. This form takes no class
  context.
- Other mutual functions must have the same argument types. They are built
  through one function returning a tuple of results, with subterm-based or
  explicit well-founded termination. The `weave` example uses this form.

Different argument types outside a structural datatype group are rejected.
A `[simp del]` flag after the first function name covers the entire group.
The bodies of functions defined together are ordinary terms, so a `case` in
a body may have several alternatives; the clauses' patterns must be
constructor applications, tuples and variables.

## Follow the generated recursion interface

Every total `fun` supplies `f.simps`, `f.cases` and `f.induct`. The equations
are the completed, disjoint clauses, so the number of cases can exceed the
number of written clauses.

`f.induct` follows the computation: each recursive call contributes an
induction hypothesis under the guards that reach it. Invoke a multi-argument
rule with `induct xs ys rule: f.induct`. Its cases are `eq1`, `eq2`, …, named
after the clauses. Every completed instance of a clause has the clause's
name, and the instances of one clause are adjacent, so they form one group.
Each `case eq2` enters the next unfinished instance of the second clause, so
a proof writes one `case eq2` block for each instance, in order, without
counting the completion:

```text
fun zip2 : list α → list β → list (α × β) where
  zip2 (x # xs) (y # ys) = (x, y) # zip2 xs ys |
  zip2 _ _ = []

lemma zip2_shorter:
  shows length (zip2 xs ys) ≤ length xs
proof (induct xs ys rule: zip2.induct)
  case (eq1 x xs y ys)
  show ?case
    using eq1.IH
    by simp
next
  case (eq2 ys)
  show ?case
    by simp
next
  case (eq2 x xs)
  show ?case
    by simp
qed
```

The second clause is completed into `zip2 [] l` and `zip2 (x # xs) []`,
so `eq2` is entered twice, once for each instance, in that order. The
[function tests](../../tests/mathematics/test_function.ml) check this proof.

A completed instance names a variable its clause wrote by the
clause's name. A variable the completion introduced, a field of a variable
the clause matched as a whole, is named after the field: by the name its
datatype declares, or else by the name another clause gives that field. If
another variable of the instance already has that name, the field is
numbered with the next free subscript, as `t₃` beside `t₁` and `t₂`; the
clause's own names are never primed.

`f.cases` describes which argument shapes and tests reach the clauses without
adding recursive hypotheses.

The first function in a mutual group also publishes `f.mutual_induct`, with
one predicate per function. Branch names identify the function and equation,
as in `mirror_forest_eq2`, and are shared by the instances of one equation. Use `taking` to supply those predicates explicitly
when inference cannot determine the intended simultaneous properties.

## Compute by proved code equations

A direct definition can be inefficient to compute. Prove equivalent equations
and mark the lemma `[code]` to use them for `compute`, certified search and
code generation. The
[code-equation tests](../../tests/codegen/test_code_equations.ml) reverse a
list through an accumulator:

```text
lemma backwards_code [code]:
  shows backwards xs = reverse_onto xs Nil
by (simp add: reverse_onto_backwards)
```

Code equations are theorems. The kernel checks every rewrite that uses
one during computation. Each
left side must apply the constant to variables and constructor patterns, as
the equations of a `fun` do; `backwards (xs ++ [x]) = …` is refused with a
diagnostic naming the constant. Code equations take precedence over the
definition's presentation in every theory whose ancestry holds them, whatever
the order of its imports, and two different sets of code equations for one
constant conflict. A reflective
checker computes with code equations only where its registration exports them.

A class-constrained constant may also be given code equations at one
instance. Each left side then applies the constant to the same closed
instance dictionaries, at a type such as `ℚ`, before its variables and
constructor patterns. The equations present the constant only at that
instance, ahead of its other presentations, and leave it unchanged at
every other instance. This lets a constant that is specified generically,
or computed generically by a slower method, compute at a carrier where a
direct algorithm is known, without a generic theory importing its
instances. For example, the floor operation on an Archimedean field is specified by
inequalities. On the rationals, one integer division suffices. Here is how to
register that algorithm using the [rational floor theorem](../../src/mathematics/Arithmetic/Rational/Floor.grd).

```text
lemma floor_code [code]:
  fixes q : ℚ
  shows floor q = floor_by_division q
by (simp only: floor_by_division_floor)
```

A set of code equations either takes the dictionaries as variables or
applies the constant to one closed instance in every equation; any other
dictionary arguments are refused. Two different sets of code equations at
one constant and instance conflict.

## Defaults guide inference, not the kernel

A definition may give an otherwise undetermined type variable a default after
its type and before `where`. The
[type-default tests](../../tests/language/test_type_default.ml) use:

```text
def identity : α → α default α = nat where identity x = x
```

The constant remains polymorphic. A use of `identity x` defaults to naturals
only if the surrounding term or **whole statement** leaves α undetermined.
An explicit result type, a fixed variable's type or an argument position wins
over the default. Later assumptions or the conclusion can therefore determine
a type used in an earlier assumption.

`def`, `fun` and `specification` support defaults. Separate several bindings by
commas. A default must name a type variable of the declaration and use its
other type variables without forming a dependency cycle. An unresolved default
is diagnosed where a dictionary needs the type, rather than silently selecting
an arbitrary instance. Defaults travel with a loaded constant but add no kernel
axioms or specialised copies of it.

## Specifications and unique existence

A specification introduces the uniquely characterised value after its proof
succeeds. This gives an operation without making an additional choice
assumption. Mere existence does not supply that unique characterisation.

The [document tests](../../tests/frontend/test_theory_document.ml) check a
minimal example using only propositions:

```text
specification chosen [simp] : prop where chosen = ⊤
by (unique; (witness (⊤) | intro); simp)
```

The obligation establishes both existence and uniqueness; `chosen.spec` then
states the proved characterisation. The `[simp]` attribute also registers it
with the simplifier. In a substantial example, the
specification can describe cases or properties instead of exposing one
computational body. Quotient operations use this mechanism with a
[respectfulness proof](types-and-data.md#quotients-without-chosen-representatives).
The kernel still checks the supplied theorem before declaring the constant.

## Partial functions: separate a graph from a result

A partial function can diverge on some inputs. For example, this function
from the [partial function tests](../../tests/frontend/test_partial_function.ml)
halves even numbers and loops on odd ones. It needs only the prelude.

```text
partial fun half : nat → nat where
  half Zero = Zero |
  half (Suc Zero) = half (Suc Zero) |
  half (Suc (Suc n)) = Suc (half n)
```

The declaration has two connected readings:

| Interface | What it says |
| --- | --- |
| `half.graph n r` | The equations' least graph relates n to result r. |
| `half.terminates n` | Some graph result exists. |
| `half.terminating`, represented by `half.argument` | The type of inputs in that domain, possibly empty. |
| `half.result` | The unique result at an element of the terminating-input type. |
| `half : nat → delay nat` | A total delayed computation, which may take steps forever. |

`half.deterministic` proves that graph results agree. Its graph introduction,
case and induction laws support direct relational proofs; `half.domain_induct`
supports reasoning over terminating arguments. `half.result_graph` connects
the terminating-input operation to the graph. Equations about `half.result`
refer to domain elements, not arbitrary naturals outside the domain.

Graded builds the delayed computation from `half.step` and a fixpoint in
`Prelude.Delay`. The fact `half.converges` relates its returned values to the
graph. The fact `half.unfold` describes one unfolding **up to convergence**,
without fixing how many delay steps each computation takes. The notation `⇓` is in
the `delay.Notation` bundle.

No termination clause or `[simp del]` attribute belongs on `partial fun`.
Recursive calls under arbitrary binders are refused, as is a result-only type
variable that cannot be determined from the arguments. Recognised local
`let` bindings are supported: they name a value and preserve its graph reading.

Class-constrained partial functions carry dictionaries in their calls. Their
`f.call` packages those dictionaries with the ordinary arguments; domain laws
therefore use `f.argument t = f.call xs`. This prevents an element proved
terminating with one dictionary from silently being used at another. These
constructions remain constructive; no value is assigned to a divergent call.
