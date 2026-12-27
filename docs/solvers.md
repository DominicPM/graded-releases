# Prove with SAT and SMT

Use `sat` to reason about combinations of truth values and `smt` when the
argument also depends on equality, arithmetic or other supported theories.
The examples below show how to state a problem, select facts and interpret
a refusal. First read [Prove a first theorem](first-theory.md). The
[method reference](language/statements-and-proofs.md#select-a-proof-method-by-the-task)
lists the exact fragments and options.

The Graded excerpts below come from the linked checked theories.

## What the solvers prove

Both methods use the goal and the facts chained to it with `using`. They do
not search the library or the ambient context. Native search runs outside
the kernel. The method uses the resulting certificate to reconstruct a
proof by kernel inferences. The proof must match the original statement,
hypotheses and grade.

The [CDCL completeness theorem](../src/mathematics/Logic/Propositional/SAT/CDCL/Completeness.grd)
gives a step bound for the default Boolean solver. On a well-formed input,
the solver returns a checked model or a checked LRAT refutation once it has
that many steps.
The [DIMACS reader](../src/mathematics/Logic/Propositional/CNF/DIMACS.grd)
checks that every literal names a variable declared in the header. For
any file it accepts, the bound depends only on the variable count in
the header. Given that many steps, the [DIMACS solver](../src/mathematics/Logic/Propositional/SAT/Program.grd)
returns the text of a satisfying assignment or reports unsatisfiability and writes
the checked proof as LRAT text. The proof covers the steps passed to the
writer. It does not establish that reading the text back recovers those steps.

The checked solver also has a version with a conflict limit. For every
well-formed input there is a limit above which the same step bound
suffices. The `sat` method can still run out of work during preparation,
search or proof reconstruction.

The SAT tactic, [`graded_cli sat`](#dimacs-files-from-the-command-line),
[incremental SMT](../src/mathematics/Logic/SMT/Core/Incremental.grd) and
[weighted MaxSAT](../src/mathematics/Optimisation/MaxSAT/Reflection.grd)
share a [single OCaml export](../src/automation/solvers/profiles/smt_engine.toml)
of the CDCL solver. The generator checks that the standalone SAT entry
points can update their working arrays in place. Incremental calls can
retain earlier versions when a later query still needs them.
The step bound above applies to the default Boolean search. It gives no
bound on the number of calls an optimiser or an SMT solver may need.

The [arithmetic formula solver](../src/mathematics/Logic/SMT/Solver.grd)
uses the same Boolean solver. It checks whether a complete Boolean
assignment is consistent with the arithmetic constraints. A conflict
rules out that assignment in the next search. The [completeness theorem
for this combination](../src/mathematics/Logic/SMT/Combination.grd) requires
the theory solver to produce a checked conflict or an acceptable model
for every complete assignment. A theory solver that runs out of steps
can still return `Unknown`.

The reconstruction is constructive where the problem allows it. Case splits
on Boolean values, on decidable equalities and on linear comparisons keep a
proof at grade `I`, as in the following proof examples. An
arbitrary proposition is not decidable at `I`, and neither method silently
adds excluded middle; a statement that needs it must declare a stronger
grade.

## A puzzle by `sat`

On Smullyan's island every native is a knight, whose statements are true, or
a knave, whose statements are false. In
[`Logic.Propositional.SAT.Examples.Knights`](../src/mathematics/Logic/Propositional/SAT/Examples/Knights.grd)
a native's type is a Boolean, true for a knight, and a native of type `k`
can say `p` when `lift k` and `p` are equivalent.

```text
def says : bool → prop → prop where
  says k p = (lift k ⇔ p)

/// The liar's sentence: no native can say "I am a knave". A knight would be
/// lying and a knave would be telling the truth.
example no_native_claims_knavery:
  fixes a : bool
  shows ¬says a (¬lift a)
by (simp only: says.def; sat)
```

`sat` reasons about the propositional structure of a goal and treats
everything else as an opaque atom, so a definition it should see through is
unfolded first, here by `simp only: says.def`. Representing the natives'
types by Booleans, rather than by arbitrary propositions, is what keeps the
puzzle decidable and the theorem at grade `I`.

For a finite set of numbered vertices, use bounded quantifiers.
Use `bounded_quantifiers` to expand them before `sat` runs. In
[Ramsey](../src/mathematics/Logic/Propositional/SAT/Examples/Ramsey.grd)
a Boolean gives the colour of each edge. Three vertices form a
monochromatic triangle if all three edges have the same colour.
Every two-colouring of the complete graph on six vertices contains
such a triangle, so $R(3,3) \le 6$.

```text
def monochromatic_triangle : (ℕ → ℕ → bool) → bool → ℕ → prop where
  monochromatic_triangle colouring colour n =
    ∃i < n. ∃j < i. ∃k < j. colouring k j = colour ∧ colouring k i = colour ∧ colouring j i = colour

theorem triangle_forced_six:
  fixes colouring : ℕ → ℕ → bool
  shows monochromatic_triangle colouring True 6 ∨ monochromatic_triangle colouring False 6
by (simp only: monochromatic_triangle.def bounded_quantifiers true_iff false_iff; sat)
```

For five vertices we can colour the edges of a pentagon one colour and
its diagonals the other. Neither colour forms a triangle. To prove the
existential statement, `sat` searches for a model. It turns the model into
a table of witnesses and the kernel checks that substituting them reduces
the formula to `⊤`. The unknowns may be propositions, values of an
enumeration such as `bool`, or functions from natural numbers to either.
The body must depend only on those unknowns.

```text
theorem triangle_avoided_five:
  shows ∃colouring. ¬monochromatic_triangle colouring True 5 ∧ ¬monochromatic_triangle colouring False 5
by (simp only: monochromatic_triangle.def bounded_quantifiers true_iff false_iff; sat)
```

An atom may compare entries, as `colour (a + d) = colour a` does; citing
`literal_arithmetic` and `literal_comparison` beside `bounded_quantifiers`
evaluates the instances' arithmetic first. When the body has no model,
`sat` reports that no witness exists.

A bound such as `c 3 < r`, with a numeral for `r`, gives `sat` a finite
range to consider. The kernel checks that exactly one value in that range
is possible for each entry under a given assignment. The
[pigeonhole example](../src/mathematics/Logic/Propositional/SAT/Examples/Pigeonhole.grd)
places seven pigeons in six holes. The proof raises both the conflict limit and the work allowance.

```text
theorem seven_pigeons_six_holes:
    fixes hole : ℕ → ℕ
  assumes ∀i < 7. hole i < 6
    shows ∃i < 7. ∃j < i. hole j = hole i
using assms
by (simp only: bounded_quantifiers; sat (conflicts 1000000) (work 100000000))
```

The same bound gives the values of a natural unknown in an existential, as
in a colouring `colour : ℕ → ℕ` with `colour n < 3` that avoids a pattern.

Hypotheses are cited as usual. In
[`Logic.Propositional.SAT.Examples.Protocols`](../src/mathematics/Logic/Propositional/SAT/Examples/Protocols.grd)
Peterson's mutual exclusion follows from an inductive invariant. Each
transition's preservation lemma assumes the invariant of a state, unfolds
the transition and the invariant by `simp only`, and leaves `sat` the
propositional problem; a last `sat` call shows that the invariant excludes
both critical sections being occupied together.
For circuits, [`Logic.Propositional.Circuit.Adder`](../src/mathematics/Logic/Propositional/Circuit/Adder.grd)
unfolds carry-lookahead, carry-select and Kogge–Stone adders and the
ripple-carry reference, then shows them equal by one `sat` call each.

## Arithmetic by `smt`

`smt` adds equality between terms of any type, with congruence for
uninterpreted functions, and linear arithmetic over the naturals, the
integers and the rationals. A disjunction among the facts is split by the
search, and every combination of cases is refuted. In
[`Logic.SMT.Linear.Examples.Scheduling`](../src/mathematics/Logic/SMT/Linear/Examples/Scheduling.grd)
two jobs on one machine are `sequential` when one finishes no later than
the other starts. Four jobs lasting 14 units in total cannot all fit in
the interval from 0 to 13.

```text
def sequential : ℚ → ℚ → ℚ → ℚ → prop where
  sequential s d t e = (s + d ≤ t ∨ t + e ≤ s)

example four_jobs_overrun:
    fixes a b c d : ℚ
  assumes 0 ≤ a
      and 0 ≤ b
      and 0 ≤ c
      and 0 ≤ d
      and a + 2 ≤ 13
      and b + 3 ≤ 13
      and c + 4 ≤ 13
      and d + 5 ≤ 13
      and sequential a 2 b 3
      and sequential a 2 c 4
      and sequential a 2 d 5
      and sequential b 3 c 4
      and sequential b 3 d 5
      and sequential c 4 d 5
    shows ⊥
using assms
by (simp only: sequential.def; smt)
```

`using assms` passes all the assumptions to the proof. The simplifier
unfolds `sequential.def` to expose six disjunctions. `smt` uses linear
arithmetic to refute all 64 combinations of their branches.

For `|x|`, `max` and `min`, the library registers case laws with
`[algebra]`. For example, the law for absolute value is
`(0 ≤ x ⇒ |x| = x) ∧ (x ≤ 0 ⇒ |x| = -x)`. For each application in the
goal or a supplied fact, `smt` adds an instance of the relevant law.
This suffices to prove `|x₁ - x₃| ≤ |x₁ - x₂| + |x₂ - x₃|`.

The timing of this step matters. In a rectified linear unit (ReLU),
`positive_part x` unfolds to `max x 0`. If the `max` occurs only after
unfolding, it misses the automatic case split. Supply the laws of
`positive_part` explicitly.
[`MachineLearning.Network.Verification`](../src/libraries/machine-learning/MachineLearning/Network/Verification.grd)
verifies a small ReLU network this way. It cites the two phase laws of each
unit, `positive_part x = x ⇔ 0 ≤ x` and `positive_part x = 0 ⇔ x ≤ 0`, whose
clauses contain the split on the unit's phase:

```text
example maximum_by_relu:
  fixes x y : ℚ
  shows max x y = y + positive_part (x - y)
using positive_part_eq_self[of (x - y)] positive_part_eq_zero[of (x - y)] max.spec[of x y]
by smt
```

When several units share an input, citing the totality of the order at a
threshold, such as `le_total[of (x + y) 1]` for the second unit of the
network, makes the split explicit and can reduce the search.

Over the integers `smt` uses integer reasoning, not only rational
relaxation. In [`Logic.SMT.Integer.Examples.Diophantine`](../src/mathematics/Logic/SMT/Integer/Examples/Diophantine.grd)
it shows that the parallelogram $27 \le 11x + 13y \le 45$,
$-10 \le 7x - 9y \le 4$ from Pugh's omega test contains no lattice point,
although it contains rational ones, and it solves a system of remainders by
numerals; [`Numbers.CoinProblem`](../src/mathematics/Numbers/CoinProblem.grd)
shows that 43 cannot be paid in boxes of six, nine and twenty, a linear
problem over ℕ. The other direction is an existential goal: for
`∃a b : ℕ. 3 ⋅ a + 5 ⋅ b = 8`, `smt` takes `a = 1` and `b = 1` from the
solver's model and proves the instance.
`smt` handles division and remainder by a numeral and truncated
subtraction on ℕ. In
[`Logic.SMT.Examples.Indexing`](../src/mathematics/Logic/SMT/Examples/Indexing.grd)
it proves that the measure decreases in either branch of a binary-search loop.

```text
example search_measure:
    fixes low high middle : ℕ
  assumes low < high
      and middle = (low + high) div 2
    shows high - (middle + 1) < high - low ∧ middle - low < high - low
using assms
by smt
```

Equality reasoning needs no arithmetic at all. The examples in
[`Logic.SMT.EGraph.Examples.PageTables`](../src/mathematics/Logic/SMT/EGraph/Examples/PageTables.grd)
and
[`Logic.SMT.EGraph.Examples.Compilation`](../src/mathematics/Logic/SMT/EGraph/Examples/Compilation.grd)
prove that pairs of programs agree for every interpretation of their
operations.

## Verification conditions

In [Programs](../src/mathematics/Logic/SMT/Integer/Examples/Programs.grd),
`doubling_correct` proves partial correctness of a loop. The rule
`partial_wp_invariant` requires an invariant that holds initially, survives
each step and implies the postcondition on exit. The proof also shows that
the loop can either finish or take a step. Here is the preservation step.

```text
  show ∀s t. total s = 2 ⋅ index s ∧ index s ≤ n ⇒ doubling n s t ⇒
      total t = 2 ⋅ index t ∧ index t ≤ n
    by (simp only: doubling.def; clarify; simp only: counters.simps; smt)
```

Choosing the invariant is the mathematical step; the solver checks the
routine consequences.

## Arrays, strings and machine words

Beyond equality and arithmetic, `smt` reasons about total functions updated
at points, about finite strings and about machine words, each enabled by
importing its checked solver interface: `Logic.SMT.Arrays.Refutation`,
`Logic.SMT.Strings.Reflection` and `Logic.SMT.BitVector.Theory.Reflection`.
`sat` compiles fixed-width word equations through
`Logic.SMT.BitVector.Compilation.Counterexamples`. These imports do not
replace the imports of the operations a statement uses.

A single goal can use several word widths. The solver handles zero and
sign extension, subranges such as `x[high : low]`, repeated digits,
rotations, shifts by counts of another width, and signed and unsigned
comparisons.

The engine distinguishes word sorts by width. For each width, `smt`
uses the first Graded word type it encounters. If another type has the
same width, its words become uninterpreted terms, which can prevent a
proof. Concatenation `x ∥ y` has a type indexed by the sum of the widths.
Use `(resize (x ∥ y) : word 16)`, for example, to give the result the
same type as other 16-bit words. The SMT-LIB translator does this for
`concat`.

- [`Logic.SMT.Arrays.Examples.Memory`](../src/mathematics/Logic/SMT/Arrays/Examples/Memory.grd)
  exchanges two cells of a table `ℕ → α`, copies overlapping blocks in place
  and keeps a stack in memory, reading through chains of writes `t(i := v)`.
- [`Logic.SMT.Strings.Examples.Framing`](../src/mathematics/Logic/SMT/Strings/Examples/Framing.grd)
  frames text payloads and checks exact character counts, cancelling equal
  prefixes and suffixes of finite Unicode words.
- [`Logic.SMT.BitVector.Examples.Words`](../src/mathematics/Logic/SMT/BitVector/Examples/Words.grd)
  proves branch-free word idioms for every input, such as
  `x AND (x - 1) = x XOR (x AND (0 - x))` at width 16, by compiling the
  equation to a circuit and refuting its negation. Larger circuits need a
  larger allowance, given as `by (sat (work 20000000))`.
- [`Logic.SMT.BitVector.Examples.Overflow`](../src/mathematics/Logic/SMT/BitVector/Examples/Overflow.grd)
  holds bytes in 16-bit words to state what branch-free byte code means: the
  carry it computes is the ninth bit of the exact sum, and saturating
  addition and subtraction give the exact result or the clamp.
- [`Logic.SMT.BitVector.Examples.Hashing`](../src/mathematics/Logic/SMT/BitVector/Examples/Hashing.grd)
  combines words with an uninterpreted hash function: its results hold for
  every hash function a table might use, and `smt` proves that keys whose
  hashes select different buckets are different.

## When a solver refuses

The message `smt: the engine found a model of the assertions` says that
the solver found a model of its abstraction, which treats unknown
functions and unsupported terms as opaque. The following checks can help
explain why the method refused.

- **A definition is folded.** `sat` cannot see through a constant. `smt`
  unfolds a constant's basic definition at grade `I` when the body binds
  no variable, as for `sequential` above, the Boolean operations and
  `let`, and reads a function by pattern matching on one argument, such as
  `lift`, as its case analysis. It cannot see through other constants.
  These include a definition with a quantifier, a set comprehension or
  recursion, one that reads through the representation of a defined type,
  as set membership and a structure's fields do, and one that holds only at
  a stronger grade.
  Unfold such a definition with `simp only: f.def` first, as the examples
  above do, or cite the facts that the proof needs.
- **A fact is not cited.** Only the goal and the chained facts are used;
  add the missing assumption or lemma to `using`.
- **An owner is not imported.** The arithmetic or word laws a goal relies on
  must be visible; the diagnostic names theories in the ancestry that
  register rules about the goal's operations but are not imported.
- **The goal is outside the fragment.** A cited universal hypothesis is
  instantiated only at terms of the problem. An existential hypothesis is
  opened at a fresh witness, and quantifiers move outwards through
  implications, negated existentials and conjunctions. A universal under
  a disjunction is instantiated where it holds and given a Skolem witness
  where it fails; an existential there stays opaque. An operation that the
  solver does not interpret stays opaque unless a fact about it is cited.
  The word route of `sat` compiles equations and equalities of zero
  observations, so state a word property as one, for example by its
  contrapositive; the
  [method reference](language/statements-and-proofs.md#smt-search-on-ordinary-goals)
  lists what each fragment covers.

A search that exhausts its step budget reports a resource diagnostic.
A propositional search that reaches its conflict limit names that limit.
`sat (conflicts n)` sets the conflict limit for propositional search,
which defaults to 10,000. `sat (work n)` raises the allowance for a word
calculation, and `smt (work n)` raises it for the SMT engine's search. Before raising a budget, check whether the problem is larger than it
needs to be: a long proof split into lemmas gives each solver call a smaller
problem, and [Investigate a slow proof](profiling.md) shows where the steps go.

### When `arith` or `omega` refuses

`arith` and `omega` read linear facts, and the facts' linear abstraction is
what their messages speak of: a product of unknowns, such as `x ⋅ y`, is an
unknown of its own, so `they have an integer solution` is a statement about
that abstraction and not about the products. A refusal lists the first six
facts it searched, as the goal prints them, and `arith`, which tries the omega
test after its own search, gives both reasons where they differ. A refusal
that ends in `limits reached:` names a bound that a search met and that a
smaller or split problem may stay under. These are the bounds, and none is
raised by a method option:

| Search | Bound |
| --- | --- |
| Fourier–Motzkin elimination | 4,000 constraints at any stage |
| Generated simplex, tried on dense rational systems | 64 variables, 256 rows, 4,096 coefficient terms, 256 weights, a tableau of 320 variables and rows |
| Omega test | 256 cases of the grey shadow, 20,000 constraints |
| Generated integer driver | 100,000 steps of its own, 256 cases, 20,000 rows |
| Case splitting on a goal's disjunctions | depth 12 and 64 atoms in a branch |

A problem beyond them is smaller after splitting the proof into lemmas, each
citing only the facts it needs. A refusal that names no bound found no
contradiction by the means above: the facts do have a solution of the
abstraction, or a carrier lacks the laws the method reads, which the message
says.

## DIMACS files from the command line

Run the same Boolean solver as the `sat` method on a file in DIMACS CNF
format. To save a refutation, give `--lrat` the name of a new file.

```sh
graded_cli sat --lrat proof.lrat problem.cnf
```

The command prints `s SATISFIABLE` followed by a model, or
`s UNSATISFIABLE` for a refutation. Only a refutation creates the LRAT
file. Before creating it, the command [reads the DIMACS input and the
generated LRAT bytes back](../src/mathematics/Logic/Propositional/SAT/Program.grd)
and checks the proof against those clauses. It refuses to overwrite an
existing file.

Use `--steps N` to limit the CDCL search. The default is one billion steps.
An exhausted search prints `s UNKNOWN`. Malformed input produces a diagnostic
beginning with `c` followed by `s UNKNOWN`. These results have exit
status zero. If the generated proof fails replay, the command prints
`s UNKNOWN`, creates no file and returns one. File errors also return
one. Usage errors return two.

The generated program checks the model or refutation outside the kernel.
Use the `sat` method in a theory when you need a kernel proof.

## SMT-LIB scripts from the command line

Run `graded_cli smtlib SCRIPT.smt2` to print the answer to the last query.
The result can be `sat`, `unsat`, `unknown` or `unsupported`. The default
command runs the generated engine without asking the kernel for a proof.

| Option | Effect |
| --- | --- |
| `--timeout SECONDS` | Limit elapsed time. The default is unlimited |
| `--steps N` | Limit the CDCL loop to N steps per query. The default is one billion |
| `--blasting eager` | Bit-blast the dependencies of a bit-vector atom when the engine registers it |
| `--blasting lazy` | Wait until the first assignment to the atom. Without either option, the engine chooses |
| `--statistics` | Write timings, work counts and certificate statistics as JSON to standard error |

An `unsat` answer requires the engine's checker to accept the
certificate. The [soundness theorem for scripts](../src/mathematics/Logic/SMT/SMTLIB/Soundness.grd)
applies to each refuted query in the elaborated script. Under the formalised
semantics, no interpretation can satisfy both the assertions in scope
and the assumptions supplied with that query. To check the translation
from the original text as well, use `--certify` as described below.

A separately exported checker uses persistent arrays to check the
certificate again, with its own 60-second processor-time limit after
solving. The command prints `unsat` only when both checkers accept the
certificate. If the independent checker rejects it, cannot read it, times
out, or cannot run because the two exports are out of date, the command
prints `unknown` and gives the reason on standard error. For `sat`, the
runner checks the model to the extent its representation allows. The
command prints `sat` only when that check is complete, and `unknown`,
with the reason, when it takes some of the model's values on trust or
cannot evaluate a formula.

### Request a kernel check

From the repository root, supply the theory root and vocabulary for
`--print-statement` or `--certify`. For example, run

```sh
graded_cli smtlib --root src/mathematics --vocabulary Logic.SMT.SMTLIB.Statement \
  --certify SCRIPT.smt2
```

With `--certify`, read the **entire first line**. Exit status zero alone
does not establish that the kernel checked the script.

| First line with `--certify` | What the kernel established |
| --- | --- |
| `unsat` | A refutation of the script's text under the printed assumptions |
| `unsat (translation trusted: REASON)` | A proof of the translated lemma only. You must trust the translation |
| `sat` | A model of the script's text under the printed assumptions |
| `sat (model untrusted: REASON)` or `sat (model not validated: REASON)` | No kernel validation of the model |
| `unknown`, `unknown (not certified: REASON)` or `unsupported` | No certified answer |

`--print-statement` skips the solver. It prints a proposed lemma that fixes
the declared symbols, assumes the assertions and concludes `⊥`. The
translator handles a single `check-sat` over supported combinations of
Booleans, integers, reals, bit-vectors, declared sorts and functions. It
names repeated subterms with `let` and uses truth values for conditions,
such as `x <? y` or, at grade `C`, `drop c`. Graded opens the vocabulary
theory's imports, elaborates the lemma privately and reads back the
printed statement. Failure produces `unknown (not certified: REASON)`.
For example, a non-numeral divisor may be zero. SMT-LIB leaves real
division by zero unspecified, whereas Graded gives zero.

### Validate a refutation

For a fully validated `unsat` answer, the command checks a small theory
in the same private context. The theory contains the following declarations.

- `script_text` is a string literal holding the script's bytes.
- The lemma `script` states the translation. Its proof supplies the
  assumptions and the laws of the decision procedures to `smt (work N)`.
- The theorem `script_unsatisfiable` proves
  `Validation.unsatisfiable_text o script_text` for every oracle `o` if
  the script's meaning is independent of the oracle. If the meaning
  consults the oracle, as it does for reals and declared sorts, the theorem
  assumes a faithful oracle.
  [`Logic.SMT.SMTLIB.Semantics.Validation`](../src/mathematics/Logic/SMT/SMTLIB/Semantics/Validation.grd)

The vocabulary names the laws of the decisions in its
`register smtlib_vocabulary` declaration
([Automation vocabularies](language/theories.md#automation-vocabularies)),
so the command cites them by the vocabulary's names. `--work N` bounds the
engine steps of the lemma's proof; by default it is eight times the
engine's work on the script, and at least `smt`'s own default.

The proof uses `compute` to read the original bytes with the library's
lexer and reader and evaluate the script in an arbitrary model. It keeps
arithmetic operations opaque. For real arithmetic it also keeps numerals,
order and decimals opaque and proves equations such as
`Arithmetic.decimal 15 1 = (3 / 2 : ℝ)` for `1.5` using `decimal_value`.

The proof instantiates `script` with the model's values, simplifies the
two representations using the laws of the decision procedures, then uses
`blast` to refute the assertions. If the translation misreads a comparison,
for example, the final step may fail. The command then reports
`unknown (not certified: the translation is not validated: …)`.
On success it prints the theory and the theorem's grade, hypotheses
and foundational axioms.

The statement represents a bit-vector of width `n` as `word n`. It uses
word operations for bitwise logic, arithmetic, shifts, rotations and
comparisons. A shift count is the unsigned value of a word. Width-changing
operations need particular care.

| SMT-LIB | Graded |
| --- | --- |
| `extract` | `x[high : low]` |
| `zero_extend`, `sign_extend` | `resize`, `signed_resize` |
| `repeat` | `repeat_digits` |
| `concat` | `resize (x ∥ y)`, since concatenation has the sum of the operand widths as its width |

Graded's ordinary word quotient gives zero for a zero divisor. SMT-LIB's
`bvudiv` gives all ones, so the translation uses `divide_or_ones` from
`Data.Word.Division`. For `bvsdiv` it uses `signed_quotient`, which divides
the magnitudes. For `bvsmod` it uses `signed_modulo`, the remainder from
floored division.

For each width the proof uses `of_word_from_natural` to relate the model's
values to words. It applies the laws in
[Words](../src/mathematics/Logic/SMT/BitVector/Theory/Words.grd), including
`apply_word_add` and `apply_word_extract`, at the required widths.
Unsigned comparisons use the words' values and signed comparisons use
biased values (`biased_less_iff`). A pure bit-vector proof needs no oracle
and can stay at grade `I` unless a conditional uses `drop` for an equation.

For a script over the reals the theorem holds at grade `C` for every
faithful oracle. Interpreting decimals and proving the ordered-field
refutation both use the classical total reciprocal on the reals. For example, the QF_LRA script asserting
`(< x (+ y 1.5))` and `(> (- x y) 2.0)` has grade `C`, one hypothesis
(`faithful`) and the foundational axioms `eta_ax`, `excluded_middle`,
`nat_induction`, `nat_recursion` and `unique_choice`.

The default limit for checking the translation is 10,240 bytes.
`--validate-bytes N` changes this limit. For a longer script, invalid
UTF-8 or a real quotient, the command can still prove a translated lemma
if translation succeeds. It labels the result `unsat (translation trusted:
REASON)`. The translator rejects quantified formulae. If the kernel
rejects the proof, the answer is `unknown (not certified: REASON)`.

### Validate a model

For a fully validated `sat` answer, the engine must first check its model
in full. The translator then represents it by finite tables over ℕ
(`Values.table_model`). Each table gives a function's result at each
tuple of arguments used in the script. Elements of declared sorts receive
natural numbers as identifiers. A quantifier-free formula cannot observe
elements outside the values of its terms. The kernel checks

- `script_text`, the script's bytes;
- `script_model`, the engine's model as tables;
- the theorem `script_satisfiable`, that
  `Validation.satisfiable_text o script_text` holds for every oracle `o`,
  or every faithful one at the reals and at declared sorts, proved by
  computing the script's meaning in `script_model`
  (`satisfiable_text_by_computation`).

The model is a proposal: a value that does not satisfy the script, at a
constant or at a function's table entry, fails the proof, and the answer
is `sat (model not validated: REASON)`. The answer is
`sat (model untrusted: REASON)` for a script outside the validated scope:
one of the reasons above, a model whose check is partial or whose values
have no table form, such as strings and arrays, or a function applied to a
real, since a table compares its arguments by computation and the equality
of reals is not computed. Otherwise the command prints `sat`, the theory,
and the theorem's grade, hypotheses and foundational axioms.

### Interpret the exit status

| Status | Meaning |
| --- | --- |
| 0 | An engine answer (including `unknown`), a statement that reads back, or a plain or qualified `sat` or `unsat` answer |
| 1 | Unsupported or unreadable script, failed statement printing or `unknown (not certified: REASON)` |
| 2 | Invalid command usage |

## What each answer rests on

Every theorem a solver proves is checked by the kernel, but the methods
reach the kernel by different routes, and only some of them pass through a
library soundness theorem:

| Answer | Untrusted search | What the kernel checks | Library theorems on the route |
| --- | --- | --- | --- |
| `sat`, propositional goal | the generated CDCL solver | each step of its LRAT refutation, replayed by kernel inferences over the goal's own clauses | none |
| `sat`, word equation | the generated word compiler and CDCL solver | the compiler's output, computed in the kernel, then the LRAT refutation, replayed | the compiler's soundness, registered in [`Logic.SMT.BitVector.Compilation.Counterexamples`](../src/mathematics/Logic/SMT/BitVector/Compilation/Counterexamples.grd) |
| `smt` | the generated SMT engine | each lemma of the certificate, proved by kernel inferences at the goal's own types and operations, and the LRAT refutation that combines the lemmas | the laws of the registered theory interfaces, such as those of arrays, datatypes and strings, and the soundness of bit-blasting words |
| `certify` and its macros | the registered search, native or computed in the kernel | the registered checker, computed in the kernel to `True` | the registration's soundness theorem |
| `graded_cli sat` | the generated DIMACS reader and CDCL solver | nothing in this command | none |
| `graded_cli smtlib` | the generated SMT engine | nothing in this command | none |
| `graded_cli smtlib --certify`, plain `unsat` | solver and translator | script semantics and proof of the translated statement | script validation and the laws used by `smt` |
| `graded_cli smtlib --certify`, plain `sat` | proposed model | evaluation of the script in the model | `satisfiable_text_by_computation` |
| `unsat (translation trusted: …)` | solver | translated statement only | laws used by `smt`. The translation itself is trusted |

Before `smt` replays a certificate, the generated certificate checker of
[`Logic.SMT.Certificate.Check`](../src/mathematics/Logic/SMT/Certificate/Check.grd)
judges it. The checker is only a filter: it refuses a malformed certificate
before any kernel work, and its verdict proves nothing. Its soundness
theorem, `check_sound` in
[`Logic.SMT.Certificate.Soundness`](../src/mathematics/Logic/SMT/Certificate/Soundness.grd),
is a library result about the engine, not a step of an `smt` proof. It
says that an accepted certificate refutes its problem under the table
semantics of [`Logic.SMT.Terms.Semantics`](../src/mathematics/Logic/SMT/Terms/Semantics.grd),
in which integer and real terms both denote rational numbers. For linear
arithmetic that is unsatisfiability over the reals as well, since rational
constraints that have a real solution have a rational one
(`rational_feasible` in
[`Algebra.LinearInequalities.Sparse.Real`](../src/mathematics/Algebra/LinearInequalities/Sparse/Real.grd)).
For nonlinear problems it is weaker: `x ⋅ x = 2` has no rational solution,
so the theorem says nothing about real models of such a problem.
[`Logic.SMT.Certificate.Standard`](../src/mathematics/Logic/SMT/Certificate/Standard.grd)
proves, at grade `C`, that the meanings under which the theorem refutes a
problem can be met. `smt` is not limited in this way, since it proves each
product lemma over the goal's own ordered field.

A certificate that splits a datatype value into its constructors replays
case by case, through the datatype's cases law at grade `I`: in each case the
fields are fresh variables, and the branch's refutation, which may split
again, is replayed with the case's equation as one more assertion. The
engine's search does not yet propose such a split.

### Certificates that `smt` does not replay

`smt` refuses a certificate that contains a step it cannot replay, and its
message names the step. As with any refusal, the goal may still be true.

| Step of the certificate | When it occurs | What `smt` does |
| --- | --- | --- |
| Acyclicity | A constructor cycle passes through a nested container without membership equations, or needs an unavailable subterm relation | Refuses. Jointly declared types can use joint induction. A registered container such as a list of children can use the enclosing type's subterm relation |
| Denied regular membership | A refutation needs a word to lie in the SMT-LIB alphabet without an asserted membership establishing that bound | Refuses the unsupported step because a Graded character can exceed U+2FFFF |
| Bit-blasting | The bit-vector interface is missing | Refuses. Import `Logic.SMT.BitVector.Theory.Reflection` |
| Arithmetic | The carrier lacks a required law or its owner is missing | Refuses |
| Array extensionality | A certificate equates two arrays by extensionality | Requires grade `C` |
| Skolem witness | A refutation needs a universal premise to be false, for instance inside a disjunction | Replays at grade `I` if the matrix is stable under double negation, or by reductio at grade `C`. Otherwise refuses |
| Symmetry breaking | Only the SMT-LIB script solver adds this step | Reports an engine defect if it appears in a proof search |

Stable matrices include negations, conjunctions, implications and
equivalences of stable parts, and propositional combinations of comparisons
that the visible laws decide.

Some SMT-LIB certificate steps never arise from Graded goals. For a
quotient by a non-numeral, `smt` uses an uninterpreted term and the field's
quotient laws. It represents exclusive or as `¬(p ⇔ q)` and distinctness
as disequalities. It writes conditions as tests of a truth value or another
two-constructor type without fields. It does not translate the SMT-LIB
integer-part or integer-test operators from goals.

### Scope by SMT-LIB logic

| Logic | `smt` | `graded_cli smtlib` | `--certify` |
| --- | --- | --- | --- |
| QF_UF | yes | yes | yes, validated |
| QF_LRA | yes, over the goal's ordered field | yes | yes, validated at grade `C` for a faithful oracle; a quotient `/` with the translation trusted |
| QF_LIA | yes, with `div`, `mod` and `abs` | yes | yes, validated, with `div` and `mod` by numerals; `abs` and `to_real` are refused |
| QF_NIA, QF_NRA | products of two terms; incomplete | the same; incomplete | yes, validated; over ℝ, a quotient `/` with the translation trusted |
| Real quotient by a term, `to_int`, `is_int`, `divisible` | a quotient as an uninterpreted term with its field's laws; `k ∣ x` by a positive numeral `k` where its carrier registers `d ∣ n ⇔ n mod d = 0` `[algebra]`; `to_int` and `is_int` not read | yes | refused |
| QF_BV | yes, with the bit-vector interface | yes | yes, normally at grade `I`. A conditional using `drop` can require `C` |
| QF_AX | yes, at any index type with decidable equality; extensionality at grade `C` | yes | refused |
| QF_DT | yes, except constructor splits and acyclicity through nested containers without membership equations | yes | refused |
| QF_S, QF_SLIA | yes, except the denied memberships above | yes; models are checked only in part | refused |
| Quantifiers | universal facts, instantiated at the problem's terms; existential premises opened at fresh witnesses, and quantifiers moved outwards where intuitionistic logic allows; a universal inside a premise instantiated where it holds and given a Skolem witness where it fails; a denied universal premise opened by reductio at grade `C` | yes | refused |
| QF_FP, sequences, sets, bags and finite fields | no | refused | refused |

The `--certify` column describes `unsat` answers within the byte limit.
A `sat` answer can be validated for a quantifier-free script within that
limit if its fully checked model gives the script's
symbols truth values, integers, reals, bit-vectors and elements of
declared sorts, except where a function is applied to a real or the script
divides reals; at the reals, its theorem holds at grade `C` for a faithful
oracle.

Both methods can exhaust their allowances without settling the goal.
In particular, do not expect completeness for quantifiers, nonlinear
arithmetic or strings with lengths and regular languages.

## Where to go next

The [method reference](language/statements-and-proofs.md#select-a-proof-method-by-the-task)
describes each solver's fragment, options and trust boundary in full. The
umbrella theory [`Logic.Propositional.SAT.Examples.Examples`](../src/mathematics/Logic/Propositional/SAT/Examples/Examples.grd)
lists further checked `sat` examples by application. The examples of each
SMT theory are kept with it:

- [`Logic.SMT.Integer.Examples.Examples`](../src/mathematics/Logic/SMT/Integer/Examples/Examples.grd)
  for arithmetic over the integers and the naturals;
- [`Logic.SMT.Linear.Examples.Examples`](../src/mathematics/Logic/SMT/Linear/Examples/Examples.grd)
  for linear arithmetic over the rationals;
- [`Logic.SMT.Nonlinear.Examples.Examples`](../src/mathematics/Logic/SMT/Nonlinear/Examples/Examples.grd)
  for products of terms;
- [`Logic.SMT.EGraph.Examples.Examples`](../src/mathematics/Logic/SMT/EGraph/Examples/Examples.grd)
  for equality over uninterpreted functions;
- [`Logic.SMT.Quantifiers.Examples.Examples`](../src/mathematics/Logic/SMT/Quantifiers/Examples/Examples.grd)
  for cited universal facts;
- [`Logic.SMT.Datatypes.Examples.Examples`](../src/mathematics/Logic/SMT/Datatypes/Examples/Examples.grd)
  for the constructors of datatypes;
- [`Logic.SMT.Arrays.Examples.Examples`](../src/mathematics/Logic/SMT/Arrays/Examples/Examples.grd)
  for tables updated at points;
- [`Logic.SMT.Strings.Examples.Examples`](../src/mathematics/Logic/SMT/Strings/Examples/Examples.grd)
  for finite Unicode words;
- [`Logic.SMT.BitVector.Examples.Examples`](../src/mathematics/Logic/SMT/BitVector/Examples/Examples.grd)
  for machine words;
- [`Logic.SMT.Bitwise.Examples.Examples`](../src/mathematics/Logic/SMT/Bitwise/Examples/Examples.grd)
  for identities of `bitwise` at every word width.

[`Logic.SMT.Examples.Examples`](../src/mathematics/Logic/SMT/Examples/Examples.grd)
collects the examples that combine several theories.
