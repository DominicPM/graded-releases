# Read a formal result in its model

A familiar theorem name is a starting point. To reuse its formal statement,
check the objects it quantifies over, its degenerate cases and the principles
its proof uses. This chapter collects conventions that recur across the
[notable-results catalogue](catalogue.md); each declaration's own documentation
and statement remain authoritative.

## Algebra and finite support

### Formal equality is not equality of evaluations

A power series has type `α[[X]]`: its coefficients determine equality. Polynomials
form the finite-support subring, while finite coefficient lists are a calculation
interface. Distinct polynomials can induce the same scalar function over a finite
field; scalar-function equality therefore does not define polynomial equality.

A finite-support witness is a finite list containing every index where
a coefficient may be non-zero. It can include zero coefficients and
repeated indices. Removing exactly the zero entries would require deciding
coefficient equality, so the exact nonzero support need not have a constructively
specified cardinality. For one variable, coverage is equivalent to a zero tail;
it need not choose a last nonzero coefficient.

Sparse multivariate polynomials apply this idea to exponent vectors and then to
coefficients of monomials. The ambient variable type can be infinite even though
each polynomial uses finitely many variables and monomials. Equality still
compares the underlying exponent and coefficient functions.

### Partial mathematical operations can remain relational

Evaluation, composition, degree, multiplicity and coefficient variation use
relations on the ambient series type. A supplied `evaluation_function P f`
permits ordinary values in analysis. Polynomial divisibility requires a
polynomial quotient; linear division does not assume the absence of zero
divisors. Root counts are unique under the displayed integral-domain assumptions.

The quadratic, cubic and quartic developments separate ring identities,
integral-domain root classifications and field parameter recovery. Complex root
formulas supply principal radicals and the necessary coupling of their parameters.
Root lists retain multiplicity; they do not assume algebraic closure.

### Weak assumptions are intentional

The binomial and geometric identities use natural scaling, including in positive
characteristic and the trivial semiring. In the binomial theorem, the two terms
being added need only commute with each other. A telescoping sum gives the
geometric series identities for rings and fields. Absolute value is uniquely characterised by sign cases without
requiring a decidable order.

The statements of Cauchy–Schwarz and the inequality of means expand the
norms and means to avoid unnecessary division or square roots. Lagrange's theorem explicitly
assumes subgroup finiteness: constructive finiteness of the ambient group alone
does not decide subgroup membership.

### Grade `I` over a field is relative to its decisions

The field classes decide whether an element is zero (`field.zero_decidable`),
so a linearly ordered field also decides strict comparison
(`Algebra.Field.Ordered.field_less_decidable`). A result proved at grade `I`
over `linear_ordered_field` or `complete_ordered_field` — the intermediate value
theorem, Banach's fixed point theorem, Tauber’s theorem — is therefore
intuitionistic relative to those decisions. In `Arithmetic.Real.Classical`
the reals' linear order and integral domain have grade `W`, but their field
instances have grade `C`: over weak excluded middle, inverting every nonzero
real gives the limited principle of omniscience
(`Arithmetic.Real.Omniscience.nonzero_apart_lpo`). The same results
specialised to the reals are therefore classical. At grade `I` the reals form
a pseudo-ordered field (`Algebra.Field.PseudoOrdered`), and
`Arithmetic.Real.Omniscience` relates decisions about them to the omniscience
principles. Analysis over undecided comparisons starts from uniform
continuity stated with strict comparisons
(`Analysis.UniformContinuity.PseudoOrdered`), which agrees with the usual
notion over linearly ordered fields; the approximate intermediate value
theorem (`Analysis.IntermediateValue.Approximate`) holds over every
Archimedean pseudo-ordered field, and so for the reals at grade `I`.
Completeness takes its constructive form in
`Arithmetic.Real.Completeness.located_supremum`: an inhabited set of reals
that is bounded above and upper located (`Order.Located`) has a unique
located supremum at grade `I`. Classical Dedekind completeness follows by
excluded middle, and `located_suprema_excluded_middle` shows that the
locatedness hypothesis cannot be dropped intuitionistically.

## Finite objects and counting

Lists preserve order and multiplicity. Multisets preserve multiplicity, and
cardinal-finite sets retain only membership. A listing may contain duplicates.
A distinct enumeration contains each element once. Pairwise conditions on indexed
families compare distinct indices even when their values coincide.
`Sets.Pairwise.Basic` also defines pairwise conditions on distinct members
of a carrier.

Binomial coefficients use Pascal recursion. Finite Ramsey uses induction on
arity; the infinite development uses classical least selection rather than
countable/dependent choice, and its carrier statements name `nat_infinite`
explicitly. Erdős–Szekeres is constructive for a supplied Boolean comparison;
the arbitrary-linear-order version uses a classical finite-rank construction.

A ballot condition covers every nonempty prefix. Multigraph edges keep their
identities, so parallel bridges remain distinct and a loop contributes two
incidences. None of these representations may be silently replaced by a set
that discards the information the theorem counts.

## Number-theoretic conventions

Congruence modulo zero means equality. Positional digit coefficients need not be
strictly below the base, and natural-multiset multiplicities can be read as
polynomial coefficients. The rational-root argument handles a rational's sign
without selecting representatives. Divergence of the harmonic series means
that the partial sums are unbounded. The results on sums of powers include
exponent zero and the empty sum.

The totient notation `φ(n)` belongs to `TotientNotation` from
`Numbers.Totient.Basic`. Activate it in a local `context includes` scope instead
of installing a conflicting global spelling.

## Geometry

### Keep the geometric interface visible

Carrier-based modules provide vectors and linear maps. Affine spaces use explicit
translations and displacements; projective geometry uses quotient carriers
without choosing representatives. Conics use symmetric bilinear forms, with
nonsingularity expressed as zero radical. Coordinate-frame transport supports
the proofs but is not a replacement for the geometric statements.

Use a locale's local `Notation` bundle around the mathematics that uses it.
Module operations use `⊕`, `•`, `0ᵥ`; affine operations use `+ᵥ` and `-ᵥ`;
Euclidean notation includes norms, inner products, distance and a supplied square
root. Resolve any already-active natural-scaling or canonical-root notation
locally, without changing scalar arithmetic. Affine Ceva, Desargues, Pappus and
Pascal are projective corollaries in the standard finite chart, with the relevant
finiteness hypotheses retained.

Euclidean interfaces assume a supplied nonnegative square root on a linearly
ordered field. A complete-field construction supplies a canonical instance.
Radian-angle developments use inverse cosine; their zero-vector convention is
inverse cosine of zero, and triangle equivalences keep their nondegeneracy
hypotheses. These are not algebraic proxies for angles.

### Area and probability have their own definitions

Jordan area is defined by inner/outer rectangle content on finite Cartesian
grids. Disc and graph results prove measurability as well as an area formula;
π is the trigonometric constant, and points/segments cover degenerate cases.

In the model of Buffon's needle, the vertical coordinate of the centre is
uniform on `[0,d]`. The angle from the vertical, folded into `[0,π/2]`, is
uniform on that interval and independent of the vertical coordinate. The
horizontal position is arbitrary. This is the symmetry-reduced isotropic model, with real Borel events; the construction
connects product measure, nonnegative Lebesgue integration and gauge integration.

## Relations, categories and fixed points

Carrier maps and quotient descent are relational. Cantor's argument is constructive;
the classical Schröder–Bernstein and powerset-count results do not add a choice
principle. Category objects lie in predicate carriers, arrows retain endpoints,
and identities/composites are exact-domain relations. Set-valued functors land
in subsets of one ambient type.

Image/preimage fusion does not require injectivity or surjectivity.
Simultaneous fixed-point theorems include their induction/coinduction interfaces,
not merely existence of an unnamed solution.

## Information, games and social choice

Codeword lengths may repeat or be zero. Kraft's inequality applies to binary
prefix codes. [McMillan's theorem](../../src/mathematics/InformationTheory/Kraft/McMillan.grd)
extends the inequality to every uniquely decodable binary code on a finite
alphabet. The source-coding bounds use entropy in nats over complete ordered fields; the displayed
whole-carrier upper bound can be attained by a point mass with an encoded
zero-probability symbol. Asymptotic block coding is not thereby proved.

Cooperative-game scalars lie in an ordered field. Balanced coalitional weights
cover each player with total weight one; the theorem does not silently assume
positivity, superadditivity or convexity of the game. Social-choice rankings are
strict linear orders; alternatives may be infinite, but a ranking must exist.
The impossibility proof follows the pivotal-voter argument.

## Cryptographic and machine boundaries

Finite secrecy computes key fibres and both marginals, including
zero-probability messages and the zero-length singleton block. Its constructive
finite security statement is separate from analytic mutual information, whose
grade inherits the logarithm theory's requirements.

Adaptive games retain the sampled key and persistent private state. Exact oracle
simulation and implementation refinement preserve those probability laws.
Counter-mode constructions use one sampled complete function and a public bit
length fixing chunk boundaries. Computed AES results establish functional
behaviour; PRF/PRP-style security assumptions remain explicit. A semantic query
budget is not a certificate of native running time or timing secrecy. Read the
[cryptography entry point](../../src/libraries/cryptography/Cryptography/Cryptography.grd)
for the remaining obligations.

## Computability and complexity

Named lambda terms are quotiented by alpha-equivalence using name permutations;
constants and binder annotations remain generic. Parallel reduction supports
confluence without changing those representation conventions.

Native and recursive-program diagonal arguments use faithful finite encodings
and termination of the computations in question. They do not require a universal interpreter. The
native-to-recursive translation for each fixed native machine does not establish
reverse translation, dynamic universal evaluation or full model equivalence.
Arbitrary Boolean set oracles are a classical assumption; primitive recursion
is a terminating fragment, not all total computability.

`NP` uses globally sound binary certificates; `NPTIME` separately bounds every
branch of finite nondeterministic tables. First-match native simulations
establish `NPTIME = NP`. `PSPACE` charges the input, head and stored blanks.
Reductions include finite-program witnesses. Native Cook–Levin proves canonical
binary CNF satisfiability NP-complete using a uniform polynomial-time native
transducer. The library leaves `p_equals_np`, robustness across space models,
TQBF completeness and `IP = PSPACE` open. See the
[complexity overview](../../src/libraries/complexity/Complexity/Complexity.grd).

## Programs and separation assertions

The language semantics retains observable traces, finite runs and productive
infinite runs, including endless silent execution. The shared memory model,
used by the OCaml semantics, keeps widths and pointer provenance.
Arm models use explicit Armv8-A/Armv9-A execution profiles. Their
[architecture guide](../../src/mathematics/Language/Language.grd) states what the
models and proofs cover.

An assertion is a set of resources. Ordinary conjunction requires the same
resource to satisfy both assertions. Separating conjunction splits it into
compatible parts, one for each assertion.

The [resource model](../../src/mathematics/Logic/Separation/Basic.grd)
determines what counts as empty ownership. In `ResourceLogic`, the empty
assertion holds at the units of a resource monoid. In `SeparationLogic`,
a separation algebra has a single unit. A true pure assertion owns exactly
that unit, so proving a pure fact does not let a proof discard a heap.

The [partial weakest precondition](../../src/mathematics/Logic/Separation/Partial.grd)
uses a step index and permits an infinite execution. The
[total weakest precondition](../../src/mathematics/Logic/Separation/Total.grd)
uses a least fixed point and requires every thread to return after finitely
many steps.
