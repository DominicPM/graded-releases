(** A decision procedure for equations in commutative rings and semirings,
    and a normaliser for the structure a type has short of that.

    Both sides of an equation are normalised to one canonical polynomial: a
    sum of monomials with integer coefficients over opaque {e atoms}.  An atom
    is any subterm that is not built by a ring operation at the goal's own
    dictionaries — a variable, a function application, a finite sum, an
    inverse, a power with a symbolic exponent, and so on — and atoms are
    compared up to alpha-equivalence after eta contraction. Every change of
    atom representative is certified; the first spelling remains available
    for diagnostics, including binder notation. The operations understood are [+],
    [⋅], [0], [1], numerals, powers whose exponents are numerals or built by
    [Suc], [Zero] and natural addition, natural scaling [n • x] with the
    count read as the coefficient [n • 1], and, in a commutative ring,
    negation and subtraction.

    A big operator, such as a finite sum [Σi ∈ s. f i], a list sum or a
    product, is an atom, but two applications of one operator to the same
    arguments apart from their bodies are one atom when the bodies are equal
    as polynomials: [Σi ∈ s. a ⋅ f i] and [Σj ∈ s. f j ⋅ a] are one atom.
    A body whose values are at the carrier is opened at a canonical variable,
    normalised by the same normaliser, and closed again by the congruence of
    abstraction, nested operators in turn.  This costs a normalisation of
    every such body, so it is done only when the sides, read as they are
    written, differ by an atom with an abstraction argument beside another
    atom met that applies the same operator to the same other arguments; the
    goal is then read again with every body normalised.  The normalisers
    offered to other methods leave bodies as they are written.

    Nothing here is trusted.  The operations are the prelude's, and the laws
    the normaliser uses are those the library registers with the [[algebra]]
    attribute: the class laws and lemmas of its algebraic hierarchy, each
    specialised to the goal type's dictionaries of its own class, so that no
    class or law is known by name.  Each law is proved from them by the
    simplifier once in an environment and recalled by later calls
    ({!Algebra_laws.recall}), at no cost to their search steps; every
    normalisation is then a
    kernel theorem [⊢ t = p] assembled from instances of them, so the
    finished proof is checked like any other and keeps the laws' grade.  A
    law the library proves only above the goal's bound is not used.
    Numeral coefficients are added and multiplied by recursion on their
    binary digits, never by unfolding them in unary, and a power whose
    exponent is a numeral by repeated squaring, with as many products as the
    exponent has binary digits, twice over at most.  Exponents are read with
    the natural numbers' addition and numerals alone, so a theory of rings
    need not import their multiplication; squaring uses the law
    [x ^ (m + n) = x ^ m ⋅ x ^ n], and where that is not visible a refusal
    whose difference has such a power names the law and the theory that
    registers it.

    Where the multiplication need not commute, as in a ring or semiring
    that is not commutative, a monomial is a word of atoms rather than a
    multiset: products are distributed and reassociated but their factors
    never reordered, and a numeral coefficient, which commutes with
    everything, is brought to the front.  Where the type has no such
    multiplication at all, as an additive commutative group or monoid, a
    polynomial is a linear combination of atoms, a multiple being written
    by natural scaling at a numeral of ℕ where ℕ's arithmetic is had, and
    as that many copies of its atom where it is not, and a product, a unit,
    a numeral or a power is an atom.

    A carrier of finite characteristic is read modulo its characteristic.
    Where a law [m • 1 = 0] holds at the carrier, among the laws registered
    [[algebra]] (found by its statement, at the carrier or at a carrier of
    which it is a law, such as the words of every width) or among the goal's
    assumptions, and [m] normalises at ℕ to a numeral [m ≥ 2], as [2 ^ n] does
    for a closed [n], every coefficient that reaches [m] in size while the
    sides are normalised is reduced at once, keeping its sign, so that a
    product of many factors never holds coefficients much larger than [m];
    every coefficient of the normalised sides is then replaced by its residue
    in [\[0, m)], a negative one included.  The residue of a numeral [c = q m +
    r] is proved from the law alone: the numeral of [m] is zero, and
    [C(c) = C(q) ⋅ C(m) + C(r)] by the same numeral arithmetic that adds and
    multiplies coefficients.  What is proved is that the two sides are equal
    as polynomials over ℤ/[m]; an identity that holds only as a function on
    the ring, such as [2 ^ (n - 1) ⋅ x ⋅ (x + 1) = 0], is not decided.  The
    smallest such [m] is used; a law whose count is not a numeral, as at a
    symbolic width, is used only as a rewrite of that count of ones to zero.
    A refusal then prints the difference of the reduced sides, its
    coefficients the residues nearest zero, followed by [modulo m].

    Coefficients are integers of any size, and every numeral is one: a
    polynomial whose coefficients outgrow 65536 binary digits is given up on,
    as too large to prove digit by digit.

    Equational assumptions of the goal whose one side normalises to a single
    monomial with coefficient one — an atom such as an induction hypothesis
    about a finite sum, or a product of atoms — are used as rewrites when the
    two sides do not already agree: a monomial divisible by that side is
    replaced by the other side, and the result normalised again.  Where the
    multiplication need not commute, divisibility is on the left, and
    without multiplication the side must occur as it is. *)

val ring_tactic : Algebra_laws.environment -> Tactics.tactic
(** Prove an equation between two terms of a type with a commutative ring
    or semiring structure, a ring or semiring structure whose multiplication
    need not commute, or an additive commutative group or monoid structure.
    Fails, saying why, when the goal is not such an equation, when the type
    has not even an additive commutative monoid structure, or when the two
    sides normalise to different polynomials even after the equational
    assumptions are used.  A refusal prints the goal's terms by the
    environment's [show], and a long difference of the two sides is cut
    short after its first few monomials. *)

(** {1 The normaliser}

    The same normal forms, offered to methods that reason about the
    polynomials themselves, such as [arith]: a monomial is the sorted list
    of its atoms' indices, with repetition, and a polynomial the list of its
    nonzero terms in a fixed order, so that two terms normalise to the same
    polynomial exactly when [ring] proves them equal without assumptions. *)

type mterm = { c : Big_integer.t; m : int list }
(** A term of a polynomial: its coefficient, of any size, and its monomial. *)

type polynomial = private mterm list
(** A polynomial: its nonzero terms, each monomial's atoms sorted, in
    increasing order of monomial, by degree and then lexicographically.  A
    polynomial is read with [(p :> mterm list)] and made only by the
    functions below, so that {!render} meets no zero coefficient and no term
    out of place. *)

val polynomial : mterm list -> polynomial
(** The polynomial of a list of terms in any order, with each monomial's
    atoms in any order: the terms of one monomial are added, and a term
    whose coefficient is zero is dropped. *)

val zero : polynomial
(** The polynomial of no terms, rendered as the type's zero. *)

type normaliser
(** The goal type's operations and laws with a table of the atoms met so
    far, whose indices the monomials refer to. *)

val normaliser : Algebra_laws.environment -> Tactics.goal -> Kernel.simple_type -> normaliser
(** The normaliser of a type with a commutative semiring structure, its
    dictionaries resolved among the goal's variables and its laws kept
    within the goal's grade.  Fails as {!ring_tactic} does when the type has no
    such structure. *)

val additive_normaliser : Algebra_laws.environment -> Tactics.goal -> Kernel.simple_type -> normaliser
(** The normaliser of a type read as an additive commutative monoid alone,
    whatever more it has: its products, units, numerals and powers are atoms,
    a multiple [c ≥ 2] of an atom is [c • x] for the numeral [c] of ℕ where
    ℕ's numerals, their addition and the laws of natural scaling are had
    here, and that many copies of the atom where they are not, and [n • x]
    is read where the count is a natural number built from [Suc], [Zero],
    addition and numerals.  Negation and subtraction are understood
    as {!normaliser} understands them.  Fails when the type has no additive
    commutative monoid structure here. *)

val additive : normaliser -> bool
(** Whether the normaliser reads its type as an additive commutative monoid
    alone, its products and numerals being atoms. *)

val lacking : Algebra_laws.environment -> Tactics.goal -> Kernel.simple_type -> string
(** What a refusal that a type has no additive commutative monoid structure
    here adds: who has the first of its laws that the laws visible here do
    not give ({!Algebra_laws.missing_law}); [""] when it has them all, or
    when one of its operations does not resolve, which the refusal itself
    explains. The search is made only when a refusal is, so a caller that
    reads several types makes it for those it reports. *)

val lacking_negation : Algebra_laws.environment -> Tactics.goal -> Kernel.simple_type -> string option
(** Why the normaliser of a type reads its negation and subtraction as
    atoms ({!negation}) where both resolve at it: the first of the additive
    group's laws [x - y = x + -y] and [x + -x = 0] that is not had here,
    and who has it ({!Algebra_laws.missing_law}). [None] where both laws
    are had, or where either operation does not resolve. *)

val normalise : normaliser -> Kernel.term -> Kernel.thm * polynomial
(** [⊢ t = p] with [p] the rendering of [t]'s polynomial. *)

val identity_by_assumptions :
  Algebra_laws.environment -> Tactics.goal -> normaliser -> Kernel.term -> Kernel.term -> Kernel.thm option
(** [⊢ a = b] when the two sides normalise to one polynomial, the goal's
    equational assumptions being used as rewrites, as {!ring_tactic} uses
    them, when they do not already agree. The proof depends on the
    assumptions it used, which are facts of the goal. [None] when the sides
    still differ. *)

val render : normaliser -> polynomial -> Kernel.term
(** The canonical term of a polynomial, which {!normalise} maps to itself.
    A negative coefficient needs negation. *)

val atom_term : normaliser -> int -> Kernel.term
(** The atom of an index. *)

val sum : polynomial -> polynomial -> polynomial

val difference_of : polynomial -> polynomial -> polynomial

val plus : normaliser -> Kernel.term -> Kernel.term -> Kernel.term
(** The sum of two terms at the goal type's own addition. *)

val natural : normaliser -> bool
(** Whether the type is ℕ. *)

val negation : normaliser -> (Kernel.term * Kernel.term) option
(** The negation and subtraction that the normaliser reads, each with its
    dictionaries applied: [Some (negate, subtract)] where both resolve and
    the additive group's laws [x - y = x + -y] and [x + -x = 0] are had
    here, and [None] otherwise, their applications then being atoms. A
    client that reads terms as the normaliser does reads them only then. *)
