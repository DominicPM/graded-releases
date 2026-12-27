(** The [arith] method for linear arithmetic over ordered semirings and rings.

    The hypotheses are the facts chained into the method and the premises
    of the goal; other facts of the proof context are not consulted, as in
    Isabelle, so a proof names what it rests on with [using].  The goal is
    proved by refuting its negation together with the hypotheses:
    comparisons [≤], [<], equations [=] and disequations [≠] between terms
    of an ordered carrier, combined by [∧], [∨], [⇒], [¬] and [⇔], are read
    into linear facts over {e atoms}, and a contradiction is sought by
    Fourier–Motzkin elimination ({!Fourier_motzkin}) or the generated simplex
    solver ({!Linear_simplex}).

    {2 Terms}

    Each side of a comparison is normalised by the [ring] normaliser
    ({!Ring.normalise}): sums, numeral multiples, [Suc], [0], [1], numerals
    and, in a ring, negation and subtraction are understood, and every
    other subterm is an atom.  A monomial that is not a single atom — a
    product of variables, say — is one more unknown, so non-linear facts are
    used only as far as they are linear in such products.  At ℕ every
    unknown is nonnegative, and each truncated difference [x - y] that
    occurs linearly is split into the cases [x ≤ y ∧ x - y = 0] and
    [y < x ∧ (x - y) + y = x].

    A monomial [m] with a factor [d⁻¹] or [n / d] whose [d] normalises to a
    nonzero numeral is defined by the equation [d ⋅ m = m' ⋅ n], for [m =
    m' ⋅ (n / d)] and with [n] one for an inverse, so that a division by a
    numeral is multiplication by a rational constant: [t / 2 ≤ y] gives
    [t ≤ 2 ⋅ y].  The equation rests on [x ≠ 0 ⇒ x ⋅ x⁻¹ = 1], registered
    [[algebra]], or else on evaluating [d ⋅ d⁻¹ = 1], once for each [d] in
    a problem; on [x / y = x ⋅ y⁻¹]; and on [d ≠ 0] from the order laws.
    Where neither proves [d ⋅ d⁻¹ = 1] the factor is an unknown like any
    other.

    {2 Propositional structure}

    Conjunctions are split; a disjunction among the hypotheses, a
    disequation, an implication or a negated conjunction whose condition is
    a comparison is a case split, taken only when the linear facts alone are
    not contradictory, at most twelve branching decisions deep. If the
    linear facts already refute one alternative, the other is forced and
    propagated without spending another branching decision; the shared work
    budget still bounds this propagation. A negated comparison is read as
    the reverse strict comparison.  A goal that is a comparison, a
    disjunction or an equation is decided by cases on its comparisons, so
    no classical reasoning is used: the case splits rest on the carrier's
    law [x < y ∨ x = y ∨ y < x], which a decidable order proves
    constructively.

    Any other proposition is an atom, held or refuted as stated, which
    closes a case against its negation.  An implication whose condition is
    not decided by cases is used by modus ponens, once its condition is held
    as stated, and a negated conjunction [¬(A ∧ B)] of two such conditions
    gives [¬B] once [A] is held, and [¬A] once [B] is.  What the reading
    cannot use — such a hypothesis whose condition never comes, a quantified
    hypothesis, a comparison at a carrier the procedure does not read, a
    goal that is not linear arithmetic — is {e dropped}, and a refusal names
    each hypothesis dropped.

    A carrier whose order is linear but not decided, such as an arbitrary
    ordered ring at a type variable, has no such law intuitionistically.
    There a comparison to prove that is a sum of the hypotheses, up to a
    nonnegative constant, is proved as that sum: the elimination refutes
    the hypotheses with the negated goal, and a certificate that takes the
    negated goal exactly once is read as the sum.

    {2 Integers}

    Where the carrier is discrete — the registered laws prove
    [x < y ⇔ x + 1 ≤ y], or at ℕ [x < y ⇔ Suc x ≤ y] — a strict comparison
    is read as that non-strict one, and every derived comparison is tightened
    by the greatest common divisor of its coefficients, so that
    [2 ⋅ x = 1] and [x < y ⇒ y < x + 1 ⇒ ⊥] are refuted.  This is sound
    but incomplete for the integers.  Elsewhere the facts are refuted over
    the rationals, completely.

    {2 Proofs}

    Nothing the search finds is trusted.  Its certificate — which facts to
    add with which multipliers, and which sums to tighten — is replayed
    through the kernel: each fact is kept as a theorem [p ⋈ q] between two
    polynomials with positive coefficients and no monomial in common, sums
    are formed by the carrier's monotonicity of addition and transitivity,
    common summands cancelled, and the final comparison of two constants
    refuted by the laws [0 ≤ 1] and [0 < 1] (at a discrete carrier from
    [0 + 1 ≤ 1]), or else by [evaluate].  The laws used are the prelude's
    order laws and
    those the library registers [[algebra]], found by statement as [ring]
    finds its laws, never by name: cancellation [z + x ≤ z + y ⇔ x ≤ y],
    trichotomy [x < y ∨ x = y ∨ y < x] (or totality in the form
    [x < y ∨ y ≤ x]), discreteness as above, and at ℕ [0 ≤ x],
    [x ≤ y ⇒ x - y = 0] and [y ≤ x ⇒ (x - y) + y = x].  A law the library
    proves only above the goal's grade is not used, so a constructive goal
    gets a constructive proof.  Nor does a law the grade admits stand in for
    a less graded one: of the routes to a law, such as a classical totality
    and a decidable trichotomy, the least graded is taken, and a comparison
    that is a sum of the hypotheses is proved as one before it is decided
    by cases on a split above their grade, so that a classical bound gives
    the proof that a constructive one would. *)

open Kernel

val arithmetic_tactic : Algebra_laws.environment -> thm list -> Tactics.tactic
(** [arithmetic_tactic env facts] proves the goal from the chained [facts] and
    the goal's own premises, or fails saying why: no contradiction was found, or
    a carrier lacks the laws the method needs. A refusal lists the first six
    linear facts it searched, as the environment prints them, says that a
    result about them is about their linear abstraction where a product of
    unknowns is an unknown of its own, and names each limit of a generated
    search that the problem reached, such as the generated simplex's
    admission limits, outside any trace. A rejection of the method's own
    certificate or replay, which no other method stands in for, is a
    {!Replay_fault.Fault} inside the method and is refused as ["arith: internal:
    ..."] where it leaves it ({!Replay_fault.confine}). A stale generated
    export that the method would call is a {!Replay_fault.Stale}, for which
    no slower search stands in, and is refused naming the command that
    regenerates it. Cheap elimination cases retain
    the Fourier–Motzkin path. Dense multi-variable systems whose estimated
    shadow growth exceeds its retained cap can try simplex first; if
    elimination reaches that cap, it can also try the same backend. A
    separately admitted bounded generated LRA attempt can propose original
    rational weights. These are checked as exact integer combinations and
    reconstructed by the same kernel replayer; the resulting theorem is
    certified against the original signature and obligation. A generated model
    has no proof authority and does not establish integer satisfiability.
    Backend faults and actual exhaustion never select a fallback. *)

type proposal = variables:int -> inputs:Linear_form.constraint_ array -> Linear_certificate.cert option
(** An invocation-local, untrusted producer of an inconsistent-constant DAG.
    It receives a separate numeric input array and the size of its exact unknown
    map, never kernel facts, carrier laws or a theorem resolver. Array writes do
    not modify the owner's captured facts. Numeric values are immutable.
    [None] requests the usual Fourier–Motzkin search; [Some certificate] must
    replay against those exact facts, with every node's claimed form and
    strictness checked. A malformed candidate is a refusal, never a search miss.
    The callback must honor caller work and magnitude allowances. *)

type indexed_literal = {
  positive : bool;
  atom : int;
}
(** A globally numbered arithmetic atom, asserted when [positive] and denied
    otherwise. The numbering belongs to one {!atom_preparation}. *)

type atom_preparation
(** An invocation-local quotation of exact HOL order atoms. It contains no
    arithmetic-search result and retains no callback guard. *)

type preparation_refusal =
  | Unsupported of string
      (** An atom, carrier or numbering that quotation does not read. *)
  | Lacking_laws of string
      (** The carrier's laws visible here lack one that quotation needs; the
          reason names the missing laws. *)
(** Why {!prepare_atoms} refuses its atoms. *)

val refusal_reason : preparation_refusal -> string
(** The reason a refusal gives. *)

val prepare_atoms : Algebra_laws.environment -> context:term list -> bound:World.t ->
  (int * term) list -> (atom_preparation, preparation_refusal) result
(** [prepare_atoms env ~context ~bound atoms] reads the distinct, nonnegative
    global identifiers and HOL atoms in their supplied order. Every atom must
    be one [≤] or [<] comparison over the same supported ordered-ring carrier;
    whether the carrier also reads the complement of each is
    {!prepared_complements}. The result fixes one sparse unknown numbering
    across all constraints. Unsupported atoms, carriers, duplicate identifiers
    and duplicate atoms are refused as [Unsupported], and a carrier whose
    visible laws lack one that quotation needs as [Lacking_laws]; callback
    faults, cancellation and resource exhaustion propagate unchanged.

    Quotation validates every source assumption against [env]'s nominal
    signature, [context] and [bound]. The returned object keeps the original
    unguarded environment and immutable kernel evidence, never the guarded
    resolver, display or request callbacks used during this invocation. *)

val decide_atom : Algebra_laws.environment -> context:term list -> bound:World.t ->
  term -> thm option
(** [decide_atom env ~context ~bound atom] proves [⊢ atom ∨ ¬atom] for a
    comparison [≤] or [<], or an equation, between terms of an ordered
    carrier whose laws decide it by cases, as the method decides a goal: the
    totality law [x ≤ y ∨ y < x] for a comparison, and antisymmetry besides
    for an equation. The laws are found by statement among the prelude's
    order facts and those the library registers [[algebra]], at or below
    [bound]. A test [k ∣ x] of a carrier's divisibility relation (the
    [divides] of {!ordered_carrier}) is decided as the equation [x mod k =
    0] that its law equates it with ({!divisibility_law}). Any other atom,
    or a carrier without those laws, gives [None];
    callback faults, cancellation and exhaustion propagate unchanged. *)

type order_laws = {
  at_most : term;  (** [x ≤ y] without its arguments, its dictionaries applied *)
  reflexive : term -> thm;  (** [reflexive x] is [⊢ x ≤ x] *)
  antisymmetric : term -> term -> thm;  (** [antisymmetric x y] is [⊢ x ≤ y ⇒ y ≤ x ⇒ x = y] *)
}
(** The reflexivity and antisymmetry of an ordered carrier's order, proved
    once and instantiated at the terms given. *)

val order_laws : Algebra_laws.environment -> context:term list -> bound:World.t -> simple_type ->
  order_laws option
(** [order_laws env ~context ~bound ty] are the order laws of [ty] when it is an ordered
    carrier ({!ordered_carrier}) whose reflexivity [x ≤ x] and antisymmetry
    [x ≤ y ⇒ y ≤ x ⇒ x = y] are found by statement among the prelude's order
    facts and the laws the library registers [[algebra]], at or below
    [bound]; [None] otherwise. Both laws are proved by this call, so the
    instances keep no callback of [env]. Callback faults, cancellation and
    exhaustion propagate unchanged. *)

val nonnegative : Algebra_laws.environment -> context:term list -> bound:World.t ->
  term list -> thm list
(** [nonnegative env ~context ~bound terms] proves [⊢ 0 ≤ t] for each term
    [t] of a natural carrier, by its law [Zero ≤ n] at or below [bound],
    with [0] the carrier's zero as {!ordered_carrier} gives it; terms of
    other types, or of a carrier without the law, give no theorem. A solver
    that reads a natural carrier as the integers needs these facts to
    exclude negative values. Callback faults, cancellation and exhaustion
    propagate unchanged. *)

val truncated_differences : Algebra_laws.environment -> context:term list -> bound:World.t ->
  term list -> thm list
(** [truncated_differences env ~context ~bound terms] proves, for each term
    [x - y] of [terms] whose operation is the truncated subtraction of a
    natural carrier, its two cases
    [⊢ (x ≤ y ∧ x - y = 0) ∨ (y < x ∧ (x - y) + y = x)], by the carrier's
    laws of truncated subtraction and of the order at or below [bound],
    with [0] the carrier's zero as {!ordered_carrier} gives it; terms of
    any other form, or of a carrier without those laws, give no theorem. A
    solver that reads a natural carrier as the integers, and so cannot read
    its subtraction as theirs, needs these facts to know the difference.
    Callback faults, cancellation and exhaustion propagate unchanged. *)

val quotient_laws : Algebra_laws.environment -> context:term list -> bound:World.t ->
  term list -> thm list
(** [quotient_laws env ~context ~bound terms] states, for each term of
    [terms] that is a quotient [n / d] or an inverse [d⁻¹] at an ordered
    field, what the field's laws at or below [bound] say of it: [⊢ d ⋅ (n /
    d) = n], or [⊢ d ⋅ d⁻¹ = 1], where [d] is a nonzero numeral; and
    otherwise [⊢ ¬(d = 0) ⇒ d ⋅ (n / d) = n] by the law [x ≠ 0 ⇒ x ⋅ x⁻¹ =
    1], and [⊢ d = 0 ⇒ n / d = 0] by the convention [0⁻¹ = 0], each where
    the field registers its law, with [0] and [1] the carrier's as
    {!ordered_carrier} gives them. A solver that reads the quotient as an
    uninterpreted term needs these facts to know it. Terms of any other
    form give nothing. Callback faults, cancellation and exhaustion
    propagate unchanged. *)

val negated_products : Algebra_laws.environment -> context:term list -> bound:World.t ->
  term list -> thm list
(** [negated_products env ~context ~bound terms] proves, for each product
    [x ⋅ y] of [terms] at a ring in which a factor is a negation, that it
    is the product of the factors without the negation, negated: [⊢ (-a) ⋅ y
    = -(a ⋅ y)], [⊢ x ⋅ (-b) = -(x ⋅ b)], or [⊢ (-a) ⋅ (-b) = a ⋅ b], by
    the ring normaliser's reading of both sides at or below [bound]; terms of
    any other form, or of a carrier without negation, give no theorem. A
    solver that reads a product of unknowns as an uninterpreted term, which
    it does not relate to the product without the negation, needs these
    facts to recognise one as the other. Callback faults, cancellation and
    exhaustion propagate unchanged. *)

val division_laws : Algebra_laws.environment -> context:term list -> bound:World.t ->
  term list -> thm list * string list
(** [division_laws env ~context ~bound terms] states, for each term of
    [terms] that is a quotient [x div y] or a remainder [x mod y] at an
    ordered carrier, at any divisor [y], the laws of division by which the
    arithmetic method reads a quotient by a nonzero numeral, as the carrier
    registers them at or below [bound]: [⊢ y ⋅ (x div y) + x mod y = x],
    [⊢ 0 < y ⇒ 0 ≤ x mod y] and [⊢ 0 < y ⇒ x mod y < y], and at a carrier
    with negative elements [⊢ y < 0 ⇒ 0 ≤ x mod y] and
    [⊢ y < 0 ⇒ x mod y < -y], with [0] the carrier's zero as
    {!ordered_carrier} gives it. Each law the carrier lacks is shown instead,
    as its instance, in the second list; terms of any other form give
    nothing. A solver that axiomatises a quotient by a divisor term by
    clauses guarded by the divisor's sign needs these facts to prove them.
    Callback faults, cancellation and exhaustion propagate unchanged. *)

type ordered_carrier = {
  carrier : simple_type;
  at_most : term;  (** [x ≤ y] without its arguments, its dictionaries applied *)
  less : term;
  add : term;
  zero : term;
  one : term;
  negate : term option;
      (** [None] where the additive group's laws [x - y = x + -y] and
          [x + -x = 0] are not had here, and arithmetic reads a negation
          as an atom ({!Ring.negation}) *)
  subtract : term option;
      (** ring subtraction, under the condition of [negate]: [None] at ℕ,
          whose subtraction truncates *)
  multiply : term option;
  invert : term option;
  fraction : term option;  (** [x / y], which arithmetic reads as [x ⋅ y⁻¹] by its prelude law *)
  quotient : term option;  (** [x div y], whose laws for a nonzero numeral divisor are found by statement *)
  remainder : term option;  (** [x mod y] *)
  absolute : term option;  (** [|x|], the operation of the registered laws [0 ≤ x ⇒ |x| = x] and [x ≤ 0 ⇒ |x| = -x] *)
  numeral : term option;  (** the binary numeral, applied to a natural's binary digits *)
  natural : bool;  (** whether the carrier is ℕ, every element of which is nonnegative *)
  discrete : bool;  (** whether [x < y] is [x + 1 ≤ y], the law integer arithmetic reads *)
  indiscrete : string option;
      (** [None] when [discrete]; otherwise why not, as arithmetic notes the
          law it lacks, such as [ℤ has no law x < y ⇔ x + 1 ≤ y from the
          [algebra] laws visible here] *)
  fractions : string option;
      (** [None] where a fraction of numerals [p / q] denotes its rational,
          as replay proves [q ⋅ q⁻¹ = 1] at a nonzero numeral [q] by the law
          [x ≠ 0 ⇒ x ⋅ x⁻¹ = 1] or by evaluation; otherwise why not, as
          arithmetic notes the law it lacks *)
  negations : string option;
      (** [None] where [negate] and [subtract] are given, or where the
          carrier has no negation or subtraction to read; otherwise why
          their applications are atoms, as {!Ring.lacking_negation} says *)
  divides : term option;
      (** the divisibility relation [R], its dictionaries applied, of a law
          [∀d n. R d n ⇔ n mod d = 0] registered [[algebra]] at or below
          the bound, read by its shape, with [mod] the carrier's remainder
          and [0] its zero; [None] where no such law is visible *)
  cast : term option;
      (** at a carrier that is not discrete, the integer cast [c] of a law
          [∀x. c (f x) ≤ x ∧ x < c (f x + 1)] registered [[algebra]] at or
          below the bound, read by its shape, with [≤] and [<] the
          carrier's comparisons and [+] and [1] those of the ordered
          carrier of [f x], the integers; [None] where no such law is
          visible *)
  floor : term option;  (** the floor [f] of the law that gives [cast] *)
  integral : term option;
      (** the integer test [P] of a law [∀x. P x ⇔ c (f x) = x] registered
          [[algebra]] at or below the bound, read by its shape, for the
          [cast] [c] and the [floor] [f]; [None] where no such law is
          visible *)
}
(** The operations of an ordered carrier that arithmetic reads, each the
    class operation at the carrier with its dictionaries applied. Nothing is
    recognised by a library name. *)

val ordered_carrier : Algebra_laws.environment -> context:term list -> bound:World.t ->
  simple_type -> (ordered_carrier, string option) result
(** [ordered_carrier env ~context ~bound ty] reads [ty] as arithmetic does: a
    carrier with a commutative semiring structure and the comparisons, whose
    addition cancels in comparisons, with the laws proved at or below
    [bound]. A carrier that arithmetic reads without its products, whose
    numerals are then atoms, is not one. A type with comparisons that it
    cannot read so gives
    [Error (Some why)], [why] naming the operations or laws it lacks as
    arithmetic notes them; any other type gives [Error None]. The terms
    carry no proof authority: a client that builds a proposition from them
    must prove it, as {!reconstruct_facts} does. Callback faults,
    cancellation and exhaustion propagate unchanged. *)

val divisibility_law : Algebra_laws.environment -> context:term list -> bound:World.t -> term -> thm option
(** [divisibility_law env ~context ~bound (R k x)] is [⊢ R k x ⇔ x mod k =
    0], the instance at [k] and [x] of the law by which {!ordered_carrier}
    reads [R] as the divisibility relation of the carrier of [k] (its
    [divides]); [None] when [R] is not that relation or there is none. The
    proposition [x mod k = 0] is the law's own. Callback faults,
    cancellation and exhaustion propagate unchanged. *)

val floor_law : Algebra_laws.environment -> context:term list -> bound:World.t -> term -> thm option
(** [floor_law env ~context ~bound (f x)] is [⊢ c (f x) ≤ x ∧ x < c (f x +
    1)], the instance at [x] of the law by which {!ordered_carrier} reads
    [c] and [f] as the integer cast and the floor of the carrier of [x]
    (its [cast] and [floor]); [None] when [f] is not that floor or there is
    none. The proposition is the law's own. Callback faults, cancellation
    and exhaustion propagate unchanged. *)

val integral_law : Algebra_laws.environment -> context:term list -> bound:World.t -> term -> thm option
(** [integral_law env ~context ~bound (P x)] is [⊢ P x ⇔ c (f x) = x], the
    instance at [x] of the law by which {!ordered_carrier} reads [P] as the
    integer test of the carrier of [x] (its [integral]); [None] when [P] is
    not that test or there is none. The proposition is the law's own.
    Callback faults, cancellation and exhaustion propagate unchanged. *)

val distributed_cast : Algebra_laws.environment -> context:term list -> bound:World.t -> term -> thm option
(** [distributed_cast env ~context ~bound (c s)] is [⊢ c s = r] for the
    integer cast [c] of the carrier of [c s] (its [cast] in
    {!ordered_carrier}): [r] is the cast distributed over the sums,
    differences, negations and products of [s] and taken to its zero, one
    and numerals, by the laws [c (a + b) = c a + c b], [c (a - b) = c a -
    c b], [c (-a) = -c a], [c (a ⋅ b) = c a ⋅ c b], [c 0 = 0], [c 1 = 1]
    and [c (numeral k) = numeral k] registered at the carrier at or below
    [bound], each found by its statement; the cast of any other term of
    [s] is left as it is. A difference or negation is distributed where
    both carriers' normalisers read their negations, and a product where
    both carriers have products. [None] when [c] is not that cast or a law
    the term needs is not visible. Callback faults, cancellation and
    exhaustion propagate unchanged. *)

val transported_atoms : Algebra_laws.environment -> context:term list -> bound:World.t ->
  simple_type -> term list -> thm list option
(** [transported_atoms env ~context ~bound ty atoms] reads each comparison of
    [atoms] at the carrier [ty] whose integer cast [c] {!ordered_carrier}
    gives: [⊢ A = A'] for each atom [A], in order, where [A'] is [A] with
    every cast in it distributed ({!distributed_cast}), and for a
    comparison [a ≤ b] or [a < b] of the integers first read as [c a ≤ c b]
    or [c a < c b] by the law [c a ≤ c b ⇔ a ≤ b] or [c a < c b ⇔ a < b]
    registered at [ty] at or below [bound], found by its statement. Any
    other atom is itself. A Farkas combination of comparisons of the
    integers and of [ty], which an engine reads with [c t] as [t], is then
    one of comparisons of [ty]. [None] when [ty] has no cast or a law that
    an atom needs is not visible. Callback faults, cancellation and
    exhaustion propagate unchanged. *)

val specification_instances : ?admits:(simple_type -> bool) -> Algebra_laws.environment ->
  context:term list -> bound:World.t -> term list -> thm list
(** [specification_instances ?admits env ~context ~bound terms] instantiates,
    at each application [f t̄] in [terms] that lies outside every binder and
    whose value lies in an ordered carrier, or in another type that [admits]
    accepts (none by default), the law registered [[algebra]] there
    that specifies [f] by the two cases of the order: a law [(a ≤ b ⇒ f x̄ =
    r) ∧ (b ≤ a ⇒ f x̄ = s)] over distinct variables [x̄], neither of whose
    right sides mentions [f], such as [(0 ≤ x ⇒ |x| = x) ∧ (x ≤ 0 ⇒ |x| =
    -x)] for the absolute value and [(x ≤ y ⇒ max x y = y) ∧ (y ≤ x ⇒ max x
    y = x)] for the maximum; at an admitted type, any registered law of
    that form whose dictionaries resolve there, as the maximum of machine
    words by the laws of their linear order. The laws are found by statement, at or below
    [bound]; no operation is named. Each instance is stated at the application
    as it is written, its dictionaries included, and is given once for each
    distinct application, in the order they are met. Only the variables of
    [terms] occur in it, so a refutation can use it as a ground fact. Callback
    faults, cancellation and exhaustion propagate unchanged. *)

val prepared_variables : atom_preparation -> int
(** The size of the exact sparse unknown map shared by the prepared
    constraints. *)

val prepared_unknowns : atom_preparation -> (int * term) list
(** The exact HOL term represented by every sparse unknown, in numeric order.
    A nonlinear monomial is retained as its original ring term and remains an
    opaque variable to linear search. This map lets a combined solver align
    arithmetic variables with a shared congruence term table without trusting
    either numbering. *)

val prepared_discrete : atom_preparation -> bool
(** Whether the quoted HOL carrier has the registered discreteness law used by
    integer arithmetic. The generated rational constraints are sound for this
    carrier, but a satisfying rational assignment is only a relaxation
    candidate and must not terminate discrete search. *)

val prepared_complements : atom_preparation -> bool
(** Whether the quoted carrier reads the complement of each atom, [y < x]
    from [¬(x ≤ y)] and [y ≤ x] from [¬(x < y)], by its law
    [x ≤ y ∨ y < x] at or below the preparation's bound. A replay that needs
    the complement of a denied atom without it raises
    {!Lacking_law}; a client that weighs the complements of arbitrary
    atoms needs it. *)

exception Lacking_law of string
(** A replay needs a law that the carrier's visible laws do not supply, as
    the reason names: the complement of a denied atom
    ({!prepared_complements}), or a law that a product certificate's facts
    are derived by ({!reconstruct_products}). This is a gap in the context
    of the preparation rather than a defect of the certificate. *)

val prepared_constraints : atom_preparation -> (int * Linear_form.constraint_) list
(** The exact numeric constraint of every global atom, in preparation order.
    Each constraint is [form ≥ 0], strict for [form > 0]. Its sparse integer
    coefficients embed exactly into the generated rational arithmetic. *)

val prepared_facts : atom_preparation -> (int * thm) list
(** The original kernel assumption for every prepared atom, in preparation
    order. These facts are evidence only; generated arithmetic search never
    receives them. *)

val prepared_atom : atom_preparation -> int -> term option
(** Recover the exact HOL atom assigned a global identifier. *)

val reconstruct_weights : limits:Linear_weights.limits -> ?target:term -> atom_preparation ->
  clause:Clause.literal list -> (Graded_rational.rational * indexed_literal) list -> thm
(** Reconstruct falsity from generated Farkas weights. Every weighted literal
    must be the negation of a literal in [clause], and every clause atom must
    belong to the preparation. The exact positive or complementary HOL facts
    are rebuilt under a fresh callback guard, combined by
    {!Linear_weights.of_weights}, replayed with the existing kernel arithmetic
    replayer, weakened to all clause hypotheses, and certified against the
    captured signature, context and grade.

    A denied atom's fact is its complement, which needs the carrier's split
    ({!prepared_complements}); without it, or without another law that the
    replay of the combination needs, the replay raises
    {!Lacking_law}. Where the weights deny one atom only, and they
    weigh each asserted fact a whole multiple of it, the atom itself is the
    sum of those facts, up to a nonnegative constant, and is proved so
    without its complement: so where the carrier has no split, and where
    [target] is that atom. With [target] proved so, the theorem is [target]
    from the hypotheses of the clause's other literals, weakened to them all;
    otherwise it is falsity as above.

    The weights are those of the rationals the facts denote. Quotation keeps
    a factor [d⁻¹] or [n / d] of a monomial as an unknown of its own, so where
    the combination leaves such a monomial, with [d] a nonzero numeral, its
    equation [d ⋅ m = m' ⋅ n] is added at the weight that cancels it, from
    the registered law [x ≠ 0 ⇒ x ⋅ x⁻¹ = 1]. A combination that cancels
    without them is replayed unchanged.

    The weights and all numeric certificates are untrusted. Unknown global
    identifiers, malformed clause mappings, changed quotation, invalid weights
    and non-contradictory combinations raise
    {!Linear_weights.Invalid_certificate}; callback faults, cancellation and
    exhaustion retain their identities. No arithmetic search is performed. *)

val reconstruct_facts : limits:Linear_weights.limits -> Algebra_laws.environment ->
  context:term list -> bound:World.t -> (Graded_rational.rational * thm) list -> thm
(** [reconstruct_facts ~limits env ~context ~bound weighted] proves falsity
    from kernel facts with rational weights. Each fact concludes a comparison
    [x ≤ y] or [x < y] over one ordered carrier and may rest on any
    hypotheses. Each side is normalised as a polynomial, a nonlinear monomial
    being an opaque unknown, so a fact may itself be derived, such as a
    product of two bounds or a square. As {!reconstruct_weights} does
    for clause literals, the weighted combination is built by
    {!Linear_weights.of_weights}, numeral denominators folded into
    coefficients, and replayed with the kernel arithmetic replayer. The
    theorem keeps the union of the facts' hypotheses and is certified
    against [env]'s signature, [context] and [bound].

    The weights are untrusted. An empty list, a fact that is not such a
    comparison, facts at two carriers, invalid weights and a combination that
    is not a false constant comparison raise
    {!Linear_weights.Invalid_certificate}, and a law that the replay needs
    and the carrier's visible laws do not supply raises {!Lacking_law}.
    Callback faults, cancellation and exhaustion retain their identities. No
    arithmetic search is performed. *)

(** A fact of a degree-two certificate over the hypotheses of a clause, the
    negations of its literals in clause order, each a comparison [x ⋈ y]
    read as [0 ⋈ d] for [d = y - x]:
    - [Hypothesis k], the hypothesis [k] itself;
    - [Product (i, j)], [0 ≤ dᵢ ⋅ dⱼ], strict when both hypotheses are;
    - [Multiple (r, i, j)], [0 ≤ r ⋅ dᵢ] for opposite non-strict hypotheses
      [i] and [j], which give [dᵢ = 0];
    - [Square r], [0 ≤ r ⋅ r].
    A product variable's definition needs no fact: the term of a product is
    the product of its factors' terms, which normalisation multiplies out. *)
type product_fact =
  | Hypothesis of int
  | Product of int * int
  | Multiple of term * int * int
  | Square of term

val reconstruct_products : limits:Linear_weights.limits -> atom_preparation ->
  clause:Clause.literal list -> (Graded_rational.rational * product_fact) list -> thm
(** Reconstruct falsity from a degree-two certificate on the hypotheses of an
    arithmetic theory clause: each weighted fact ({!product_fact}) is derived
    in the kernel, and the combination is replayed by
    {!reconstruct_facts}, each product being a nonlinear monomial of the
    normalised polynomials. A product of nonnegative factors is nonnegative
    by cases on their signs, from the carrier's law that positive factors
    have a positive product, found by its statement; a square by cases on the
    sign of its root.

    At ℕ, which has no negation, each fact is stated with nothing negated,
    by ℕ's own laws. The product of [p ≤ q] and [p' ≤ q'] is
    [p ⋅ q' + q ⋅ p' ≤ q ⋅ q' + p ⋅ p']: each [q] is its truncated
    difference from [p] plus [p], by the law [p ≤ q ⇒ (q - p) + p = q],
    or, where no subtraction is visible, a witness [q = p + d] of the
    order's law [p ≤ q ⇒ ∃d. q = p + d], which leaves the product of the
    differences, at least zero, on the right. Of two strict hypotheses the
    product is strict, by discreteness.
    An equation multiple [r] of opposite hypotheses [p ≤ q] and [q ≤ p] is
    [r ⋅ p ≤ r ⋅ q], and a square is at least zero.

    The theorem is weakened to all clause hypotheses and certified against
    the captured signature, context and grade.

    The certificate is untrusted. A hypothesis outside the clause, an
    equation multiple of strict or non-opposite hypotheses, and a
    combination that is not a false constant comparison raise
    {!Linear_weights.Invalid_certificate}. An operation or law that the
    carrier's visible laws do not supply, as multiplication, the product
    law, ℕ's law of truncated difference or the complement of a denied
    atom, raises {!Lacking_law}. Zero weights are dropped. No arithmetic
    search is performed. *)

val reconstruct_integer_refutation : atom_preparation ->
  clause:Clause.literal list -> Linear_certificate.refutation -> thm
(** Reconstruct a generated integer refutation tree for the exact negations of
    an arithmetic theory clause. The clause must contain only atoms from the
    preparation. Its negated literals are quoted in clause order, exactly as
    the generated integer validator reconstructs its input rows, a denied
    atom as its complement and, at a discrete carrier, a strict comparison
    strengthened by its discreteness. Every tree node is replayed through
    the existing kernel arithmetic replayer, a split as a case of the
    carrier's [x ≤ y ∨ y < x], and certified against the captured signature,
    context and grade. At a carrier that is not discrete, the sides of a
    split, and of the strict fact its upper case strengthens, must be the
    integer casts [c s] of the carrier's floor law ({!ordered_carrier}) with
    each cast distributed: the split is the integers' [s ≤ s' ∨ s' < s] and
    the strengthening their discreteness, both read by the laws
    [c a ≤ c b ⇔ a ≤ b] and [c a < c b ⇔ a < b]. A law among these that the
    carrier's visible laws do not supply raises {!Lacking_law}. *)

val arithmetic_proposal_tactic : proposal -> Algebra_laws.environment -> thm list -> Tactics.tactic
(** Arithmetic with a passive producer used only within this invocation.
    The default methods and native solver linkage are unchanged.
    Its result is reconstructed by the existing kernel
    replayer and checked against the original goal's nominal signature, grade,
    hypotheses and context. Callback exceptions, cancellation and exhaustion
    propagate unchanged, including [Failure] and [Invalid_argument]. *)

(** {1 The omega test}

    The [omega] method reads the goal and its hypotheses as [arith] does:
    the facts chained into the method and the premises of the goal, the
    goal proved by refuting its negation with them.  Comparisons [≤], [<],
    [=] and [≠] between terms of a {e discrete} carrier — the registered
    laws prove [x < y ⇔ x + 1 ≤ y], as at ℤ, or [x < y ⇔ Suc x ≤ y] at ℕ —
    are read into linear constraints over unknowns, under [∧], [∨], [¬], [⇒]
    and [⇔]; the comparisons of any other carrier are not read.  Each side
    is normalised by the [ring] normaliser, so sums, numeral multiples,
    negation and subtraction in a ring, [Suc] and numerals are understood,
    and every other subterm, a product of variables included, is an
    unknown.

    {2 What is decided}

    For an explicit falsity goal discharged by the direct [omega] tactic, the
    complete prepared conjunction is first offered to the bounded integer
    driver generated from the checked Graded search. A returned tree passes its
    generated structural checker and is replayed through the kernel; if that
    driver gives up, {!Omega_search} eliminates equalities and can use the
    same generated simplex solver as [arith] to refute the rational relaxation.
    If that fails, it continues with integer elimination. Other entry points
    try {!Omega_search} first. Resource limits can stop either search.

    Integer elimination can prove results beyond Fourier–Motzkin
    elimination with tightening. Examples include
    [27 ≤ 11 ⋅ x + 13 ⋅ y ≤ 45 ⇒ -10 ≤ 7 ⋅ x - 9 ⋅ y ≤ 4 ⇒ ⊥], equations
    that need the modular substitution of Pugh's test, and divisibility:
    [3 ⋅ x + 5 ⋅ y = 1] has integer solutions and [6 ⋅ x + 10 ⋅ y = 1] has
    none.  Disjunctions, disequations, implications and negated
    conjunctions among the hypotheses are split into cases, at most twelve
    deep, and a goal that is a comparison, an equation or a disjunction is
    decided by cases on its comparisons.  At ℕ every unknown is
    nonnegative, and each truncated difference [x - y] is split into
    [x ≤ y] with [x - y = 0], and [y < x] with [(x - y) + y = x].

    Division and remainder by a numeral are read as unknowns with their
    defining constraints: for each [n div d] or [n mod d] whose divisor
    normalises to a nonzero numeral, the facts [d ⋅ (n div d) + n mod d = n],
    [n mod d < d] for a positive divisor or [n mod d < -d] for a negative one
    and, at a carrier with negative elements, [0 ≤ n mod d] are added, so
    that [2 ⋅ (n div 2) + n mod 2 = n], parity, and the residues modulo 4,
    256 and 2 ^ 32 are decided together with the rest of the linear
    arithmetic.  The divisor may be any closed term that evaluates to a
    numeral, as [2 ^ 32] and [2 ^ 64] do, of any size, since the
    coefficients are integers of any size; a divisor that is not a nonzero
    numeral, or one whose laws the library does not register, leaves the
    quotient an unknown without facts, dropped from the reading, and the
    refusal says which.

    Any other application is an unknown, and the laws the library registers
    [[algebra]] about it are read as rules for it, without the prover naming
    the constant: a law whose conclusion, under any hypotheses, is an equation
    whose left side is an application of a constant that is not an arithmetic
    operation, or a comparison one of whose sides is, fires on each unknown
    that instance matches, provided the instance mentions no variable the
    application does not, except a dictionary of a class, which is the
    canonical one of its type.  Closed unknowns of the instance are folded into
    numerals first, by the evaluator's numeral arithmetic and the theory's
    simplifier applied to them alone: the bound [unsigned x < 2 ^ dimension_of
    univ] of a word of eight digits is read as [unsigned x < 256], and the
    unknown [unsigned x] of the goal is untouched.  It is added as a
    hypothesis, and a conditional one, such as [x ≤ y ⇒ min x y = x] from the
    specification of [min], is split into cases on its condition with the
    rest of the goal's case splits.  So [min], [max] and [|x|] are read from
    their specifications, a conditional [if x <=? y then a else b] from the
    two laws [x ≤ y ⇒ … = a] and [y < x ⇒ … = b], a cast [of_nat (m + n)]
    from its sum law, and its nonnegativity [0 ≤ of_nat n] from its own law.
    No more than sixty-four such unknowns are read in one case; the laws of
    any more are dropped from the reading.

    The method refuses, saying why, when nothing in the goal is linear
    arithmetic over a discrete carrier, when the constraints have an integer
    solution, or when the search gave up: a shadow needed more constraints
    than the limits allow, or the grey shadow had too many cases.  That the constraints have an integer
    solution is the reason given only when the search did not give up and
    the reading of the case dropped nothing: where it dropped a hypothesis,
    a solution of the constraints read says nothing of the goal, and the
    refusal names what was dropped instead.

    {2 Proofs}

    Nothing the search finds is trusted.  Its refutation — which constraints
    to add with which multipliers, which sums to divide by a common divisor,
    and where to split on [e ≤ i ∨ i < e] — is replayed through the kernel
    exactly as [arith] replays a Fourier–Motzkin certificate, by the
    carrier's laws that [arith] finds by their statements among the facts
    registered [[algebra]]: the prelude's order laws, cancellation
    [z + x ≤ z + y ⇔ x ≤ y], totality or trichotomy, discreteness, and at ℕ
    [0 ≤ x] and the laws of truncated subtraction.  The modular substitution
    of an equality introduces no variable or quantifier in the proof, since
    the variable it introduces is a linear expression of the others.  For
    [div] and [mod], the laws are [d ⋅ (n div d) + n mod d = n], [0 < d ⇒ n mod
    d < d] and [0 < d ⇒ 0 ≤ n mod d], also found by their statements, whose
    premise [0 < d] for a numeral is proved by the order laws, as a positive
    constant against zero is refuted.  A law the library proves only above
    the goal's grade is not used, so a constructive goal gets a constructive
    proof where the split laws are constructive. *)

val omega_prove : Algebra_laws.environment -> thm list -> Tactics.goal -> (thm, string) result
(** [omega_prove env facts goal] is [⊢ goal.w] from the [facts] by the omega
    method when it refutes the facts and the negation of the goal, or the
    reason, whose text begins [omega: ].  This is the entry for a driver
    that composes procedures over one goal — for a word goal, after a
    simplification that rewrites its statements to ones about ℕ or ℤ: it
    neither raises on a refusal nor changes the goal, and an exhausted budget
    still escapes as {!Search_control.Resource_limit}. If exact search gives
    up on a falsity goal, the generated driver can still supply a refutation
    for kernel replay. *)

val omega_tactic : Algebra_laws.environment -> thm list -> Tactics.tactic
(** [omega_tactic env facts] proves the goal from the chained [facts] and, as
    the method registers it, the goal's premises, or fails with the reason.
    An explicit falsity goal tries the generated checked integer driver on the
    complete prepared input before the exact omega fallback. *)

val arithmetic_method_tactic : Algebra_laws.environment -> thm list -> Tactics.tactic
(** The [arith] method: {!arithmetic_tactic}, and where it refuses, the omega
    test of {!omega_prove}, which decides the integers. Both attempts share
    goal-local dictionary canonicalisation, specialised facts, carrier
    normalisers and established laws; branch state and hypothesis numbering
    remain separate. No preparation is retained after the invocation.
    On a rational carrier, the method first offers the complete prepared
    constraint set to the bounded generated LRA backend. A proposed
    contradiction is checked and kernel replayed; where none is proposed,
    or the one proposed is malformed, exact Fourier–Motzkin elimination
    decides. The omega fallback replays an exact refutation immediately.
    If exact search gives up on a falsity goal or on a negative branch
    deciding a top-level integer comparison or equality, the generated
    integer driver tries the full set of constraints. Its refutation must
    pass the generated structural checker and kernel replay.
    Where the omega test
    finds that the facts have an integer solution, that is the reason given;
    where it refuses for any other reason, the refusal gives
    {!arithmetic_tactic}'s reason and then the omega test's, where they differ.
    Cancellation and exhausted budgets escape unchanged from either method as
    {!Search_control.Cancelled} and {!Search_control.Resource_limit}; they are
    not ordinary proof failures and cannot select an alternative. *)
