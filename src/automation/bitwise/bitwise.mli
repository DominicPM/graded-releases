(** A decision procedure for equations between bitwise expressions, by
    normalisation in the Boolean ring.

    Both sides of an equation are normalised to one canonical polynomial over
    the two-element field: an exclusive disjunction of monomials, each a
    conjunction of distinct {e atoms}, in a fixed order.  An atom is any
    subterm that is not built by [AND], [XOR], [OR] or [NOT] at the goal's own
    dictionaries, or is one of the two constants — a variable, an arithmetic
    subterm, a shift, a function application — and atoms are compared up to
    alpha-equivalence.  The identities that make the form canonical are
    [x AND x = x] and [x XOR x = 0]; disjunction is [x OR y = (x XOR y) XOR
    (x AND y)] and complement [NOT x = x XOR 1], where [0] and [1] are the
    carrier's zero and all-ones constants, so the empty monomial is [1] and
    the empty polynomial [0].  Nothing depends on the width of a word, on
    numerals, or on how the digits of a carrier are represented: [x OR (y AND
    NOT x) = x OR y] is a fact about the four operations alone, at the
    Booleans, at the words of any width and at any type that has the laws.
    Arithmetic is not related to the bitwise operations: [x + y] is an atom.

    Nothing here is trusted, and no theory or class is known by name.  The
    operations are the prelude's, and the laws the method uses are found by
    their {e statements} among the facts the library registers with the
    [[algebra]] attribute and among the goal's assumptions, each specialised
    to the goal type, whether it is a law of a class at that carrier or an
    equation about a type constructor at its variables, as a law about the
    words of every width is had at the words of one width.  The laws needed
    are, with [x], [y] and [z] variables of the carrier:

    - [(x XOR y) XOR z = x XOR (y XOR z)] and [x XOR y = y XOR x];
    - [x XOR c = x] and [x XOR x = c], where the closed constant [c] is the
      zero: the constant of whichever registered law or assumption has the
      shape [x XOR c = x];
    - [(x AND y) AND z = x AND (y AND z)], [x AND y = y AND x] and
      [x AND x = x];
    - [x AND (y XOR z) = (x AND y) XOR (x AND z)];
    - [x AND c = x] with a closed constant [c], the all-ones constant, which
      is optional: without it the empty monomial does not arise, as for the
      naturals, and the constant is found the same way as the zero;
    - [x OR y = (x XOR y) XOR (x AND y)], optional: without it [OR] is an
      atom, as the refusal of a goal that mentions it says;
    - [NOT x = x XOR c] with the all-ones constant [c], optional likewise.

    Commutativity, associativity, the identities and the annihilation of the
    zero by conjunction, the exchange laws and right distributivity are
    derived from those by kernel inferences.  A law the library proves only
    above the goal's bound is not used.  Every normalisation is a kernel
    theorem [⊢ t = p] assembled from instances of the laws, so the finished
    proof is checked like any other and keeps the laws' grade.  A subterm is
    normalised once however often it occurs, and the sum and the product of
    two normal forms merge their sorted monomials as sums and products of
    polynomials do, so the proof is as large as the work of the
    normalisation, which is bounded by the request's search budget and by a
    limit on the number of monomials of a normal form: a disjunction of a
    few dozen variables has exponentially many.

    The equation is first decided by the checked, generated Boolean-ring
    normaliser on a quotation of its two sides, charged to the request as
    the normalisation is: a refusal because the sides differ, or because a
    normal form is too large, comes from that decision alone, with no
    kernel inference. Only an equation it decides to hold is normalised
    again by the kernel inferences above, and the normal form they reach
    must be the one the decision gave; a disagreement, or a decision
    naming an atom the quotation did not make, is a defect, raised as
    {!Internal_error.Violated}. *)

open Kernel

val prove : Algebra_laws.environment -> Tactics.goal -> (thm, string) result
(** [prove env goal] is [⊢ goal.w] for an equation between two terms of a
    carrier that has bitwise conjunction and exclusive disjunction, laws of
    the Boolean ring, and sides that have the same normal form; else the
    reason, whose text begins [bitwise: ].  A refusal because the sides differ
    prints both normal forms in the goal's notation, and names the operations
    that were left as atoms for want of their laws.  This is the entry for a
    driver that composes decision procedures over one goal: it neither
    raises on a refusal nor changes the goal, and an exhausted budget still
    escapes as {!Search_control.Resource_limit}.  A kernel refusal of its
    own inferences is a defect, not a reason another procedure might do
    better, and is raised as a {!Refusal.Refused} of origin
    {!Refusal.Fault}. *)

val bitwise_tactic : Algebra_laws.environment -> Tactics.tactic
(** {!prove} as a tactic, closing the goal or failing with the reason. *)
