(** Closed decisions of the equality test between literals.

    The equations of a definition by literal patterns compare a literal
    with the literals of the earlier clauses, so an [n]-clause column needs
    about [n²/2] decisions [test l l' = truth] or [test l l' = falsity],
    each between closed literals. They are made from the proposition
    [l = l'], decided first as compute decides it
    ({!Computation.decide_equation}): the test [l == l'] is computed, two
    strings compared by their characters' codes as numerals, and its law
    gives the proposition's value. Where the test does not compute to a
    truth value, the literals are taken apart: two literals with the same
    registered constructor are equal
    exactly when their fields are, by the datatype's injectivity rule, and
    two with different constructors differ, by its distinctness, so a
    string literal, a list of characters, is compared character by
    character. A literal that is not a constructor is decided at its leaf.
    Two applications of one function [h], such as the characters
    [char_of 97] and [char_of 98], are compared by the law of [h]'s
    injectivity that the simpset holds, found by its statement
    [p₁ ⇒ … ⇒ (h x₁ … xₖ = h y₁ … yₖ) = (x₁ = y₁ ∧ … ∧ xₖ = yₖ)]: its
    premises, closed at the literals, are proved by linear arithmetic,
    once a premise's predicate is unfolded by its definition, and the
    arguments are compared in turn. The simplifier would write a numeral
    argument in successors before such a law could apply. Any other
    comparison, such as of two numerals, is decided by linear arithmetic
    or else by the simplifier, which must decide it to [⊤] or [⊥]. The
    proposition's value then fixes the test's by the test's law and the
    cases of its result type. Every decision is
    kept in a cache, so a leaf comparison shared by many literals is made
    once, and nothing is assumed: each is a theorem at the grade of the
    facts it uses, which linear arithmetic and computation choose under the
    intuitionistic bound. A resource limit or cancellation reached while
    deciding propagates. *)

open Kernel

type cache
(** The decisions made so far, for one test. *)

val cache : Syntax_context.t -> Namespace.t -> Computation.environment -> hidden:(term list -> string) ->
  Literal_equality.t -> cache
(** An empty cache for the test, showing a refused comparison under the
    scope, with its notation. Linear arithmetic uses the environment's
    laws, which may be those of the whole ancestry ({!Theory.algebra}'s
    [support]), since the premises of a law are the concern of the theory
    that proved it; a predicate is unfolded by the definitions the
    environment finds; and the simplifier should decide comparisons of
    literals early, as {!Theory.simplifier} does. [hidden] gives the clause
    of a refusal, beginning ["; "], naming the theories that declare what
    the terms reach and no import makes visible, or the empty string, as
    {!Theory.hidden_constants_note} does. *)

val equality : cache -> term -> term -> thm
(** [⊢ (l = l') = ⊤] or [⊢ (l = l') = ⊥] for closed literals [l] and [l'].
    Fails, quoting the comparison, when the simplifier leaves a leaf
    comparison undecided, and without trying it when a premise of a law of
    injectivity reaches something no import makes visible, naming the
    theory that declares it: the simplifier has no rules for what is not
    visible, and would only write the comparison's numerals in
    successors. *)

val decide : cache -> term -> term -> thm
(** [⊢ test l l' = truth] when [l = l'], and [⊢ test l l' = falsity]
    otherwise, for closed literals. *)

val distinct : cache -> term -> term -> thm
(** [¬(v = l) ⊢ test v l = falsity], for any [v]. *)

val restate : (simple_type -> cache option) -> thm -> thm
(** An equation of a definition by literal patterns, [∀xs. g₁ ⇒ … ⇒ e], in
    the form its reader expects. Its premises [test x l = truth] and
    [test x l = falsity] are the guards of the literal tests on the way to
    its clause, at the types [caches] gives a cache. A premise that a
    variable [x] equals a literal fixes it: [x] is replaced by [l]
    throughout and is no longer quantified, so [∀x. test x "sp" = truth ⇒
    f x = 31] becomes [f "sp" = 31]. A premise then between two literals is
    decided and dropped, and one that a value differs from a literal is
    restated as [¬(v = l)]. Other premises are kept, in order. Fails if a
    premise between literals does not hold, which a compiled tree never
    gives. *)

val restate_all : (simple_type -> cache option) -> count:int -> thm -> thm
(** The conjunction of [count] equations, each restated by {!restate}. *)

val procedure_name : string
(** ["literal_equality"], the name of {!procedure} in the simplifier, by
    which a proof may cite it, as in [simp only: literal_equality]. *)

val procedure : (simple_type -> cache option) -> Simp.simpset -> Conversion.conversion
(** A simplification procedure deciding an equation [l = l'] between closed
    literals at a type [caches] gives a cache, by {!equality}: how the
    premises [¬(x = l)] of a default equation are decided at a literal
    argument, before the simplifier writes the literals' numerals in
    successors. Each side must be headed as a literal is, by a constructor
    or by a function with a law of injectivity, so that no other closed
    equation is compared. Any other term, or a comparison {!equality}
    cannot decide, raises {!Simp.Not_applicable}. *)

val test_procedure_name : string
(** ["literal_test"], the name of {!test_procedure} in the simplifier. *)

val test_procedure : (simple_type -> cache option) -> Simp.simpset -> Conversion.conversion
(** A simplification procedure deciding the test [test l l'] between closed
    literals at a type [caches] gives a cache, by {!decide}, to its truth or
    its falsity: how a case by literals, a chain of such tests, is evaluated
    at a literal argument, one decision for each literal before the one it
    matches, instead of by unfolding the test along the literals' structure
    after the simplifier has written their numerals in successors. It is
    tried on terms headed by {!Literal_equality.method_}, each
    side must be headed as a literal is, as for {!procedure}, and any other
    term, or a test {!decide} cannot decide, raises {!Simp.Not_applicable}. *)
