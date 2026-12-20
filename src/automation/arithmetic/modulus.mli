(** The characteristic of a carrier, as the arithmetic methods find it.

    A carrier where [m • 1 = 0], for a number [m ≥ 2], is the integers
    modulo [m] or a quotient of them: the words of a fixed width are one,
    with [m = 2 ^ width].  [ring] reduces its coefficients there, and
    [evaluate] its values.  Both look for the statement among the same
    facts, by {!statements}, read its count [m] by {!count}, and take the
    smallest modulus among those whose count is a numeral, by {!smallest};
    how [m] is evaluated to a numeral, and how [⊢ C(m) = 0] is proved from
    the statement, is each method's own, by its own numeral arithmetic. *)

open Kernel

type source =
  | Registered  (** a law registered [[algebra]], at this carrier or at one it is an instance of *)
  | Assumed  (** an assumption of the goal *)

val statements :
  Algebra_laws.environment -> Tactics.goal -> scope:(string * simple_type) list -> simple_type -> assumptions:bool ->
  (thm * source) list
(** The statements [m • 1 = 0] that may give the carrier's characteristic:
    the registered laws of that shape within the goal's bound, specialised
    to the carrier, and, with [~assumptions:true], the goal's assumptions of
    that shape, after them.

    [ring] reads the assumptions, as it reads the goal's other equations:
    its answer is a proof of the goal under them, and an assumed [3 • 1 = 0]
    makes [4 = 1] an identity of the goal.  [evaluate] does not: its
    conversions compute the value of a closed term in the theory, and are
    used to rewrite and to decide wherever a closed term occurs, so a value
    resting on an assumption could not be reused beyond its goal, and
    [4 = 1] at the integers is decided false whatever the goal assumes. *)

val count : scale:term -> one:term -> zero:term -> thm -> term option
(** [m] for a statement [⊢ m • 1 = 0] at the given operations, or [None]
    for any other. *)

val smallest : ('a -> Big_natural.t) -> 'a list -> 'a option
(** The candidate of the smallest modulus, the first of those that tie. *)
