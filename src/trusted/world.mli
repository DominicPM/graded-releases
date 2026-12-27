(** The twenty-two named worlds of the paper's Figure 1.

    Below unrestricted choice the worlds form a product of two chains: the
    logical chain [I < Kp < W < D < Sm < C < C+BPI] and the choice chain
    [none < Cc < Dc].  [Ch] is a separate top.  The order is part of the
    trusted grade calculation; the paper justifies each comparison. *)

(** The logical coordinate: intuitionistic, Kreisel--Putnam, weak excluded
    middle, prelinearity, Smetanich, classical, and classical with the
    Boolean prime ideal theorem. *)
type level = I | Kp | W | D | Sm | C | C_bpi

(** The choice coordinate: no restricted choice, countable, or dependent. *)
type choice = Plain | Cc | Dc

(** A named world, as a set of bits on which entailment is inclusion and
    the least upper bound is union.  A point of the rectangle sets, in bits
    2 to 7, as many low bits as its logical coordinate's position in its
    chain, and in bits 0 and 1 as many as its choice coordinate's; [Ch] sets
    bit 8 and every other.  The type is private, so every world is one of
    the twenty-two that {!make}, {!of_index} and the named worlds below
    return. *)
type t = private int

(** All twenty-two worlds, row by row, with [Ch] last: each row is one
    logical coordinate, in the chain's order, with its choice coordinates in
    theirs. The list is a linear extension of {!leq}: where [leq a b] and
    [a] is not [b], [a] comes before [b], so a world's position in the list
    ranks it consistently with entailment, the least first. *)
val all : t list

(** The world at a point of the rectangle below [Ch]. *)
val make : level -> choice -> t

(** The coordinates of a world below [Ch], or [None] for [Ch]. *)
val coordinates : t -> (level * choice) option

(** A world's position in {!all}, from 0 to 21: the stable number by which
    fingerprints and theory images record a grade. *)
val index : t -> int

(** The world at a position in {!all}, or [None] for an integer that is no
    world's position. *)
val of_index : int -> t option

(** Whether two worlds are the same. *)
val equal : t -> t -> bool

(** A total order on worlds, consistent with {!equal}, for sorting and keys:
    [Ch] first, then the others by logical coordinate and then by choice.  It
    is not the entailment order {!leq}. *)
val compare : t -> t -> int

(** Entailment order: every principle of the first world is available in the second. *)
val leq : t -> t -> bool

(** Least upper bound: coordinatewise maximum below [Ch]. *)
val join : t -> t -> t

(** [I], the constructive base. *)
val intuitionistic : t

(** [Kp], adding the Kreisel--Putnam axiom. *)
val kreisel_putnam : t

(** [W], adding weak excluded middle. *)
val weak_excluded_middle : t

(** [D], adding prelinearity. *)
val prelinearity : t

(** [Sm], adding the axiom of Smetanich's logic. *)
val smetanich : t

(** [C], adding excluded middle. *)
val classical : t

(** [I+Cc], the constructive base with countable choice. *)
val countable_choice : t

(** [I+Dc], the constructive base with dependent choice. *)
val dependent_choice : t

(** [C+BPI], classical logic with the Boolean prime ideal theorem. *)
val boolean_prime_ideal : t

(** [Ch], unrestricted relational choice. *)
val choice : t
