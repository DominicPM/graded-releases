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

(** A named world: a point of the rectangle, or unrestricted choice at the top. *)
type t = Below of level * choice | Ch

(** All twenty-two worlds, row by row, with [Ch] last: each row is one
    logical coordinate, in the chain's order, with its choice coordinates in
    theirs. The list is a linear extension of {!leq}: where [leq a b] and
    [a] is not [b], [a] comes before [b], so a world's position in the list
    ranks it consistently with entailment, the least first. *)
val all : t list

(** Whether two worlds are the same. *)
val equal : t -> t -> bool

(** A total order on worlds, consistent with {!equal}, for sorting and keys:
    [Ch] first, then the others by logical coordinate and then by choice.  It
    is not the entailment order {!leq}. *)
val compare : t -> t -> int

(** Entailment order: every principle of the first world is available in the second. *)
val leq : t -> t -> bool

(** Least upper bound: coordinatewise maximum below [Ch].  It returns an
    argument itself when that argument is the bound, so that worlds recorded
    in syntax stay shared. *)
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
