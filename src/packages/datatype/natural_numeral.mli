(** The natural numerals a declaration states, as the source spells them.

    The number [k] at [ℕ] is the prelude's literal [0] for zero, [1] for
    one, and its binary [numeral] above, [numeral (Bit1 (Bit0 One))] for
    five: each with the dictionaries of the [zero], [one] and [plus]
    instances at [ℕ] that class resolution finds, so that it is the very
    term a reader's [5] elaborates to and prints as [5]. Nothing here names
    a theory beyond the prelude's vocabulary: the instances are found by
    class and carrier, their meaning through the unfoldings the instance
    registry holds, and the numeral's and the instances' operations through
    their code equations. *)

open Kernel

type t
(** The numerals of [ℕ] in one environment, with the equations that compute
    them to successor form. *)

val resolve : Environment.snapshot -> (t, string) result
(** The numerals a snapshot can state, or why it cannot: the prelude's
    numeral, its digits, or an instance of [zero], [one] or [plus] at [ℕ]
    is missing, or the equations found do not compute a numeral to
    successors. *)

val numeral : t -> int -> term
(** The numeral of a number.  @raise Invalid_argument on a negative one. *)

val laws : t -> thm list
(** The equations that compute every numeral to successor form by
    {!Constructor_distinctness.successor_form}: the numeral's code equations,
    the unfoldings of the instances its dictionaries and those of [0] and
    [1] name, and the code equations of the constants they reach that take
    no dictionary. *)
