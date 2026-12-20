(** The distinctness of a datatype's constructors, proved from an index
    into the numbers rather than stated in advance.

    A datatype of [k] constructors has [k (k − 1)] distinctness rules,
    [⊢ ∀xs ys'. (C_i xs = C_j ys') = ⊥]. Each follows from the indices
    [⊢ ∀xs. index (C_i xs) = i]: the two numbers are computed to successor
    form by the basis's laws, and differ in [min i j] steps of successor
    injectivity, so none needs proving until something asks: the
    simplifier proves the one an equation of two constructions needs, by
    {!differ} at the constructors {!constructed} finds, and a reader that
    wants the whole list proves it ({!all}). An enumeration's
    index is its representation; any other datatype's is its eliminator
    applied to the constant functions of the numbers. Every rule is proved
    in the kernel; nothing here is trusted. The basis is plain data, so two
    datatypes compare as their theorems do. *)

open Kernel

type t = private {
  index : term;  (** [index : T → ℕ]. *)
  constructors : term list;  (** The constructors, in declared order. *)
  values : thm list;
      (** [⊢ ∀xs. index (C_i xs) = i], one for each constructor, quantified
          over its arguments in order. The number [i] is a closed term that
          {!successor_form} computes by [laws]: an enumeration's binary
          numeral, or a successor form itself. *)
  laws : thm list;
      (** The equations computing the numbers to successor form: an
          enumeration's numeral equations and the instance unfoldings and
          equations they reach, and none for numbers already in that form. *)
  zero_not_suc : thm;  (** [⊢ ∀n. (Zero = Suc n) = ⊥]. *)
  suc_inj : thm;  (** [⊢ ∀m n. Suc m = Suc n ⇒ m = n]. *)
}

val make : index:term -> constructors:term list -> values:thm list -> laws:thm list -> zero_not_suc:thm -> suc_inj:thm -> t
(** The basis of a datatype's distinctness. A mismatch between the
    constructors and the values is a bug in the caller, reported with
    [Invalid_argument]. *)

val premises : t -> thm list
(** The theorems every rule is proved from: the values, the laws, then
    [zero_not_suc] and [suc_inj]. A reader that admits a rule only from
    admitted facts admits these instead of the rules. *)

val step_bound : int
(** The most steps, each one reduction or one rewrite by a law, that
    {!successor_form} takes to compute one number: a million. Laws that
    compute numbers by recursion take steps linear in the number computed,
    so the bound admits indices thousands of times beyond the 258
    constructors of the library's largest enumeration, while a law that
    rewrites forever is refused in about a second rather than hanging. *)

val successor_form : laws:(string -> thm list) -> term -> thm
(** [successor_form ~laws n] is [⊢ n = Suc (… (Suc Zero))] for a closed
    natural [n], computed by value: a redex is reduced, the natural
    arguments of an application of a constant [c] are computed first, and
    then the first of [laws c], equations [⊢ ∀xs. c ps = r], whose left side
    matches a prefix of the application rewrites it. A computation that
    reaches a term no law rewrites, naming its head, or that takes more than
    {!step_bound} steps is refused with {!Refusal.Refused}. *)

val computing : thm list -> string -> thm list
(** [computing laws c] is those of [laws] that compute the constant [c],
    [⊢ ∀xs. c ps = r], in the order given: the [laws] of
    {!successor_form}. *)

val differ : t -> int -> int -> thm
(** [differ basis i j] is [⊢ ∀xs ys'. (C_i xs = C_j ys') = ⊥], for [i ≠ j],
    in [min i j] steps, or {!Refusal.Refused} when the basis's laws do not
    compute a number ({!successor_form}). The variables of [C_i] are those of its value, and
    those of [C_j] its value's primed before their numbers, as [x'1] for
    [x1], or after them, renamed apart from the first's where they meet. It
    reads the basis once, when partially applied, and computes each number's
    successor form at most once, when a pair first needs it. *)

val all : t -> thm list
(** Every ordered pair's rule, [i] before [j] and each by its first index
    then its second, as a datatype lists its distinctness. Each
    [⊢ ¬(i = i + d)] is one step from the pair below it on its diagonal,
    so the [k (k − 1)] rules cost as many steps. *)

val constructed : t -> term -> (int * term list) option
(** [constructed basis] reads a construction: a term's constructor, by
    its place among them, and its arguments, if it applies one of them, at
    any instance of its type, to all of its arguments. It reads the basis
    once, when partially applied. *)
