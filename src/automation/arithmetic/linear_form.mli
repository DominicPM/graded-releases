(** Linear forms over integer unknowns, and the constraints they state.

    The searches behind [arith] and [omega] ({!Fourier_motzkin},
    {!Omega_search}) work on these and nothing else: a form is
    [Σ aᵥ ⋅ v + c] with integer coefficients of any size, and a constraint
    says that a form is nonnegative, or positive when strict.  One sign
    convention serves both searches, [form ≥ 0], so that a constraint is
    false exactly when its form is a negative constant (or, strict, a
    constant that is not positive), and dividing a constraint by a common
    divisor of its coefficients rounds its constant down.

    Nothing here knows of terms or theorems: the caller numbers the unknowns
    it reads, and replays what a search derives through the kernel. *)

module Z = Big_integer

(** The unknowns, numbered by the caller from zero.  The type is private so
    that an unknown is never confused with a coefficient: one is made only
    by {!Variable.of_int}. *)
module Variable : sig
  type t = private int

  val of_int : int -> t
  (** @raise Invalid_argument on a negative number. *)

  val to_int : t -> int

  val compare : t -> t -> int

  val equal : t -> t -> bool
end

type t = private { terms : (Variable.t * Z.t) list; constant : Z.t }
(** [Σ aᵥ ⋅ v + constant]: the terms sorted by variable, each variable once,
    and no coefficient zero.  The type is private so that every form is in
    that normal form, and two equal forms are structurally equal. *)

val make : (Variable.t * Z.t) list -> Z.t -> t
(** The form of any terms, sorted, those of one variable added together,
    and zero coefficients dropped. *)

val constant : Z.t -> t
(** A form with no variables. *)

val zero : t

val is_constant : t -> bool
(** Whether a form has no variables. *)

val coefficient : Variable.t -> t -> Z.t
(** The coefficient of a variable, zero where it does not occur. *)

val add : t -> t -> t
(** Merge the two normalized term lists, polling the current work budget at
    every visited node. The merge uses constant call-stack space and shares
    unchanged term pairs and the untouched final suffix. *)

val scale : Z.t -> t -> t
(** A multiple of a form; the zero multiple is {!zero}. *)

val negate : t -> t

val without : Variable.t -> t -> t
(** The form with a variable's term removed. *)

val content : t -> Z.t
(** The greatest common divisor of the variables' coefficients, positive;
    zero for a constant form. *)

val divide : Z.t -> t -> t
(** [divide g f] for a positive [g] that divides every coefficient of [f]:
    the coefficients divided, and the constant [⌊constant / g⌋], so that
    over the integers [f ≥ 0] gives [divide g f ≥ 0].
    @raise Invalid_argument when [g] is not positive or does not divide a
    coefficient. *)

val equal : t -> t -> bool

val compare : t -> t -> int
(** A total order, for determinism. *)

val hash_terms : (Variable.t * Z.t) list -> int
(** A hash of every term, whatever the length and size of the coefficients:
    the forms an elimination derives share long prefixes, which a hash of a
    bounded part cannot tell apart. *)

val hash : t -> int

module Terms : Hashtbl.S with type key = (Variable.t * Z.t) list
(** Tables keyed by the variable part of a form, hashed by {!hash_terms}. *)

(** {1 Constraints} *)

type constraint_ = { form : t; strict : bool }
(** [form ≥ 0], or [form > 0] when strict. *)

val false_constant : constraint_ -> bool
(** Whether a constraint is a constant one that is false: a negative
    constant, or a strict one that is not positive. *)

val trivial : constraint_ -> bool
(** Whether a constraint is a constant one that is true. *)

val size : constraint_ array -> int
(** How much there is to read in the constraints: one for each constraint and
    term, and each coefficient's and constant's bits. *)

val stronger : constraint_ -> constraint_ -> bool
(** [stronger c d] for two constraints with the same variable part: whether
    [c] implies [d], its constant no larger, and strict where they are
    equal and [d] is. *)

val to_string : constraint_ -> string
(** [3·x0 - 2·x4 + 7 ≥ 0], for messages and tests. *)
