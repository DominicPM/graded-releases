(** Source arithmetic anchored to the fixed initial natural constructors. *)
type evidence = {fact : Ident.t; theorem : Kernel.thm; origin : Source.range option}
type t
val make : ?control:Search_control.t -> ?evaluation:evidence -> Kernel.signature -> evidence -> t
(** The model a certificate proves. An [evaluation] law, of finite addition
    evaluation, must be a closed theorem whose premise applies the
    certificate's predicate to three variables, so that it holds of every
    model; its conclusion is checked by the proofs that use it. *)

val validate : ?control:Search_control.t -> Kernel.signature -> t -> unit
val admit : ?control:Search_control.t -> bound:World.t -> Kernel.signature -> t -> unit
val addition : t -> Kernel.term
val powers_of_two : t -> Kernel.term
val remainder : t -> Kernel.term
val certificate : t -> evidence
val definition : t -> Kernel.thm
val laws : t -> Kernel.thm
val evaluation : t -> evidence option
val same : t -> t -> bool
val map_origins : (Source.range -> Source.range) -> t -> t

val statement : addition:Kernel.term -> powers_of_two:Kernel.term -> remainder:Kernel.term -> Kernel.term
(** Addition zero/successor, powers zero/doubling, and residue
    zero/reset/successor. Only the initial Nat constructors and logical
    connectives fix their meaning; predicate names confer no authority. *)

val representation : t -> width:Kernel.term -> encode:Kernel.term -> decode:Kernel.term -> Kernel.term
(** Positive width, a constructor-anchored finite range, residue roundtrip and
    decode/encode inverse. This establishes source semantics, not native code. *)

val expand : ?control:Search_control.t -> ?fixed:Kernel.term list -> Kernel.signature -> Kernel.thm -> Kernel.thm * Kernel.thm
(** Retain the actual typed definition and reconstruct its instantiated body
    using kernel equality and beta inferences. A name is only a lookup key.
    The theorem has no hypotheses, and its variable context is drawn from
    [fixed], empty by default: a family's class dictionaries are its only
    permitted free variables. *)

val beta_normalise : control:Search_control.t -> Kernel.term -> Kernel.thm
(** Proof-producing normalization under the same request budget/cancellation
    observer, with the ordinary conversion traversal depth bound. *)
