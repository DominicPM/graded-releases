(** Source arithmetic anchored to the fixed initial natural constructors. *)
type evidence = {fact : Ident.t; theorem : Kernel.thm; origin : Source.range option}
type t
(** A checked model of the natural arithmetic that a width needs. *)

val make : ?control:Search_control.t -> ?evaluation:evidence -> Kernel.signature -> evidence -> t
(** The model a certificate proves. An [evaluation] law, of finite addition
    evaluation, must be a closed theorem whose premise applies the
    certificate's predicate to three variables, so that it holds of every
    model; its conclusion is checked by the proofs that use it. *)

val validate : ?control:Search_control.t -> Kernel.signature -> t -> unit
(** Check the model against the signature, refusing it when its stored
    definition or laws differ from those the certificate yields. *)

val admit : ?control:Search_control.t -> bound:World.t -> Kernel.signature -> t -> unit
(** {!validate}, and check that the evidence is proved at a grade within [bound]. *)

val addition : t -> Kernel.term
(** The model's addition predicate. *)

val powers_of_two : t -> Kernel.term
(** The model's predicate of powers of two. *)

val remainder : t -> Kernel.term
(** The model's residue predicate. *)

val certificate : t -> evidence
(** The evidence that proves the model: a closed theorem about its predicates. *)

val definition : t -> Kernel.thm
(** The certificate's definition of its predicate, as the kernel proves it. *)

val laws : t -> Kernel.thm
(** The laws that {!statement} states of the three predicates, derived from
    the certificate by {!expand}. *)

val evaluation : t -> evidence option
(** The optional evaluation law of finite addition. *)

val same : t -> t -> bool
(** Whether two models rest on the same certificate and evaluation evidence. *)

val map_origins : (Source.range -> Source.range) -> t -> t
(** The model with the source ranges of its evidence moved. *)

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
