(** Datatypes presented as a target's own Boolean, option, list or tuple.

    A package records a source datatype, the constructor correspondence its
    declaration states and the closed evidence that pins that correspondence:
    the datatype's exhaustion theorem, and for a Boolean the laws of its
    reflection into propositions. A Boolean may also bind its connectives,
    a list its scans by a Boolean test, and an option its alternative, by
    their short-circuit laws, so that a backend may implement them by its own
    short-circuit operators, scans and alternative. Registration selects no target and grants no native authority;
    each backend checks the presentation it is asked for. *)

type presentation = Native_datatype_spec.presentation =
  | Boolean of {falsity : Kernel.term; truth : Kernel.term; reflection : Kernel.term}
  | Option of {none : Kernel.term; some : Kernel.term}
  | List of {nil : Kernel.term; cons : Kernel.term}
  | Tuple of {constructor : Kernel.term}
type target = Native_datatype_spec.target = {backend : string; origin : Source.range option}
type connective = Native_datatype_spec.connective = Conjunction | Disjunction
type scan = Native_datatype_spec.scan = Exists | For_all
type operation = Native_datatype_spec.operation = Connective of connective | Scan of scan | Alternative
(** The declaration's vocabulary, which {!Native_datatype_spec} describes. *)

val kind : presentation -> string
val keyword : operation -> string
(** The declaration keywords of a presentation and an operation, as
    {!Native_datatype_spec} spells them. *)

type law = private {
  operation : operation;
  fact : Ident.t;
  theorem : Kernel.thm;  (** The closed law statement about the bound operation. *)
  definition : Kernel.thm;  (** The law constant's checked definition. *)
  origin : Source.range option;
}

type entry = private {
  name : Ident.t;
  source_type : Kernel.simple_type;
  presentation : presentation;
  evidence : Kernel.thm list;
  laws : law list;
      (** A Boolean's connective laws, a list's scan laws or an option's
          alternative law, in operation order, each at most once. *)
  answers : (Kernel.term * Kernel.term) option;
      (** The false and true values of the Boolean that a list's scans
          answer in, from its Boolean presentation; only a list binding scans
          has them. *)
  targets : target list;
  origin : Source.range option;
}

val constructors : presentation -> Kernel.term list
(** The presented constructors: falsity then truth, none then some, nil then
    cons, or the tuple constructor. *)

val reflection_laws : falsity:Kernel.term -> truth:Kernel.term -> reflection:Kernel.term -> Kernel.term list
(** The statements [reflection truth = ⊤] and [reflection falsity = ⊥]. *)

val free_laws : Kernel.simple_type -> presentation -> Kernel.thm list -> Kernel.thm list
(** [free_laws source_type presentation candidates] chooses from
    [candidates] the presented constructors' freeness at the source type:
    for each ordered pair of distinct constructors, in the order of
    {!constructors}, [⊢ ∀xs ys. (c xs = c' ys) = ⊥], and then, for each
    constructor with fields, [⊢ ∀xs ys. (c xs = c ys) = (x₁ = y₁ ∧ … ∧
    xₙ = yₙ)], each over distinct variables quantified in any order and
    with its equations in any order. Exhaustion alone admits constants that
    cover the type without being its free constructors, which a native
    constructor is. A missing law is refused with {!Refusal.Refused}. *)

val law : ?control:Search_control.t -> Kernel.signature -> operation:operation -> fact:Ident.t ->
  theorem:Kernel.thm -> origin:Source.range option -> law
(** One law fact with its definition evidence: the theorem must be a closed
    application of a law constant with a checked definition. {!make} checks
    the definition against the short-circuit body. Invalid laws raise
    {!Refusal.Refused}. *)

val make : ?control:Search_control.t -> Kernel.signature -> name:Ident.t -> source_type:Kernel.simple_type ->
  presentation:presentation -> evidence:Kernel.thm list -> laws:law list ->
  answers:(Kernel.term * Kernel.term) option -> targets:target list -> origin:Source.range option -> entry
(** Check the constructors' types against [source_type], the evidence, the
    laws and the targets, then build the entry. The evidence is the source
    datatype's exhaustion theorem [⊢ ∀d. ∨_c ∃args. d = c args] over exactly
    the presented constructors, then their freeness as {!free_laws} gives
    it, followed for a Boolean by proofs of {!reflection_laws}. Only a Boolean binds connective laws, each stating
    its connective of one binary operation on the source type, only an
    option binds an alternative law, stating it of one binary operation on
    the source type, and only a list binds scan laws, each stating its scan of type [(α → τ) → σ → τ]
    for the source type [σ] and the type [τ] of [answers], which a list
    binding scans gives and no other entry does. A law stated at type
    variables of its own is first renamed to those of the source type, so
    the entry keeps it at the operation type it describes. The law constant's
    definition must be exactly the short-circuit body rebuilt from the
    presented constructors and truth values, so a name only locates a fact.
    Every term and theorem must be closed and admitted by the signature, and
    the targets must name distinct backends. Invalid packages raise
    {!Refusal.Refused}. *)

val validate : ?control:Search_control.t -> Kernel.signature -> entry -> unit
val admit : ?control:Search_control.t -> bound:World.t -> Kernel.signature -> entry -> unit
(** Recheck an entry as {!make} does; [admit] also bounds every theorem's grade
    by the request. An invalid entry raises
    {!Refusal.Refused}. *)

val find : entry -> operation -> Kernel.term option
(** The operation its law binds, if the entry binds one. *)

val target : entry -> backend:string -> target option
(** The entry's declaration for a backend, if any. *)

val at : entry -> Kernel.simple_type -> presentation option
(** The presentation at an instance of the source type, its constructors
    instantiated there, or [None] when the type is not an instance. *)

val map_origins : ?control:Search_control.t -> (Source.range -> Source.range) -> entry -> entry
(** Relocate source locations only. *)

val pack : entry -> Target_mapping_package.t
val project : Target_mapping_package.t -> entry option
(** One nominal provider in the general catalogue. Consumers revalidate against
    their current signature and world and check the actual datatype. *)

val is_boolean : presentation -> bool
val is_option_of : none:Kernel.term -> some:Kernel.term -> presentation -> bool
(** Whether a presentation is the option with exactly these constructors. *)

val is_boolean_with : truth:Kernel.term -> presentation -> bool
(** Whether a presentation is the Boolean with exactly this truth value. *)

val is_tuple_of : constructor:Kernel.term -> presentation -> bool
(** Whether a presentation is the tuple with exactly this constructor. *)
