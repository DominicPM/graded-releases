(** A single-constructor datatype over a list, presented as a target's own
    growable array.

    The source type wraps a list in its one constructor, as
    [data array α = Array (list α)], so every value is the wrapping of the
    list it views. A package binds checked law facts to the operations a
    backend implements natively. Each law is a constant applied to the
    wrapping constructor and the operation it describes, and its actual
    definition must be the body rebuilt here: there is a list function [g],
    fixed by the constructor-anchored equations of its role on [Nil] and
    [Cons], with which the operation agrees on every wrapped list. A name only
    locates a fact; its meaning comes from the checked statement. Registration
    selects no target and grants no native authority; the backend's
    implementation is an external assumption of its profile. *)

type role = Native_array_spec.role = Index | Length | Update | Push | Make | Fold
(** The declaration's vocabulary, which {!Native_array_spec} describes. *)

type law = private {
  role : role;
  fact : Ident.t;
  theorem : Kernel.thm;  (** The closed law statement. *)
  definition : Kernel.thm;  (** The law constant's checked definition. *)
  origin : Source.range option;
}

type target = Native_datatype_package.target = {backend : string; origin : Source.range option}

type entry = private {
  name : Ident.t;
  source_type : Kernel.simple_type;  (** The wrapping datatype at its declared parameter. *)
  wrap : Kernel.term;  (** Its one constructor, of type [list α → σ]. *)
  evidence : Kernel.thm;  (** The datatype's exhaustion theorem over [wrap]. *)
  nil : Kernel.term;
  cons : Kernel.term;  (** The constructors of the wrapped list type. *)
  none : Kernel.term option;
  some : Kernel.term option;
      (** The option constructors of the index law's result, from its option
          presentation. *)
  laws : law list;  (** In role order, each role at most once. *)
  targets : target list;
  origin : Source.range option;
}

val role_keyword : role -> string
(** The declaration keyword of a role, as {!Native_array_spec} spells it. *)

val law : ?control:Search_control.t -> Kernel.signature -> role:role -> fact:Ident.t -> theorem:Kernel.thm ->
  origin:Source.range option -> law
(** One law fact with its definition evidence: the theorem must be a closed
    application of a law constant with a checked definition. {!make} checks
    the definition against the role's body. Invalid laws raise
    {!Refusal.Refused}. *)

val make : ?control:Search_control.t -> Kernel.signature -> name:Ident.t -> source_type:Kernel.simple_type ->
  wrap:Kernel.term -> evidence:Kernel.thm -> nil:Kernel.term -> cons:Kernel.term -> none:Kernel.term option ->
  some:Kernel.term option -> laws:law list -> targets:target list -> origin:Source.range option -> entry
(** Check the package: [wrap] has type [list α → source_type] for the list
    type of [nil] and [cons]; the evidence is the exhaustion theorem
    [⊢ ∀a. ∃xs. a = wrap xs]; each law is stated over [wrap], once its
    type variables are renamed to those of [wrap], and has its role's
    definition, the index law with [none] and [some]; the laws are
    listed once each in role order, and the targets name distinct backends.
    Invalid packages raise {!Refusal.Refused}. *)

val validate : ?control:Search_control.t -> Kernel.signature -> entry -> unit
val admit : ?control:Search_control.t -> bound:World.t -> Kernel.signature -> entry -> unit
(** Recheck an entry as {!make} does; [admit] also bounds every theorem's grade
    by the request. An invalid entry raises
    {!Refusal.Refused}. *)

val find : entry -> role -> law option
val target : entry -> backend:string -> target option

val operation : law -> Kernel.term
(** The operation a law binds, its last operand, at the law's own instance. *)

val at : entry -> Kernel.simple_type -> (Kernel.term * (role * Kernel.term) list) option
(** The wrapping constructor and the bound operations at an actual instance
    of the source type, or [None] when the type does not instantiate it. *)

val pack : entry -> Target_mapping_package.t
val project : Target_mapping_package.t -> entry option
(** One nominal provider in the general catalogue. *)
