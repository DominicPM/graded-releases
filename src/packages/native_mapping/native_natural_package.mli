(** Natural numbers presented as a target's arbitrary-precision naturals.

    A package binds checked law facts to the operations a backend implements
    natively. Each law is a constant applied to the operation it describes,
    and its actual definition must be the constructor-anchored body rebuilt
    here from the kernel's [Zero] and [Suc]: a name only locates a fact, and
    its meaning comes from the checked statement. The truth value of the
    equality and comparison laws and the division law's pair come from the
    Boolean and tuple presentations of their result types. Registration
    selects no target and grants no native authority; the backend's runtime
    is an external assumption of its profile. *)

type role = Native_natural_spec.role =
  | Addition | Subtraction | Multiplication | Equality | Comparison | Division | Numeral
(** The declaration's vocabulary, which {!Native_natural_spec} describes. *)

type law = private {
  role : role;
  fact : Ident.t;
  theorem : Kernel.thm;  (** The closed law statement, before instance dispatch. *)
  definition : Kernel.thm;  (** The law constant's checked definition. *)
  auxiliary : Kernel.thm list;  (** The Euclidean decomposition's definition, for division. *)
  origin : Source.range option;
}

type target = Native_datatype_package.target = {backend : string; origin : Source.range option}

type entry = private {
  name : Ident.t;
  laws : law list;  (** In role order, each role at most once. *)
  truth : Kernel.term option;  (** The Boolean truth value of the equality and comparison laws' results. *)
  pair : Kernel.term option;  (** The pair constructor of the division law's result. *)
  targets : target list;
  origin : Source.range option;
}

val role_keyword : role -> string
(** The declaration keyword of a role, as {!Native_natural_spec} spells it. *)

val law : ?control:Search_control.t -> Kernel.signature -> role:role -> fact:Ident.t -> theorem:Kernel.thm ->
  origin:Source.range option -> law
(** One law fact with its definition evidence: the theorem must be a closed
    application of a law constant with a checked definition, and division also
    retains its Euclidean decomposition's definition. {!make} checks the
    definitions against the constructor-anchored bodies. Invalid laws raise
    {!Refusal.Refused}. *)

val make : ?control:Search_control.t -> Kernel.signature -> name:Ident.t -> laws:law list ->
  truth:Kernel.term option -> pair:Kernel.term option -> targets:target list -> origin:Source.range option -> entry
(** Check the laws together: one per role, in role order; multiplication,
    comparison, division and numerals stated over the addition the addition
    law binds, and division over the bound multiplication; the equality and
    comparison results Boolean with [truth], and division's result product
    with [pair]. The targets must name distinct backends. Invalid packages
    raise {!Refusal.Refused}. *)

val validate : ?control:Search_control.t -> Kernel.signature -> entry -> unit
val admit : ?control:Search_control.t -> bound:World.t -> Kernel.signature -> entry -> unit
(** Recheck an entry as {!make} does; [admit] also bounds every theorem's grade
    by the request. An invalid entry raises
    {!Refusal.Refused}. *)

val find : entry -> role -> law option
val target : entry -> backend:string -> target option

val pack : entry -> Target_mapping_package.t
val project : Target_mapping_package.t -> entry option
(** One nominal provider in the general catalogue. *)
