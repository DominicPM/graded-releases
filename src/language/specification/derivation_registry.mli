(** Registered derivations and the derivations made at each datatype.

    A registration is what a [derivation] declaration leaves once its handler
    has checked it: the handler, the class it derives instances of if any,
    and the checked vocabulary under the roles the handler names. Another
    package reads the vocabulary from here rather than from library names:
    the registered derivation of a class of decidable equality, for
    instance, carries its method, its reflection law and the Boolean
    constants and facts the law is stated with.

    A result records that a derivation was made at a datatype, and the
    instance it declared or the operations it defined, with their
    equations. Both kinds of record are immutable metadata held in
    the environment's snapshot, joined across imports and rechecked against
    the signature that receives them. *)

open Kernel

type bindings = { terms : (string * term) list; facts : (string * thm) list }
(** A vocabulary as the registry stores it: terms and facts by role, in the
    handler's order. A handler's own typed vocabulary encodes to this and
    decodes from a registration. *)

type registration = private {
  name : Ident.t;
  type_class : Ident.t option;
  handler : string;
  terms : (string * term) list;
      (** Checked constants and terms by role, in the handler's order. *)
  facts : (string * thm) list;
      (** Checked facts by role, each closed and without hypotheses. *)
}

val registration : Kernel.signature -> name:Ident.t -> type_class:Ident.t option -> handler:string ->
  terms:(string * term) list -> facts:(string * thm) list -> registration
(** A registration, checked for membership of the signature: every term is
    closed and admitted, and every fact is closed, has no hypotheses and is
    admitted. The roles of the terms are distinct, and so are those of the
    facts; a term and a fact may share a role. *)

val term : registration -> string -> term
(** The term bound to a role, failing legibly when the role is unbound. *)

val fact : registration -> string -> thm
(** The fact bound to a role, failing legibly when the role is unbound. *)

val instance_role : string
(** ["instance"], the term role under which the registration of a [register]
    declaration records its parameters: [λp₁ … pₙ. A], with [A] the
    conjunction of the assumptions of the locale it was made in, or truth
    outside a locale (see {!Registration_handler}). *)

val conditional : parameters:term list -> condition:term -> bool
(** Whether a registration over [parameters] with the [condition] of its
    locale states each fact under the condition, as [∀p₁ … pₙ. A ⇒ c]: it
    does in a locale with parameters or assumptions, and outside a locale,
    whose condition is truth, its facts are as cited. *)

type opened = {
  parameters : term list;  (** The registration's parameters, as variables. *)
  condition : term;  (** The assumptions an instance at [parameters] satisfies. *)
  opened_terms : (string * term) list;  (** Every other term role, at [parameters]. *)
  opened_facts : (string * thm) list;
      (** The facts by role, each closed: [∀p₁ … pₙ. A ⇒ c] where the
          registration is {!conditional}, with [A] the condition. *)
}
(** The registration of a [register] declaration, opened at its own
    parameters. *)

val opened : registration -> opened
(** The registration with its terms applied to its parameters and
    beta-reduced. *)

type result = private {
  derivation : Ident.t;
  datatype : Ident.t;
  instance : Ident.t option;  (** The instance declared, for a class's derivation. *)
  operations : (string * term) list;
      (** The constants an operations derivation defined at the datatype,
          by role, so that a later derivation can state laws about them. *)
  laws : (string * thm) list;
      (** Their equations, by role, each closed and without hypotheses. *)
}

val result : Kernel.signature -> derivation:Ident.t -> datatype:Ident.t -> instance:Ident.t option ->
  operations:(string * term) list -> laws:(string * thm) list -> result
(** A result, its operations and laws checked for membership of the
    signature as a registration's vocabulary is. *)

type state

val empty : state

val register : state -> registration -> state
(** Add a registration. Registering a name again with the same content is
    idempotent; a different registration under one name is a conflict and
    fails. *)

val record : state -> result -> state
(** Add a result. A derivation is made at a datatype once: a second,
    different result for the same pair fails. *)

val find : state -> Ident.t -> registration option
(** The registration under a name, the derivation of a class being
    registered under the class's name. *)

val of_class : state -> Ident.t -> registration option
(** The registered derivation of a class. *)

val made : state -> derivation:Ident.t -> datatype:Ident.t -> result option
(** The result of a derivation at a datatype, if it has been made. *)

val made_by : state -> handler:string -> datatype:Ident.t -> (registration * result) option
(** A derivation made at a datatype by the given handler, with its
    registration, if one has been: how a handler finds the operations an
    earlier derivation defined there. *)

val registrations : state -> registration list
val results : state -> result list

val validate_registration : Kernel.signature -> registration -> unit
(** Check one registration against a signature. *)

val validate_result : Kernel.signature -> result -> unit
(** Check one derivation's result against a signature. *)

val validate : Kernel.signature -> state -> unit
(** Recheck every registration and result against a signature receiving
    it. *)

val merge : state list -> state
(** Join the registries of several imports, rejecting two different
    registrations of one name and two results for one derivation and
    datatype. *)

val difference : state -> state -> state
(** What the first registers beyond the second it was built from. *)

val same_names : state -> state -> bool
(** Whether two states register derivations and results of the same names. *)
