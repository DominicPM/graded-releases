(** Parsed [derivation], [deriving] and [register] declarations, before any
    checking.

    A [derivation] declaration binds a name to one of the prover's built-in
    derivation schemes, its handler, and supplies the library vocabulary the
    handler needs: constants for named roles and facts about them. Nothing
    here names a library constant; the parser resolves what the source
    writes, and the handler checks each binding by its statement's shape when
    the declaration is read.

    A [deriving] request asks for registered derivations at one datatype.
    It is written either as a clause ending a [data] declaration or as a
    standalone command naming the datatype after [for]; both are read into
    the same record.

    A [register] declaration supplies one of the prover's built-in
    automation handlers with its vocabulary, as a [derivation] supplies a
    deriving handler, but derives nothing at datatypes: the handler checks
    the terms by role and the facts by shape, and an automation reads the
    checked vocabulary from the registry. *)

type binding = { role : string; value : Kernel.term; origin : Source.range option }
(** A role of the handler and the term the declaration supplies for it. *)

type registration = {
  name : Ident.t;
  type_class : Ident.t option;
      (** The class the registration derives instances of, when [name]
          names a class; the derivation of a class is then registered under
          the class's own name. *)
  handler : string;
  bindings : binding list;
  facts : (Ident.t * Source.range option) list;
  origin : Source.range option;
}
(** [derivation name by handler where role = value, … using facts]. *)

type request = {
  derivations : (Ident.t * Source.range option) list;
      (** The derivations asked for, in the order written. *)
  datatype : Ident.t;
  bound : World.t option;
      (** The grade the derived facts may reach, written [(at grade G)];
          intuitionistic when absent. *)
  bindings : binding list;
      (** Existing operations the derivations adopt, each bound to the name
          of the derivation that would otherwise define it. *)
  facts : (Ident.t * Source.range option) list;
      (** The facts an adopted operation is checked against. *)
  clause : bool;
      (** Written as the clause of the datatype's own declaration. *)
  origin : Source.range option;
}
(** [deriving (d₁, …, dₖ) for T where d = term, … using facts], or the
    clause [deriving (d₁, …, dₖ)], which adopts nothing. *)

type vocabulary = {
  handler : string;
  bindings : binding list;
  facts : (Ident.t * Source.range option) list;
  origin : Source.range option;
}
(** [register handler where role = term, … using facts]. *)
