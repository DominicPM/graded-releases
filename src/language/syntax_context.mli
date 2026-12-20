(** The declarations, notation, datatype and class metadata visible during a
    parse. A parse cannot mutate this value or publish declarations. *)
type t = {
  signature : Kernel.signature;
  notation : Notation.t;
  datatypes : Datatype_registry.state;
  codata : Codata_registry.state;
  views : Codata_view.state;
      (** The constructor views of codata types, matched like constructors. *)
  classes : Class_registry.state;
  aliases : Term_alias.t;
      (** Captured term names, resolved before constants but after variables. *)
  type_aliases : Type_alias.t;
      (** Transparent type names with explicit, declaration-site parameters. *)
  patterns : Pattern_alias.t;
      (** Typed, hygienic pattern aliases, resolved only in match positions. *)
  type_defaults : Type_default.t;
      (** Defaults declared for constants' type variables, taken where
          elaboration leaves such a variable undetermined. *)
  derivations : Derivation_registry.state;
      (** Registered derivations and the derivations made at datatypes,
          which elaboration reads for the vocabulary they register: a
          literal pattern is tested with the registered decidable
          equality. *)
}

val empty : t
(** The kernel's initial signature with no notation, datatypes, classes or
    aliases. Reading needs at least the logic's notation, which
    {!Logical_syntax.initial} adds. *)

val is_constructor : t -> string -> bool
(** Whether the canonical name is a constructor that patterns take apart: a
    datatype's, or one of a codata view's. *)

val constructor_arity : t -> string -> int
(** The number of fields of a constructor that {!is_constructor} accepts. *)
