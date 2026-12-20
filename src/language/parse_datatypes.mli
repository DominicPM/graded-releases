(** Reading datatypes, codatatypes, structures, derivations and native mappings.
    Internal to {!Parser}. *)

open Parse_session

val read_type_header : ?on_name:(unit -> unit) -> string -> state -> Ident.t * string list
(** Read a type declaration's keyword, name and parameters. [on_name] runs
    between the keyword and the name. *)

val read_type_alias : session -> ?lexed:lexed -> ?scope:Namespace.t -> Source.range -> Type_alias.entry
(** Read a type alias. *)

val read_datatype : session -> ?lexed:lexed -> ?scope:Namespace.t -> ?on_members:(Parse_types.member list -> unit) -> Source.range -> Datatype_spec.t * Ident.t option list list * Derivation_spec.request option
(** Read a datatype, with the selector names of its constructors and any deriving request. *)

val read_register : session -> ?lexed:lexed -> ?scope:Namespace.t -> ?fixed:Kernel.term list ->
  ?registered:(Ident.t -> Ident.t option) -> Source.range -> Derivation_spec.vocabulary
(** [register handler where role = term, … using facts], whose terms may
    mention the [fixed] parameters of an enclosing locale. *)

val read_derivation : session -> ?lexed:lexed -> ?scope:Namespace.t -> ?registered:(Ident.t -> Ident.t option) -> Source.range -> Derivation_spec.registration
(** [derivation name by handler where role = term, … using facts]. The
    name is a class's when it resolves to one, and the derivation then
    declares that class's instances. *)

val read_reflection : session -> ?lexed:lexed -> ?scope:Namespace.t -> ?registered:(Ident.t -> Ident.t option) -> Source.range -> Reflection_spec.t
(** An explicit, braced reflection vocabulary; braces keep source command
    words used as field names inside this one declaration. *)

val read_deriving : session -> ?lexed:lexed -> ?scope:Namespace.t -> ?registered:(Ident.t -> Ident.t option) -> Source.range -> Derivation_spec.request
(** [deriving (at grade G) (d₁, …, dₖ) for T where d = term, … using
    facts], at a datatype or a comprehension type. *)

val field_separator : state -> string -> bool
(** Read the comma between two fields or members, if one stands here; [and] and [|] are refused by name. *)

val read_native_mapping : session -> ?lexed:lexed -> ?scope:Namespace.t -> ?registered:(Ident.t -> Ident.t option) -> Source.range -> Native_mapping_spec.t
(** Read a [native_mapping] declaration. *)

val read_codata : session -> ?lexed:lexed -> ?scope:Namespace.t -> ?on_members:(Parse_types.member list -> unit) -> Source.range -> Codata_spec.t
(** Read a codatatype. *)

val read_codata_view : session -> ?lexed:lexed -> ?scope:Namespace.t -> ?on_members:(Parse_types.member list -> unit) -> Source.range -> Codata_spec.view
(** [codata T α = C₁ … | C₂ …]: codata with constructors, each field a
    type or the codata itself at its declared parameters. *)

val read_structure : session -> ?lexed:lexed -> ?scope:Namespace.t -> ?on_members:(Parse_types.member list -> unit) -> Source.range -> Datatype_spec.t * Ident.t option list list * Derivation_spec.request option
(** [structure point α = x : α, y : α], a record: the datatype of one
    constructor whose fields are all named, [mk_point] unless a name for
    it is written after [=], as in [structure interval α = Interval left :
    α, right : α], and ending in a [deriving] clause if it has one. The
    structure's own name is never put in scope, so a field mentioning it
    is an unknown type constructor: a structure cannot be recursive, and
    says so in the ordinary way. *)
