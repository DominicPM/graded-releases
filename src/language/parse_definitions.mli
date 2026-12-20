(** Reading classes, instances, quotients, definitions, functions and
    specifications. Internal to {!Parser}. *)

open Kernel
open Parse_session

val read_class : session -> ?lexed:lexed -> ?scope:Namespace.t -> ?on_members:(Parse_types.member list -> unit) -> Source.range -> Type_class_spec.t
(** [class preorder α ⇒ order α where top : α satisfying law: φ],
    with optional context, methods and laws in that order; [where] is
    required. Methods are separated by commas, as a structure's fields
    are, and so are laws.

    A law is written of the class's own operations, which cannot yet be
    constants: the class type they project from is the one these very laws
    carve out. They are bound as variables named by each operation's
    basename — a superclass under its own name — and the package abstracts
    them again once the type exists. A law's other free variables are
    universally quantified, as a rule's are. *)

val read_instance_header : session -> ?scope:Namespace.t -> Source.range -> Parse_types.instance_header
(** Read an instance's header. *)

val read_subtype : session -> ?lexed:lexed -> ?scope:Namespace.t -> Source.range -> Subtype_spec.t
(** Read a subtype declaration. *)

val read_quotient : session -> ?scope:Namespace.t -> Source.range -> Quotient_spec.t
(** [quotient (at grade I) Q α = τ / R via q].  The relation is read at
    type [τ → τ → prop] with nothing bound, so a variable written in it
    stays free for the package to reject by name. *)

type marks = { simp : bool; oracle : bool }
(** The attribute after a definition's name: whether its equations are
    simplification rules, as a [fun]'s are unless written [[simp del]], and
    whether it is an untrusted oracle, as a [def] written [[oracle]] is. *)

val read_definition : session -> ?lexed:lexed -> ?scope:Namespace.t -> ?fixed:term list -> ?termination:bool -> ?partial:bool -> keyword:string -> Source.range -> Definition_spec.t * marks
(** Read a definition that defines one constant, and its marks. *)

val read_cofun : session -> ?lexed:lexed -> ?scope:Namespace.t -> Source.range -> Corec_spec.t
(** Read a corecursive function. *)

val read_match_definition : session -> ?lexed:lexed -> ?scope:Namespace.t -> ?fixed:term list -> ?termination:bool -> ?partial:bool -> Source.range -> Match_spec.t * bool
(** Read a function defined by matching, and whether its equations are simplification rules. *)

val read_function : session -> ?lexed:lexed -> ?scope:Namespace.t -> ?fixed:term list -> ?termination:bool ->
  ?on_members:(Parse_types.member list -> unit) -> Source.range -> Command.t
(** Read a [fun], in whichever form its equations are written. *)

val read_partial_function : session -> ?lexed:lexed -> ?scope:Namespace.t -> ?fixed:term list -> Source.range -> Match_spec.t
(** [partial fun]: the equations of a [fun], read as rich ones, with no
   termination proof and no attribute, since they do not compute. *)

val read_pattern_alias : session -> ?lexed:lexed -> ?scope:Namespace.t -> Source.range -> Pattern_alias.entry
(** Read a pattern alias. *)

val read_specification : session -> ?scope:Namespace.t -> Source.range -> Specification_spec.t
(** Read a [specification]. *)

val read_relation : session -> ?lexed:lexed -> ?scope:Namespace.t -> ?on_members:(Parse_types.member list -> unit) -> Source.range -> Relation_spec.t
(** Explicit parameters stay fixed; other free rule variables are bound
    implicitly within each rule, independently of the other rules. *)
