(** Transparent, declaration-site type abbreviations. Stored bodies contain
    only kernel constructors and the explicitly bound type parameters.
    Expanding an alias substitutes its arguments into that body: it declares
    no kernel type constructor and adds no axiom or foundational requirement. *)
type entry = {
  name : Ident.t;
  parameters : string list;
  body : Kernel.simple_type;
  range : Source.range;
}

type t
val empty : t
val find : string -> t -> entry option
val mem : string -> t -> bool
val bindings : t -> (string * entry) list
val validate : Kernel.signature -> entry -> unit
(** Check distinct formal parameters, that every body variable is declared,
    nominal membership of the body in the signature, and absence of a kernel
    type constructor with the alias's name. An invalid entry is refused with
    {!Refusal.Refused}. *)

val add : Kernel.signature -> entry -> t -> t
(** Validate and add the entry. An existing name must have an equivalent body
    after renaming its formal parameters; a conflict is refused with
    {!Refusal.Refused}. *)

val instantiate : entry -> Kernel.simple_type list -> Kernel.simple_type
(** Substitute arguments in formal-parameter order. The argument count must
    match exactly, including parameters unused in the body; otherwise it is
    refused with {!Refusal.Refused}. Callers validate entries before exposing
    them. *)

val merge : t list -> t
(** Join already validated tables, requiring equivalent bodies at shared names
    as {!add} does, or raising {!Context_merge.Conflict}. This does not
    revalidate entries against a new signature. *)

val map_origins : (Source.range -> Source.range) -> t -> t
val visible : Namespace.t -> entry -> bool
val printable : Namespace.t -> t -> entry list
(** Nearest namespace, then most specific expansion, then canonical name.
    Parameter-only bodies and bodies omitting parameters cannot be inverted. *)

val specificity : entry -> int
(** Constructor nodes and repeated parameters in the fully expanded body. *)

val match_arguments : split:('a -> (string * 'a list) option) -> equal:('a -> 'a -> bool) -> entry -> 'a -> 'a list option
(** Invert a checked body against a type or an inference pretype. Every formal
    parameter must be recovered, and repeated occurrences must agree under
    [equal]; otherwise return [None]. *)
