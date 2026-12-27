type entry = {
  name : Ident.t;
  parameters : Definition_spec.variable list;
  pattern : Match_spec.pattern;
  range : Source.range;
}
(** Immutable, declaration-site resolved pattern abbreviations. *)

type t

val empty : t
val add : Kernel.signature -> entry -> t -> t
(** Add an entry that binds exactly its parameters, captures no other
    variable and belongs to the signature, refusing any other, or a
    different entry of the same name, with {!Refusal.Refused}. *)

val find : string -> t -> entry option
val mem : string -> t -> bool
val bindings : t -> (string * entry) list

val equal : entry -> entry -> bool
(** Whether two entries bind the same parameters to the same pattern, terms
    compared up to alpha-equivalence. *)

val merge : t list -> t
(** Join tables, raising {!Context_merge.Conflict} where two give one name
    different patterns. *)

val difference : t -> t -> t
val map_origins : (Source.range -> Source.range) -> t -> t
