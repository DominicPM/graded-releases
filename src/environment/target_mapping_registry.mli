(** Immutable named source packages. Selection and typed subject conflicts are
    handled later by the single target-mapping selection facility. *)
type t
val empty : t
val entries : t -> Target_mapping_package.t list
val find : t -> Ident.t -> Target_mapping_package.t option
val register : ?control:Search_control.t -> t -> Target_mapping_package.t -> t
val merge : ?control:Search_control.t -> t list -> t
val difference : t -> t -> t
val map_origins : ?control:Search_control.t -> (Source.range -> Source.range) -> t -> t

val same_names : t -> t -> bool
(** Whether two registries hold packages of the same names. *)
