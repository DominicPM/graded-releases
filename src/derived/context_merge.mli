(** Deterministic joins of persistent context registrations. *)

exception Conflict of string
(** Two contexts give one name different meanings, so no join of them
    exists. The string says where, as ["conflicting imported notation
    diamond"]. The joins below refuse with it and no other exception, as do
    the registry joins built on them that say so, so that a caller can tell
    a conflict between what it joins from a defect. *)

val refuse : string -> string -> 'a
(** [refuse kind detail] raises {!Conflict} for registrations of a [kind],
    such as ["notation"], at what [detail] names, such as ["diamond"]. *)

val union : compare:('a -> 'a -> int) -> 'a list list -> 'a list
(** Canonical set union of every context's registrations, in one pass. The
    comparator must be a total order on registrations. *)

val named : ?conflict:('a -> 'a -> string) -> kind:string -> key:('a -> string) ->
  equal:('a -> 'a -> bool) -> 'a list list -> 'a list
(** Coalesce identical shared registrations of every context; reject
    conflicting meanings at the same name with {!Conflict}, described by
    [conflict] (by default, the name), at the least such name. Results are
    ordered by name; no import shadows another. Each value is looked up once
    by its name, and only the distinct values are sorted, so contexts that
    repeat one another's registrations cost one lookup for each repetition. *)

val named_maps : ?conflict:(string -> 'a -> 'a -> string) -> kind:string -> empty:'map ->
  union:((string -> 'a -> 'a -> 'a option) -> 'map -> 'map -> 'map) ->
  for_all:((string -> 'a -> bool) -> 'map -> bool) -> find_opt:(string -> 'map -> 'a option) ->
  equal:('a -> 'a -> bool) -> 'map list -> 'map
(** {!named} for persistent maps by name, as their [union] joins them: the
    same result, the first map's entry kept for a name several have, and
    the same rejection of the least name at which two disagree, described
    by [conflict] given that name and the two entries. Maps physically
    equal to an earlier one are skipped, and entries physically equal are
    not compared. A map whose entries the join so far already holds,
    physically, adds nothing, and one that holds every entry of the join so
    far replaces it: a join of registries that contain one another is the
    largest of them, itself, sharing its structure rather than copying it,
    and otherwise the unions share what they leave unchanged. *)

val grouped : compare:('a -> 'a -> int) -> (string * 'a list) list list -> (string * 'a list) list
(** {!union} within each group of every context, the groups ordered by
    name. *)

(** {1 Differences}

    What one context registers beyond another it was built from: the
    registrations of the first absent from the second, in the first's order.
    An importer joins the difference back in with the operations above. *)

val difference : compare:('a -> 'a -> int) -> 'a list -> 'a list -> 'a list

val named_difference : key:('a -> string) -> 'a list -> 'a list -> 'a list
(** By name alone: a name both have is the second's. *)

val grouped_difference : compare:('a -> 'a -> int) ->
  (string * 'a list) list -> (string * 'a list) list -> (string * 'a list) list
(** Within each group; a group left empty is dropped. *)
