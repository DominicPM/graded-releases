(** Immutable, namespace-resolved names for checked terms. Expansion is purely
    syntactic: aliases neither declare constants nor establish equations. *)
type t

val empty : t
val add : Kernel.signature -> Ident.t -> Kernel.term -> t -> t
(** Validate signature membership; refuse a conflicting existing binding with
    {!Refusal.Refused}. Free variables denote captured parameters and retain
    their types on expansion. *)

val find : string -> t -> Kernel.term option
val mem : string -> t -> bool
val bindings : t -> (string * Kernel.term) list
val merge : t list -> t
(** Join equal bindings and reject conflicts with {!Context_merge.Conflict},
    independently of import order. *)

val difference : t -> t -> t
(** The bindings of the first table whose names the second does not bind. *)
