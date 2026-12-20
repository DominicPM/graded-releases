(** The identity of the front end a build contains. *)

val digest : string
(** The hexadecimal digest of the OCaml sources that decide what a theory's
    text elaborates to and how a checked theory is recorded, with their paths:
    equal for builds of the same front end, and different once any of those
    sources changes. *)
