(** Which build an executable belongs to. *)

val digest : string
(** The hexadecimal digest of the OCaml sources of the libraries and
    executables this build was made from: equal for every executable of one
    build, and different once any of those sources changes. *)
