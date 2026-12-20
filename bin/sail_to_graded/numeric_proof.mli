(** Sail constraint proofs requested while translating a model. *)

(** Clear results from the preceding model. *)
val reset : unit -> unit

(** Check a goal using Sail, reusing results for the same expanded goal,
    ordered assumptions, and abstract type declarations. *)
val prove : string * int * int * int -> Libsail.Type_check.Env.t ->
  Libsail.Ast.n_constraint -> bool

(** Report cache usage when translation progress is enabled. *)
val report : unit -> unit
