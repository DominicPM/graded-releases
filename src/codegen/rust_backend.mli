(** Shared Rust naming, settings and compiler command policy. *)
type settings = {forbid_clones : bool}
(** The Rust target options. [forbid_clones], a Boolean defaulting to false,
    refuses a program that copies an array or a value containing one, where
    otherwise the candidate reports the copy. *)

val defaults : settings
(** The settings of a target giving no options. *)

val settings : (string * Graded_wire.Json.t) list -> (settings, Problem.t list) result
val camel : string -> string
(** A snake-case or other name in upper camel case, as Rust writes a type. *)

val reserved : string list
val policy : Layout.policy
val default_file : string
val documentation_destination : Layout.destination -> Doc_ir.destination
val build : settings -> directory:string -> includes:string list -> edition:string option -> Native.artifact list ->
  (Native.command list, Problem.t list) result
val runtime_directories : sdk:string -> string list
