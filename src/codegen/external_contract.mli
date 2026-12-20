(** Bounded, explicit assumptions for externally supplied native code. *)
type t = {label : string; statement : string; source : Graded.Source.range option}
val problems : t -> string list list -> Problem.t list
(** Check contract text and target identifier paths without interpreting them.
    A label is nonempty and at most 1 KiB, room for a profile's selector of
    a typed instance, and a contract statement nonempty and at most 64 KiB. *)
