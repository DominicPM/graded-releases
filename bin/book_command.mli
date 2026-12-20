(** Publish an ordinary Markdown book with Graded's documentation engine. *)

val synopsis : string
val run : unit -> int
(** Parse book options, render and validate a staged site, and publish it.
    Does not initialise a theory workspace or check source examples. *)
