(** Retained per-theory timings of one submitted ordinary closure check. *)

type t

val create : unit -> t

val reservation : t -> int
(** The upper-bound charge for the collector alongside the job handle. *)

val record : t -> Graded.Theory_loader.profile_event -> unit
(** Receive an event from the caller or from a checking domain. *)

val page : t -> running:bool -> offset:int -> limit:int -> Graded_wire.Json.t
(** Copy a page in canonical closure order. Closed profiles retain rows for
    failed and blocked theories. A stopped load may have incomplete rows. *)
