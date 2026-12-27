(** What the handles of research objects ({!Research_handles}) know of one
    attempt of a bounded operation, which the scheduler
    ({!Research_scheduler}) runs: an identity that groups the handles the
    attempt creates, and whether it has been abandoned, so that what it still
    produces is discarded. The scheduler makes an attempt, installs it on the
    domain that runs it, and abandons it; neither module depends on the
    other. *)

type t
(** One attempt. *)

val create : unit -> t
(** A new attempt, not abandoned, whose identity no earlier one has. *)

val identity : t -> int
(** A number distinguishing the attempt from every other. *)

val abandoned : t -> bool
(** Whether the attempt has been abandoned. *)

val abandon : t -> bool
(** Abandon the attempt, answering whether this call did so: [false] if it
    already was. *)

val current : unit -> t option
(** The attempt running on the calling domain. *)

val set_current : t option -> unit
(** Set the attempt running on the calling domain. *)
