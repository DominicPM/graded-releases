(** Deadlines and elapsed times on the monotonic clock.

    The wall clock can jump when the system time is set, so that a deadline
    measured on it may expire at once or never; the monotonic clock only moves
    forward. Every timeout and every measured duration of the host, the
    editor and the executables uses this module. *)

type t
(** An instant by which something must be done, or no limit at all. *)

val after : float -> t
(** [after seconds] is [seconds] from now. A negative or zero duration has
    already expired; an infinite one is {!never}. A [nan] duration is no
    duration at all: it raises [Invalid_argument]. *)

val never : t
(** No limit: it never expires. *)

val expired : t -> bool
(** Whether the deadline has passed. *)

val remaining : t -> float
(** Seconds left until the deadline: zero once it has expired, and
    [infinity] for {!never}. *)

val earlier : t -> t -> t
(** The earlier of two deadlines. *)

type timer
(** A started measurement of elapsed time. *)

val start : unit -> timer
(** Start measuring now. *)

val elapsed : timer -> float
(** Seconds since the timer started. *)
