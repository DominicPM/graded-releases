(** What one research operation may spend: search steps, wall time and trace. *)

val default_steps : int
(** Search steps an operation may use unless it asks otherwise: 1,000,000. *)

val max_steps : int
(** The most search steps one operation may ask for: 10,000,000. *)

val default_seconds : int
(** Wall-time limit unless an operation asks otherwise: 60 seconds. *)

val max_seconds : int
(** The longest wall-time limit a call may ask for: 600 seconds, since a
    client waits on the call for that long. *)

val max_job_seconds : int
(** The longest wall-time limit a submitted job may ask for: 3600 seconds.
    A job is polled rather than awaited, so it may outlast any one call; a
    prepare whose dependants reach most of the library needs this much. *)

type t = {
  steps : int;  (** Search steps for the operation's own proof search. *)
  seconds : int;  (** Wall time for everything it does, theory loading and waiting included. *)
  trace : bool;  (** Whether to record detailed events and a profile. *)
}

val parse : ?job:bool -> Graded_wire.Json.t -> t
(** The [maxSteps], [seconds] and [trace] members of a tool's arguments, each
    defaulted when absent; [~job:true] admits {!max_job_seconds}. Raises
    {!Graded_wire.Json.Schema}, naming the member, for a limit out of range. *)

val properties : Research_schemas.property list
(** The JSON Schema properties of those members, stating defaults and maxima. *)
