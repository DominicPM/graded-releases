(** How long the language server's request loop goes without returning to
    its input, and what held it meanwhile.

    The loop runs in turns: each does a few stages, such as forwarding a
    check's progress, looking after memory or answering the messages read,
    and then waits for input again. A message that arrives during a turn is
    read only when the turn ends, and one read at its start is answered
    only after the stages before it, so a turn that serves input is how
    long a request may have waited. A turn of at least the threshold that
    served input is reported, naming its longest stages and the time
    collections stopped every domain during it
    ({!Graded.Runtime_memory.pauses}). *)

type t

val create : ?now:(unit -> float) -> ?stopped:(unit -> float) -> threshold:float -> report:(string -> unit) -> unit -> t
(** A watch reporting turns of at least [threshold] seconds to [report].
    [now] is its clock, by default the wall clock; [stopped] is the seconds
    collections have stopped the world for since the process began, by
    default {!Graded.Runtime_memory.stopped_seconds}. Tests give both. *)

val stage : t -> ?input:bool -> string -> (unit -> 'a) -> 'a
(** [stage watch name action] runs [action] as the stage [name] of the
    current turn, timing it. [input] says that it answers a message read,
    so that the turn served input. *)

val wait : t -> (unit -> bool) -> unit
(** [wait watch await] ends the current turn, runs [await], which waits
    for input and says whether some was already waiting as the turn ended,
    having arrived during it, and starts the next turn when it returns.
    Waiting input means that the turn served it. A turn that served input
    and lasted at least the threshold is reported. The wait itself belongs
    to no turn. *)

val reported : t -> int
(** The turns reported so far. *)

val longest : t -> float
(** The longest turn that served input, in seconds, reported or not. *)
