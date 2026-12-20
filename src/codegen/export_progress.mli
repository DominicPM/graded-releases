(** Human-readable progress of an export, written as it happens.

    Every line opens with the seconds since the reporter was created. A phase
    line says what the export does next and why; a symbol line names the
    symbol, its new state and, while planning, the dependency path that
    required it. A symbol's line also gives the seconds since that symbol's
    previous transition, which is what the transition cost, since a stage
    works on one symbol at a time on any one domain; a step slower than
    {!slow_seconds} is marked [SLOW], so the costly symbols of a long export
    stand out. *)

type t

val slow_seconds : float
(** The duration from which one symbol's step is marked as slow. *)

val create : ?channel:out_channel -> unit -> t
(** A reporter writing to [channel], by default standard error, whose clock
    starts now. Its methods may be called from any domain. *)

val phase : t -> string -> unit
(** Announce the next phase of the export, such as loading or lowering. *)

val note : t -> string -> unit
(** Report a fact about the export that belongs to no symbol. *)

val plan : t -> Plan.event -> unit
(** A planning transition: discovered, selected, admitted, failed or blocked,
    with the dependency path from a root and the selected implementation. *)

val functional : t -> Functional_program.event -> unit
(** A transition while recovering the functional program, including each
    leaf proof and case recovery of a definition's equations. *)

val native : t -> Functional_native.event -> unit
(** A transition while lowering to the native target. *)

val generation : t -> Generation.event -> unit
(** A root's state in the generated program. *)

val diagnostics : t -> Problem.t list -> unit
(** The problems that ended generation. *)

val summary : t -> unit
(** The declarations whose symbols cost most, summed over their type
    instances, costliest first, and the total time. *)
