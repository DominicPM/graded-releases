(** Recomputable caches owned by a worker domain. Clearing them never changes
    logical state or invalidates an object returned to a caller. *)

val register : (unit -> unit) -> unit
(** Register a module-level callback clearing only the calling domain's cache.
    Callbacks must retain no request or session state. *)

val clear : unit -> unit
(** Drop recomputable caches on the calling domain at an idle boundary. *)
