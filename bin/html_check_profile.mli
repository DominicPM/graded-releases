(** Optional diagnostics for the ordinary HTML checking process. The observer
    retains scalar timings and names, never checked documents or verifier
    sessions. Workers do not write the profile. *)

type t

val start : root:string -> theories:Graded.Theory_name.t list -> source_fingerprint:(unit -> string) ->
  jobs:int -> proof_cache:string option -> image_mode:string -> t option
(** Open the new private JSON Lines file in [GRADED_HTML_THEORY_PROFILE], if
    set. An unavailable file is reported and leaves profiling disabled. *)

val activity : t -> Graded.Theory_loader.activity -> unit
(** Stamp the loader's observable boundaries. Worker callbacks never do I/O. *)

val steps : t -> int -> unit
(** Record the coordinator's step count for its next publication event. *)

val verifier : t -> Graded.Theory_loader.verifier -> Graded.Theory_loader.verifier
(** Time the verifier's normal callbacks and count successful obligations
    without changing what the checker sees. *)

val presentation : t -> Graded.Theory_name.t -> (unit -> unit) -> unit
(** Time the existing presentation consumer, including an unwind. *)

val tick : t -> unit
(** Flush completed events and sample the GC counters on the heartbeat domain.
    The sample observes completed collections, not their exact duration. *)

val imports : t -> Graded.Theory_name.t -> Graded.Theory_name.t list -> unit
(** Record the canonical direct imports of a passing theory on the coordinator. *)

val run : t -> (unit -> ((Graded.Theory_name.t * Graded.Theory_loader.status) list, Graded.Diagnostic.t) result) ->
  ((Graded.Theory_name.t * Graded.Theory_loader.status) list, Graded.Diagnostic.t) result
(** Take boundary samples and close the report after checking has returned or
    unwound and its heartbeat has stopped. Preserve the original result. *)
