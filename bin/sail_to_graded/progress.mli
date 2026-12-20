(** Opt-in phase markers on standard error, which help to distinguish Sail
    rewriting from translation on large models. *)

(** Whether {!report} prints (the option [--graded-progress]). *)
val enabled : bool ref

(** [report phase] prints the elapsed time, the allocated OCaml heap size
    in words and [phase] when {!enabled}, without forcing a collection. *)
val report : string -> unit

(** [measure phase action] runs [action] unchanged and, when progress is
    enabled, reports operations taking at least a tenth of a second, including
    failed operations, with the heap size alone. No timing or reporting is performed when disabled. *)
val measure : string -> (unit -> 'a) -> 'a
