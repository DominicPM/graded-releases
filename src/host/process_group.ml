(** Spawn a program in its own process group without forking an OCaml domain. *)
external spawn : string -> string array -> Unix.file_descr -> Unix.file_descr -> Unix.file_descr -> int
  = "graded_spawn_process_group"

let kill pid = Unix.kill (-pid) Sys.sigkill

external exited : int -> bool = "graded_process_exited"

external processor_time : int -> float = "graded_process_group_processor_time"
