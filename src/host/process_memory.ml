(** Host memory measurements; see the interface. *)
external physical_bytes : unit -> int = "graded_process_memory_physical" [@@noalloc]
external footprint_bytes : unit -> int = "graded_process_memory_footprint" [@@noalloc]
external peak_footprint_bytes : unit -> int = "graded_process_memory_peak_footprint" [@@noalloc]
external swap_used_bytes : unit -> int = "graded_process_memory_swap_used" [@@noalloc]
external available_bytes : unit -> int = "graded_process_memory_available" [@@noalloc]

let install () =
  Graded.Runtime_memory.install_host ~physical_bytes:(physical_bytes ()) ~footprint:footprint_bytes ~available:available_bytes
