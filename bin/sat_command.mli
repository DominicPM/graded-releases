(** Run the generated DIMACS program. The native solver checks its answers
    outside the kernel. Only a refutation produces an LRAT file. *)

val synopsis : string
(** Usage for [graded_cli sat]. *)

val run : unit -> int
(** Print the generated status and any model. Return zero on a completed
    run, including a search that exhausts its budget. Return one on an
    input or output error or if the generated LRAT bytes fail replay. *)
