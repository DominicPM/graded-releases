(** Bounded diagnostics for actual typed declarations, independent of planning. *)
val type_text : Graded.Kernel.simple_type -> string
val name : Graded.Kernel.term -> string
(** The qualified name of a constant, or of the constant of one specialised at
    a closed dictionary prefix. *)

val json : Graded.Kernel.term -> Graded_wire.Json.t
(** A constant by name and actual type. An application also records the count
    and a BLAKE2b-256 digest of its structurally encoded fixed terms. This is
    diagnostic provenance, not evidence authorising their execution. *)
