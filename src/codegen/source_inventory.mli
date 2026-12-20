(** Provenance of the immutable source snapshots checked by an actual loader.
    This inventory is descriptive metadata and grants no proof authority. *)
type t

val of_loader : ?control:Graded.Search_control.t -> Graded.Theory_loader.t -> t
(** Capture checked snapshot digests and actual dependency names, including
    implicit prelude edges. Sources are never reopened from their URIs.
    Built-in entries are explicitly distinguished from source snapshots. *)

val contains : t -> Graded.Theory.t -> bool
(** Exact checked theory identity, rather than a same-named context. *)

val digest : t -> string
(** The BLAKE2b-256 digest, in hexadecimal, of every theory's name and the
    digest of its checked snapshot, in name order. It identifies the checked
    sources independently of where they were read from. *)

val json : t -> Graded_wire.Json.t
