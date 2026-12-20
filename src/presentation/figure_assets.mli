(** Validated external diagram files, snapshotted before site replacement. *)

exception Rejected of Graded.Diagnostic.t
(** A figure's asset is missing or escapes the asset directory: the
    diagnostic is at the figure's fence in its documentation, for printing
    with its source. *)

type collector
(** The figures read so far for one publication, which several domains may
    add to at once. *)

val collector : ?asset_root:string -> unit -> collector

val gather : collector -> Graded.Documentation.block list -> unit
(** Validate and snapshot the figures the blocks use, as {!collect_blocks}
    does, within the publication's allowance. Raise {!Rejected} for a
    missing or escaping asset. *)

val collected : collector -> (string * string) list
(** Every figure gathered, as unique site-relative paths and bytes. *)

val collect_blocks : ?asset_root:string -> Graded.Documentation.block list -> (string * string) list
(** Validate and snapshot figures in standalone Markdown or checked-theory
    documentation using the same asset confinement rules. Files are regular,
    read nonblocking and limited to 16 MiB each and 64 MiB in total. *)
