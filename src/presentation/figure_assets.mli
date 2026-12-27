(** Validated external diagram files, snapshotted before site replacement. *)

exception Rejected of Graded.Diagnostic.t
(** A figure's asset is missing, escapes the asset directory or differs
    from another asset root's file at the same path: the diagnostic is at
    the figure's fence in its documentation, for printing with its source. *)

type collector
(** The figures read so far for one publication, which several domains may
    add to at once. *)

val collector : unit -> collector

val gather : ?asset_root:string -> collector -> Graded.Documentation.block list -> unit
(** Validate and snapshot the figures the blocks use, as {!collect_blocks}
    does, within the publication's allowance. Each path is read beneath
    [asset_root/assets/diagrams], the root of the library owning the
    documentation. The collection publishes every figure at its own path,
    whichever root it came from, so a path that another root's
    documentation has already gathered must have the same script and
    preview bytes beneath this root. Raise {!Rejected} for a missing,
    escaping or differing asset, or for a figure without an asset root. *)

val collected : collector -> (string * string) list
(** Every figure gathered, as unique site-relative paths and bytes. *)

val collect_blocks : ?asset_root:string -> Graded.Documentation.block list -> (string * string) list
(** Validate and snapshot figures in standalone Markdown or checked-theory
    documentation using the same asset confinement rules. Files are regular,
    read nonblocking and limited to 16 MiB each and 64 MiB in total. *)
