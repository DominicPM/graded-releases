(** The checked-in OCaml solvers of [src/automation/solvers] against what the
    command-line export of their profiles publishes now.

    Each solver [role] is checked in as [role.ml], [role.mli] and
    [role.assumptions]. The last holds the external assumptions that the
    export's manifest records for its OCaml target, one to a line: the
    unchecked boundary that the generated header names as the
    [externalAssumptions] of the manifest or this file, which the export
    would otherwise publish only beside a manifest that is not checked in. *)

(** [assumptions texts] is the checked-in form of a solver's external
    assumptions [texts]: each on its own line, in the export's order. Fails
    if one of them spans lines. *)
val assumptions : string list -> string

(** [compare role files] checks that each [(extension, contents)] of [files]
    is the checked-in [role ^ extension], read relative to [tests]; a
    mismatch names the command that regenerates it, [make regenerate-exports
    EXPORT=role]. With [GRADED_UPDATE_EXPECTED=1] it writes them instead,
    each file replaced whole or not at all, to the directory that
    [GRADED_EXPORT_DIRECTORY] names, if set: the front-end identity digests
    the checked-in solvers, so an export developed that way leaves the next
    build's theory images valid. *)
val compare : string -> (string * string) list -> unit

(** [check role] runs this build's [graded_cli export generate] on
    [src/automation/solvers/profiles/role.toml], with the library's sources
    as its root and the default theory image cache, and {!compare}s its
    OCaml target's [role.ml] and [role.mli], and the [externalAssumptions]
    its manifest records for that target, with the checked-in solver. The
    command's progress and plan go to the test's own output. Fails when the
    command does. *)
val check : string -> unit
