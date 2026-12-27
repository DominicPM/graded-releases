(** The Graded release a build belongs to.

    A release is named by its identifier, such as [2026-12-27]: the date of
    the release in UTC, with a suffix [-N] for the [N]th release of one
    day. The prover and every library of the repository share it. Only the
    commit a release is made from carries the bare identifier; every other
    commit carries a development version, the identifier of the release
    being prepared followed by {!development_suffix}, such as
    [2026-12-27-dev]. So a build with a bare identifier is a build of that
    release, which is what a library's pin of the prover asks for, and a
    development build satisfies no pin. Builds of one version may still
    differ, as development builds do between commits; the prover's build and
    kernel identities tell them apart. *)

val version : string
(** This build's version: a release identifier, or a development version. *)

val development_suffix : string
(** ["-dev"], which ends a development version. *)

val development : string -> string option
(** [development version] is [Some release] when [version] is [release]
    followed by {!development_suffix}, and [None] otherwise. *)
