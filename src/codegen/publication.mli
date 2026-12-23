(** Transactional publication of explicitly unverified native candidates. *)
type t = private {path : string; storage : string; manifest : Graded_wire.Json.t}
val publish_external : ?control:Graded.Search_control.t -> output:string ->
  targets:(string * Generation.t) list ->
  validate:(directory:string -> (Graded_wire.Json.t, Problem.t list) result) ->
  unit -> (t, Problem.t list) result
(** Stage complete successful targets in a new private sibling directory,
    validate there, compare every final file byte-for-byte with its candidate,
    and publish an atomic no-overwrite symlink at [output]. The symlink points
    to the retained sibling generation directory, named
    [.graded-generation-RANDOM], which is the published output itself:
    copying, moving or deleting [output] with a tool that follows or keeps the
    link does not copy, move or delete it. Existing paths, including
    dangling links, are never replaced. Failed validation, cancellation and
    the signals SIGINT, SIGTERM and SIGHUP, which nobody else handles, remove
    the private stage. SIGKILL cannot be caught, so the next publication beside
    the output removes any stage of this user's, named
    [.graded-generation-pending-PID-RANDOM], whose process no longer runs.
    The staged files and directories, and the directory holding the link, are
    synchronised to storage before and after publication. Native build
    products are not published.

    The manifest labels the mode [external-contract], records BLAKE2b-256
    digests, actual source-proof status, external assumptions and validation
    metadata, and always says [certified = false]. A digest is not byte proof.
    No checked-publication authority is supplied by this API. *)
