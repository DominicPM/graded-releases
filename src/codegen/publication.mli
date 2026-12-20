(** Transactional publication of explicitly unverified native candidates. *)
type t = private {path : string; storage : string; manifest : Graded_wire.Json.t}
val publish_external : ?control:Graded.Search_control.t -> output:string ->
  targets:(string * Generation.t) list ->
  validate:(directory:string -> (Graded_wire.Json.t, Problem.t list) result) ->
  unit -> (t, Problem.t list) result
(** Stage complete successful targets in a new private sibling directory,
    validate there, compare every final file byte-for-byte with its candidate,
    and publish an atomic no-overwrite symlink at [output]. The symlink points
    to the retained sibling generation directory. Existing paths, including
    dangling links, are never replaced. Failed validation/cancellation removes
    the private stage. Native build products are not published.

    The manifest labels the mode [external-contract], records BLAKE2b-256
    digests, actual source-proof status, external assumptions and validation
    metadata, and always says [certified = false]. A digest is not byte proof.
    No checked-publication authority is supplied by this API. *)
