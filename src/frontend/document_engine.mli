(** Editor-neutral document versions and checked-result publication. Checking
    runs on immutable jobs; only a still-current result can be installed. *)
type failure = { diagnostic : Diagnostic.t; prefix : Theory_document.prefix option }

type status =
  | Pending
  | Checking
  | Checked of Theory_loader.entry
  | Failed of failure

val status_entry : status -> Theory_loader.entry option
(** The checked result of a status, if it is [Checked]. *)

val status_failure : status -> failure option
(** The failure of a status, if it is [Failed]. *)

type document = private {
  name : Theory_name.t;
  source : Source.t;
  (** The text checked, and the source every checked result and diagnostic of
      the document locates its positions in: its [buffer], or a source of the
      same URI and text, such as the file on disk, that other loads read too,
      so that they share its check. *)
  buffer : Source.t;  (** The editor's text, whose version identifies the document to the editor. *)
  status : status;
}

type limits = { max_documents : int; max_document_bytes : int; max_changes : int }

val default_limits : limits

type t

val create : ?authority:Theory_loader.authority -> ?limits:limits -> Theory.t -> t
(** The built-in base is immutable and cannot be replaced by an editor buffer. *)

val documents : t -> document list

val find : t -> Theory_name.t -> document option

val update : t -> name:Theory_name.t -> ?basis:Source.t -> Source.t -> t
(** Open or replace a buffer. An existing buffer requires the same URI and a
    strictly increasing version. A URI cannot designate two open theories.
    Invalidate that theory's results and results depending on it. [basis],
    which must have the buffer's URI and text, is checked in its place
    (default: the buffer itself). *)

val share : t -> name:Theory_name.t -> Source.t -> t
(** Check this source, which must have the open document's URI and buffer
    text, in place of its current checked source, invalidating the document
    and its dependants unless it is that source already. *)

val change : t -> name:Theory_name.t -> version:int -> Source.change list -> t
(** Apply sequential UTF-16 edits to the buffer atomically, with the
    configured size limits. The new buffer is its own checked source. *)

val close : t -> Theory_name.t -> t
(** Drop an overlay and invalidate its dependants before disk sources resume. *)

val invalidate : t -> Theory_name.t -> t
(** Notify a disk dependency change, including dependencies without a buffer.
    File watchers must call this before accepting results from running jobs. *)

type job

val start : t -> Theory_name.t -> t * job
(** Capture the open documents' checked sources, their revisions and, without
    an authority, the import cache; nothing else of the engine state. A new
    job supersedes an older job for this document, even when their source
    versions are equal. *)

type outcome

val run : ?jobs:int -> ?control:Search_control.t -> ?backend:Theory_document.backend ->
  ?on_progress:(Theory_document.progress -> unit) -> ?on_activity:(Theory_loader.activity -> unit) ->
  ?demand:Theory_scheduler.demand -> job -> read:(Theory_name.t -> (Source.t, string) result) -> outcome
(** Check using captured buffers before the supplied disk resolver. May run
    outside the editor thread. Expected diagnostics and cancellation become
    outcomes; unexpected implementation exceptions propagate. Every read
    dependency is recorded, including dependencies discovered during checking.
    [on_progress] and [on_activity] observe the load as {!Theory_loader.load}
    describes. The load forks proofs onto the places its theories leave idle
    ({!Theory_loader.load}'s [fork_proofs]), and so its progress reports the
    lemmas running ahead; its outcome is that of an ordered check. The load has [demand] (default: awaited from the start), as
    a speculative check of a document out of view has none until the
    editor shows it. *)

(** What became of an outcome. *)
type finished =
  | Installed  (** The result is the document's status: [Checked] or [Failed]. *)
  | Stale  (** A dependency changed while the job ran; the document is [Pending] again. *)
  | Cancelled  (** The check was cancelled; the document is [Pending] again. *)
  | Superseded  (** An edit, a newer job or closing replaced the job; nothing changed. *)

val finish : t -> outcome -> t * finished
(** Install an outcome only if its job is current and none of its actual
    dependencies has changed since capture. With an authority, which keeps
    the warm closure, the outcome's private cache is not kept. Only an
    [Installed] result is
    one to publish. [Failed] may retain individually checked commands for
    queries, but only [Checked] results contain complete, importable theory
    documents. *)
