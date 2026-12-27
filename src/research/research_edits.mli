(** Source proposals: preparing exact file edits against the workspace on
    disk, checking them and the theories importing them, and applying them
    under the workspace's commit lock with an idempotency key.

    An edit's lifecycle is a state machine. It is [Prepared] against a base,
    the destination's text it replaces. Applying it checks that its
    dependencies and destination are unchanged, which may move its base to
    the destination's current URI and version when only those changed, and
    then replaces the destination. A move next removes its separately guarded
    source and synchronises that directory, and a deletion only removes its
    file and synchronises its directory; if a step fails, the completed
    filesystem changes are retained and recorded, and the same token resumes
    the remaining step. The edit is [Applied] under the key only once all of
    its changes are durable. A batch member that could not be written is
    [Refused] with the reason; applying the batch again prepares it afresh. *)

type publication =
  | Standalone  (** Applied by its own token. *)
  | Batch_member  (** Applied only through its batch's token. *)

type state =
  | Prepared of { base : Graded.Source.t }
  | Refused of { base : Graded.Source.t; reason : string }
  | Applied of { base : Graded.Source.t; key : string }

type removal =
  | Source_present
  | Source_removed
  | Source_removal_synced

type destination =
  | Destination_pending  (** Not installed. *)
  | Destination_unsynced of Research_commit.staged
      (** Installed from this staged file, whose directories still need
          synchronising. *)
  | Destination_installed  (** Installed, and synchronised if by this edit. *)

type importer_guard = { roots : Graded.Theory_name.t list; importers : string list }
(** The dependant closure checked at preparation. *)

type joined = {
  unjoined : Graded.Theory_name.t list;
      (** The imports whose checked entries were not at hand, left out of the join. *)
  unchecked_references : string list;
      (** The references to declarations, as written with any kind prefix,
          that the documentation could not resolve among the imports joined,
          and that may name declarations of those left out. *)
}
(** How an edited theory that only imports ({!Graded.Theory_syntax.imports_only}),
    such as a directory's owner, was joined rather than checked. *)

type verdict = {
  dependencies : Research_observation.t list;
      (** What the check read on disk that its verdict rests on, by digest
          and stamp, retaining no source: the theories it checked or joined,
          what they import, the prelude and the reserved base. An
          unavailable theory must remain so when applying. A theory read only
          for a diagnostic's suggestion is not among them. *)
  importer_guard : importer_guard option;
      (** The checked batch's importer set, when dependant checking was requested. *)
  complete : bool;  (** Whether the new text checks to its end, so that the theory is importable. *)
  diagnostic : Graded.Diagnostic.t option;  (** The failure the file already had, when not complete. *)
  warnings : Graded.Diagnostic.t list;
      (** The warnings the check reported in the new text, in order, other
          than documentation warnings, which refuse the edit instead: those
          about a statement's grade, for example, which the library's
          validation also reports. None for a deletion. *)
  hints : Graded.Diagnostic.t list;
      (** The file's [notation.available] and [syntax.redundant_parentheses]
          hints, and the [style.advice] the edit introduces
          ({!Graded.Style.advice}), which never refuse it, as its receipt
          reports them. A file that checked slowly has a
          [performance.slow_proof] hint at each declaration at least
          the warning limit of {!Graded.Slow_proof.limits}, and a
          [performance.slow_theory] hint when the theory is slow as a whole,
          listed before the others. *)
  preexisting : Graded.Diagnostic.t list;
      (** Those of [hints] on lines the edit carried over unchanged, by
          {!Research_edit_checks.preexisting_hints}, which a receipt counts
          by code rather than lists unless asked for every hint; none for a
          new file. *)
  slow : Graded_wire.Json.t list;
      (** The compact summary of those hints, {!Research_slow.entries}, which
          the receipt reports as [slow]; empty for a file that checked
          within the limits or measured nothing. *)
  joined : joined option;
      (** Set when the new text only imports, so that the theory was joined
          over the imports at hand, as an importer that only imports is,
          rather than checked by loading every theory it imports. *)
}
(** What checking an edit found, and what that finding rests on. *)

(** What an edit changes. *)
type kind =
  | Theory_file  (** A theory's file, named by its URI. *)
  | Manifest
      (** A library's manifest ({!Library.manifest_file}), changed or created
          with the libraries the batch proposes ({!Library.propose}). *)
  | Relocation
      (** A theory moved with its name and text to the root of the library
          that owns it once the batch's manifests apply: a move whose
          destination's text is its source's own. It is not checked again,
          since its check and its image, keyed by its name, text and
          imports, are unchanged. *)

type edit = {
  kind : kind;
  libraries : Library.t option;
      (** The libraries the batch's manifests make, every member's alike,
          which applying the batch gives the session ({!Library.adopt});
          [None] for a batch changing no manifest. *)
  existed : bool;  (** Whether the destination existed when the edit was prepared. *)
  after : string;  (** The destination's new text. *)
  text_file : (string * string) option;
      (** The file that held [after] and its content digest, when the edit
          named its text by [textFile]; applying refuses the edit once that
          file's content has changed. *)
  move_from : (Graded.Theory_name.t * Graded.Source.t) option;
      (** The existing source removed by a checked move, with its prepared text. *)
  deletes : bool;
      (** Whether the edit deletes its base rather than replacing it. *)
  publication : publication;
  mutable verdict : verdict;
      (** The check the edit is applied on: its preparation's, until an
          application finding it stale rechecks it and adopts the recheck's.
          An application reads every verdict it guards at once. *)
  mutable destination : destination;
      (** How far the edit has installed its destination. *)
  mutable removal : removal;
      (** The durable-removal state of the move source or deleted file. *)
  mutable state : state;
      (** Changed, like the other mutable fields, only by {!Research_apply}, while
          the application holds the workspace's commit lock, and then under the
          environment's [state_lock] mutex. *)
  applications : int Atomic.t;  (** The applications of the edit running or waiting for the lock. *)
}

val base : edit -> Graded.Source.t
(** The text the edit replaces, at its current URI and version. *)

val installed : edit -> bool
(** Whether the edit has installed its destination, synchronised or not. *)

(** {1 Files} *)

type content =
  | Text of string  (** The complete new text. *)
  | Text_file of string
      (** The absolute path of a file holding the complete new text: a
          regular file the server's user owns, beneath the system's temporary
          directory and outside the theory root. It is read when preparing,
          and applying writes the text checked then, refusing it with
          [commit.text_file_changed] if the file no longer holds it. *)
  | Replacements of (string * string) list
      (** [(old, new)] pairs applied in order to the destination's current
          text or, for a move, to its digest-checked source's text; each [old]
          must occur exactly once at that point. A move needs at least one
          pair, since the moved theory's header must name its destination. *)
  | Delete of string
      (** Delete the file, whose content digest must be the one given. *)
  | Relocate
      (** Keep the [moveFrom] source's text: a move that keeps the theory's
          name, from the root of the library owning it now to the root of the
          library owning it once the batch's manifests apply. *)

type move_from = {
  uri : string;
  base_digest : string;
}

type file = {
  uri : string;
  version : int option;  (** The destination's version the edit is made against, if given. *)
  base_digest : string option;  (** The content digest of the text the edit is made against, if given. *)
  move_from : move_from option;
      (** An existing source and its required digest, removed after installing the destination. *)
  content : content;
}

val file_properties : Research_schemas.property list
(** The schema of a file edit's members: [uri], [version], [baseDigest],
    optional [moveFrom], and one of [text], [textFile], [replacements] or
    [delete {baseDigest}]; a deletion takes no other member, and [moveFrom]
    alone, without new text, is a {!Relocate}. *)

val decode_file : Graded_wire.Json.t -> file
(** A file edit from those members of an object. *)

(** {1 Preparing} *)

val unsaved : Research_environment.t -> string list -> string list
(** The URIs among these whose theory has a live editor buffer differing from
    its file, as the language server answers {!Research_buffers.unsaved}. *)

val prepare : ?publication:publication -> ?every_error:bool -> Research_environment.t -> dependants:bool -> file list ->
  edit list * Graded_wire.Json.t list
(** Check every proposed file of a request in one load, together with the
    theories beneath the root that import one, directly or not, when
    [dependants]; returns the prepared edits and the report on each
    importing theory. A failure the edit causes refuses the proposal, within
    the edited text, after it in the same file, or in an importing theory,
    with {!Tool_failure.Failed} [commit.breaks], which names every theory the
    edit breaks after the edited text, each with its diagnostic, and the
    importers blocked beneath a broken one, which were not checked; it is
    located at the first break. A failure the file or an
    importer already had leaves the edit appliable; the file is then not
    importable. A move's new text is its complete text or its replacements
    applied to the source, which is checked against its [moveFrom] digest
    either way. A deleted file is checked against its digest and removed from
    the virtual workspace; every theory importing it directly must be edited,
    moved or deleted in the same request, whether or not [dependants], or the
    request is refused with {!Tool_failure.Failed} [commit.importers].

    In a library ({!Library_wiring.is_library}), an edited file whose new
    text has a finding of {!Graded.Style.check_file} that its original
    lacks, other than a failure to parse, is refused before anything is
    checked with {!Tool_failure.Failed} [commit.style]. A finding answers for
    one of the new text with the same message on a line of the same text, so
    findings the file already had never refuse it, while a line the edit
    changes owns its findings. A finding of the whole text
    ({!Graded.Style.whole_text_measures}) is matched instead by its message
    and measure, wherever its first occurrence moves: one the file already
    had refuses the edit only if the edit raises its measure. Each [errors] entry is
    [{theory, uri, status, findings, replacements}] with [status] [style],
    each finding [{line, message, corrected}], and [replacements], applied
    after the edit's own, correct those marked [corrected] as
    {!Graded.Style.fix} does; the others need judgement.

    An edited file that checks but whose documentation warns, as
    {!Documentation.analysed} reads a warning, such as a reference whose
    kind or target does not exist, is refused with {!Tool_failure.Failed}
    [commit.documentation], whose [errors] give each warning as
    [{theory, status, needs, diagnostic}] with [status] [documentation].
    Any other warning in an edited file's new text, such as
    [statement.excess_grade], leaves the edit appliable and is kept as its
    {!edit.warnings}.

    An edited file whose new text only imports
    ({!Graded.Theory_syntax.imports_only}), such as a directory's owner, is
    joined as an importer that only imports is: by {!Graded.Theory.import},
    over its imports that the batch checks, other joins and current warm
    entries, leaving out the rest, which are not loaded and are reported in
    {!verdict.joined}. Only a conflict among those joined, or a failed import,
    refuses it. Its documentation is resolved among the imports joined: a
    reference to a declaration it cannot resolve there is listed as
    unchecked when imports were left out, and refuses the edit otherwise.

    With [every_error], an edited file that fails, whether or not it failed
    before, is checked past each failed command ({!Theory_document.survey}),
    and the request is refused with {!Tool_failure.Failed} [commit.errors],
    whose [errors] give every failure of every edited file in order, each
    [{theory, status, needs, diagnostic}]: [status] is [failed] for a
    command that failed of itself, [unavailable] for one not checked since
    it needs the failed commands [needs] names, and [blocked] for an edited
    file beneath a failed import, with that import's failure. A failure
    that a theory has at several commands with one code and message is
    given once, with its [count] and the other places as [alsoAt]; the
    files blocked beneath one failed import share an entry, with [count] and
    the others as [alsoTheories], as {!Tool_failure.Failed} [commit.breaks]
    names together the theories broken in one way. No edit is
    prepared, so no token can be applied; the first failure is the
    refusal's [diagnostic]. Without a failure, preparing goes on as
    without [every_error]. *)

val refresh : ?every_error:bool -> Research_environment.t -> dependants:bool -> edit list -> edit list * Graded_wire.Json.t list
(** Prepare a stale token's edits again, as {!prepare} prepares a request,
    against the workspace as it is now: a token that applying refuses with
    [commit.dependency_changed], since a dependency it checked or an
    importer it rechecked or joined has changed, can be refreshed rather
    than resent. Each edit is proposed afresh as the same new text against
    the same base, named by its content digest, with its move source named
    by its digest, or as the deletion of that base; so every check a fresh
    preparation makes is made again, every importer is rechecked or joined,
    theories still current are reused from the warm authority, and an edit
    that no longer fits is refused with the code a fresh preparation gives,
    such as [commit.destination_changed] or [commit.breaks]. A destination
    the edit created must still be absent, or the refresh is refused with
    [commit.destination_changed]; an edit whose text came from a [textFile]
    keeps it, and is refused with [commit.text_file_changed] unless the file
    still holds the text checked. Edits applied in whole or in part are
    refused with [commit.applied], since applying them again resumes them.
    The edits keep their publication; their importers are checked when
    [dependants], as {!prepare} checks them. The stale edits are left as
    they are; their caller retires their tokens. The state of each is read
    without waiting for an application in progress. *)

val batch_hint_limit : int -> int
(** Number of detailed hints per member in a batch of the given size. *)

val hint_page :
  Research_environment.t -> string -> offset:int -> limit:int -> ?code:string -> edit -> Graded_wire.Json.t
(** One page of an edit's hints, at most [limit] from [offset], and the
    counts for the full list. Given a [code], the page and [nextHintOffset]
    are of that code's hints alone, and the reply carries [fixEdits], the
    first suggested fix of every hint of that code, not only those on the
    page, merged by {!Research_diagnostic.combined_fixes} into one set of
    edits per file, with [fixesSkipped] counting the fixes it left out as
    overlapping. *)

(** Which hints a receipt lists. *)
module Hint_scope : sig
  type t =
    | Changed
        (** Every hint but those of [preexisting], which are counted by
            code as [preexistingHintCounts] instead: the default. *)
    | All  (** Every hint. *)
end

val prepared_receipt : ?hint_scope:Hint_scope.t -> ?hint_limit:int -> string -> edit -> Graded_wire.Json.t
(** What preparing reports of an edit under its token, its [warnings] among
    it, each rendered as a diagnostic, and as [joined], for a file joined
    rather than checked, [{status: "imports only", unjoinedImports,
    uncheckedReferences}], or else [null]. Its [hints] are at most
    [hint_limit] of those [hint_scope] selects, by default
    {!Hint_scope.Changed}; [hintCounts] counts every hint by code,
    [preexistingHintCounts] those of [preexisting], and [hintsTruncated] is
    set when any hint is not listed. *)

module Status : sig
  type t =
    | Partial  (** Prepared, with part of a move or deletion already done. *)
    | Prepared
    | Applied
    | Refused

  val word : t -> string
  (** The word by which a receipt reports the status. *)
end

val edit_status : edit -> Status.t
(** Where an edit has got to. *)

val status : ?hint_scope:Hint_scope.t -> ?hint_limit:int -> string -> edit -> Graded_wire.Json.t
(** An edit's state, under its token, with its hints as {!prepared_receipt}
    lists them. *)

val status_with_source : ?hint_scope:Hint_scope.t -> ?hint_limit:int -> Research_environment.t -> string -> include_source:bool -> edit -> Graded_wire.Json.t
(** {!status} read under the environment's state mutex, which an
    application holds only while changing the edit's state, with the exact
    text before and after the edit when [include_source]. *)

val batch_receipt : string -> (edit * Graded_wire.Json.t) list -> Graded_wire.Json.t
(** A batch's state from its members, each with the {!status} to report. *)

(** {1 Shared with application}

    What {!Research_apply} needs of preparing: the checks an application
    repeats, and an edit's recorded state. *)

val applied_key : edit -> string option
(** The idempotency key an applied edit was applied under. *)

val applied : edit -> bool
(** Whether the edit has been applied. *)

val text_file_unchanged : Research_environment.t -> string * string -> unit
(** [text_file_unchanged environment (path, digest)] checks that the [textFile]
    still holds the text of [digest], and refuses with [commit.text_file_changed]
    when it does not. *)

val same_text : Graded.Source.t -> Graded.Source.t -> bool
(** Whether two sources have the same text, whatever their URIs and versions:
    an editor opening or closing a dependency changes those but not what was
    checked, so a prepared token survives it. *)

val commit_failure : Research_commit.refusal -> Tool_failure.t
(** The failed call that reports a refusal of {!Research_commit}. *)

val committing : (unit -> 'a) -> 'a
(** Run an operation of {!Research_commit}, reporting its refusal
    ({!Research_commit.Refused}) as {!commit_failure}. *)

val destination_changed : string -> 'a
(** Refuse with [commit.destination_changed]: a destination that is no longer
    the text an edit was prepared from. *)

val writable : ?workspace:Workspace.t -> Research_environment.t -> Graded.Theory_name.t -> unit
(** Refuse with [commit.read_only] a theory the [workspace], by default the
    environment's, does not write ({!Workspace.writable}), as one of a
    library the session reads but does not write, and with [commit.unsaved]
    when the editor this service is attached to holds unsaved changes to the
    theory's file. *)

val editor_writable : applying:bool -> Research_environment.t -> string list -> unit
(** Ask the language servers this service cannot see whether the destinations
    hold unsaved changes, as {!Research_buffers.unsaved} does, and refuse with
    [commit.unsaved] when one does. A server that cannot answer refuses with
    [commit.editor] only when [applying]. *)

val poll : unit -> unit
(** Poll the running call's control, raising its time limit or cancellation. *)

val promote : Research_environment.t -> unit
(** Make the environment's theories current after an application, reporting a
    fault of promotion on standard error and never raising one. *)

val ensure_no_stranded_importers :
  Research_dependants.index -> removed:Graded.Theory_name.t list -> touched:(string) list -> unit
(** Refuse with [commit.importers] when a theory still imports one removed and
    is not among the [touched] ones. *)

val batch_status : edit list -> string
(** A batch's status from its members': [applied], [prepared],
    [partial_or_refused] or [in_progress]. *)
